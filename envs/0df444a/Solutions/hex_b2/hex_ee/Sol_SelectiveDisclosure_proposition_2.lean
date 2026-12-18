-- Prove2me | solution 1 for SelectiveDisclosure.proposition_2
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:07:29.446216+00:00
-- url     : https://prove2.me/submissions/5aac5db7-87cd-4982-9709-7018c8fdfda7

import Mathlib
import Definitions.hex_40.hex_74.Def_SelectiveDisclosure_SenderStrategy
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief
import Definitions.hex_65.hex_bd.Def_SelectiveDisclosure_Environment
import Definitions.hex_90.hex_be.Def_SelectiveDisclosure_ExampleRegions


/-! Expectation calculus for `expect` (countably supported laws, bounded integrands). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open scoped ENNReal

variable {X Y : Type*}

/-- bounded real function -/
def Bdd (f : X → ℝ) : Prop := ∃ C, ∀ x, |f x| ≤ C

theorem pmf_tsum_toReal (q : PMF X) : ∑' x, (q x).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun x => PMF.apply_ne_top q x), q.tsum_coe, ENNReal.toReal_one]

theorem pmf_summable_toReal (q : PMF X) : Summable fun x => (q x).toReal :=
  ENNReal.summable_toReal (by rw [q.tsum_coe]; exact ENNReal.one_ne_top)

theorem summable_mul (q : PMF X) {f : X → ℝ} (hf : Bdd f) :
    Summable fun x => (q x).toReal * f x := by
  obtain ⟨C, hC⟩ := hf
  refine Summable.of_norm_bounded ((pmf_summable_toReal q).mul_right C) fun x => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hC x) ENNReal.toReal_nonneg

theorem expect_pure (x : X) (f : X → ℝ) : expect (PMF.pure x) f = f x := by
  unfold expect
  rw [tsum_eq_single x]
  · simp
  · intro y hy; simp [PMF.pure_apply, hy]

theorem expect_const (q : PMF X) (c : ℝ) : expect q (fun _ => c) = c := by
  unfold expect
  rw [tsum_mul_right, pmf_tsum_toReal, one_mul]

theorem expect_add (q : PMF X) {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) :
    expect q (fun x => f x + g x) = expect q f + expect q g := by
  unfold expect
  simp only [mul_add]
  exact (summable_mul q hf).tsum_add (summable_mul q hg)

theorem expect_smul (q : PMF X) (c : ℝ) (f : X → ℝ) :
    expect q (fun x => c * f x) = c * expect q f := by
  unfold expect
  rw [← tsum_mul_left]; congr 1; ext x; ring

theorem expect_mono (q : PMF X) {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g)
    (hfg : ∀ x, q x ≠ 0 → f x ≤ g x) : expect q f ≤ expect q g := by
  unfold expect
  refine (summable_mul q hf).tsum_le_tsum (fun x => ?_) (summable_mul q hg)
  by_cases hx : q x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left (hfg x hx) ENNReal.toReal_nonneg

theorem expect_congr (q : PMF X) {f g : X → ℝ} (hfg : ∀ x, q x ≠ 0 → f x = g x) :
    expect q f = expect q g := by
  unfold expect
  congr 1; ext x
  by_cases hx : q x = 0
  · simp [hx]
  · rw [hfg x hx]

theorem abs_expect_le (q : PMF X) {f : X → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    |expect q f| ≤ C := by
  have hf : Bdd f := ⟨C, hC⟩
  have h1 : expect q f ≤ C := by
    rw [← expect_const q C]
    exact expect_mono q hf ⟨|C|, fun _ => le_abs_self _ |>.trans (by rw [abs_abs])⟩
      (fun x _ => (le_abs_self _).trans (hC x))
  have h2 : -C ≤ expect q f := by
    rw [← expect_const q (-C)]
    exact expect_mono q ⟨|C|, fun _ => by rw [abs_neg]⟩ hf
      (fun x _ => by have := hC x; rw [abs_le] at this; linarith)
  exact abs_le.2 ⟨h2, h1⟩

theorem bdd_expect {Z : Type*} (g : Z → PMF X) {f : X → ℝ} (hf : Bdd f) :
    Bdd fun z => expect (g z) f := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun z => abs_expect_le (g z) hC⟩

theorem expect_bind (q : PMF X) (g : X → PMF Y) {f : Y → ℝ} (hf : Bdd f) :
    expect (q.bind g) f = expect q (fun x => expect (g x) f) := by
  obtain ⟨C, hC⟩ := hf
  unfold expect
  -- the double series
  set F : X → Y → ℝ := fun x y => (q x).toReal * ((g x y).toReal * f y) with hF
  have hsumE : ∑' p : X × Y, q p.1 * g p.1 p.2 = 1 := by
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  have hsumR : Summable fun p : X × Y => (q p.1 * g p.1 p.2).toReal :=
    ENNReal.summable_toReal (by rw [hsumE]; exact ENNReal.one_ne_top)
  have hsumF : Summable (Function.uncurry F) := by
    refine Summable.of_norm_bounded (hsumR.mul_right C) fun p => ?_
    simp only [Function.uncurry, hF, Real.norm_eq_abs, ENNReal.toReal_mul]
    rw [← mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg)]
    exact mul_le_mul_of_nonneg_left (hC p.2) (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg)
  have hbind : ∀ y, ((q.bind g) y).toReal = ∑' x, (q x).toReal * (g x y).toReal := by
    intro y
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq]
    · simp only [ENNReal.toReal_mul]
    · intro x; exact ENNReal.mul_ne_top (PMF.apply_ne_top q x) (PMF.apply_ne_top (g x) y)
  calc ∑' y, ((q.bind g) y).toReal * f y = ∑' y, ∑' x, F x y := by
        congr 1; ext y; rw [hbind, ← tsum_mul_right]; congr 1; ext x; simp only [hF]; ring
    _ = ∑' x, ∑' y, F x y := hsumF.tsum_comm
    _ = ∑' x, (q x).toReal * ∑' y, (g x y).toReal * f y := by
        congr 1; ext x; simp only [hF]; rw [tsum_mul_left]

theorem expect_map (q : PMF X) (φ : X → Y) {f : Y → ℝ} (hf : Bdd f) :
    expect (q.map φ) f = expect q (f ∘ φ) := by
  rw [PMF.map, expect_bind q _ hf]
  congr 1; ext x; simp [expect_pure]

theorem expect_fintype {Z : Type*} [Fintype Z] (q : PMF Z) (f : Z → ℝ) :
    expect q f = ∑ z, (q z).toReal * f z := by
  unfold expect; rw [tsum_fintype]

end Infra

end SelectiveDisclosure


/-! CPS measure helpers and list lemmas about `disclosed`. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-! ### The CPS as a measure on the power set -/

/-- every set of plays is measurable -/
def measPlay (Θ : Type*) : MeasurableSpace (Play Θ) := ⊤

attribute [local instance] measPlay

theorem mset (s : Set (Play Θ)) : MeasurableSet s := MeasurableSpace.measurableSet_top

/-- `ν B` as a measure. -/
noncomputable def cpsM {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    (B : Set (Play Θ)) (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) : Measure (Play Θ) :=
  Measure.ofMeasurable (fun s _ => ν B s) (hν.empty B hB hne)
    (fun f _ hd => hν.iUnion B hB hne f (fun i j hij => hd hij))

theorem cpsM_apply {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) (s : Set (Play Θ)) :
    cpsM hν B hB hne s = ν B s :=
  Measure.ofMeasurable_apply s (mset s)

theorem cps_union {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) {X Y : Set (Play Θ)}
    (hXY : Disjoint X Y) : ν B (X ∪ Y) = ν B X + ν B Y := by
  rw [← cpsM_apply hν hB hne, ← cpsM_apply hν hB hne, ← cpsM_apply hν hB hne]
  exact measure_union hXY (mset Y)

theorem cps_mono {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) {X Y : Set (Play Θ)}
    (hXY : X ⊆ Y) : ν B X ≤ ν B Y := by
  rw [← cpsM_apply hν hB hne, ← cpsM_apply hν hB hne]
  exact measure_mono hXY

theorem cps_le_one {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) (X : Set (Play Θ)) :
    ν B X ≤ 1 := by
  rw [← hν.univ B hB hne]; exact cps_mono hν hB hne (Set.subset_univ X)

theorem cps_eq_one {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) {C : Set (Play Θ)}
    (hBC : B ⊆ C) : ν B C = 1 :=
  le_antisymm (cps_le_one hν hB hne C) (hν.supported B hB hne ▸ cps_mono hν hB hne hBC)

theorem cps_inter {p : PMF ℕ} {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν)
    {B : Set (Play Θ)} (hB : B ⊆ feasibleSet p) (hne : B.Nonempty) (C : Set (Play Θ)) :
    ν B C = ν B (C ∩ B) := by
  have h1 : ν B (C ∩ Bᶜ) = 0 := by
    have h2 : ν B (B ∪ (C ∩ Bᶜ)) = ν B B + ν B (C ∩ Bᶜ) :=
      cps_union hν hB hne (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx)
    have h3 : ν B (B ∪ (C ∩ Bᶜ)) ≤ 1 := cps_le_one hν hB hne _
    rw [h2, hν.supported B hB hne] at h3
    have h4 : ν B (C ∩ Bᶜ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (cps_le_one hν hB hne _)
    by_contra hc
    have : 1 < 1 + ν B (C ∩ Bᶜ) := ENNReal.lt_add_right ENNReal.one_ne_top hc
    exact absurd h3 (not_le.2 this)
  conv_lhs => rw [← Set.inter_union_compl C B]
  rw [cps_union hν hB hne (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.2), h1, add_zero]

/-! ### Lists -/

theorem length_disclosed (hs : Hist Θ) (D : Finset ℕ) :
    (disclosed hs D).length ≤ hs.length := by
  cases hs with
  | nil => simp [disclosed]
  | cons x rest =>
    simp only [disclosed, List.length_cons, List.length_map, add_le_add_iff_right]
    exact (List.length_filter_le _ _).trans (List.length_zipIdx).le

theorem mem_of_mem_disclosed {hs : Hist Θ} {D : Finset ℕ} {x : Experiment Θ × ℕ}
    (hx : x ∈ disclosed hs D) : x ∈ hs := by
  cases hs with
  | nil => simp [disclosed] at hx
  | cons y rest =>
    simp only [disclosed, List.mem_cons, List.mem_map, List.mem_filter] at hx
    rcases hx with hx | ⟨z, ⟨hz, _⟩, rfl⟩
    · exact hx ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.fst_mem_of_mem_zipIdx hz)

theorem disclosed_eq_of_length {hs : Hist Θ} {D : Finset ℕ}
    (h : (disclosed hs D).length = hs.length) :
    disclosed hs D = hs ∧ ∀ i ∈ Finset.Icc 1 (hs.length - 1), i ∈ D := by
  cases hs with
  | nil => simp [disclosed]
  | cons y rest =>
    simp only [disclosed, List.length_cons, List.length_map, add_left_inj] at h
    have hall := List.length_filter_eq_length_iff.1 (h.trans List.length_zipIdx.symm)
    have hf := List.filter_eq_self.2 hall
    refine ⟨?_, ?_⟩
    · simp only [disclosed, hf, List.zipIdx_map_fst]
    · intro i hi
      simp only [List.length_cons, Nat.add_sub_cancel, Finset.mem_Icc] at hi
      obtain ⟨j, rfl⟩ : ∃ j, i = 1 + j := ⟨i - 1, by omega⟩
      have hmem : (rest[j]'(by omega), 1 + j) ∈ rest.zipIdx 1 := by
        rw [List.mk_add_mem_zipIdx_iff_getElem?]; simp
      simpa using hall _ hmem

/-! ### Positivity -/

theorem pmf_toReal_pos {X : Type*} (q : PMF X) {x : X} (hx : q x ≠ 0) : 0 < (q x).toReal :=
  ENNReal.toReal_pos hx (PMF.apply_ne_top q x)

theorem naiveLik_pos (E : Environment Θ A) (h : Hist Θ) (θ : Θ)
    (hh : ∀ x ∈ h, x.1 θ x.2 ≠ 0) : 0 < naiveLik E h θ := by
  unfold naiveLik Environment.π0
  refine mul_pos (pmf_toReal_pos _ (E.prior_pos θ)) (List.prod_pos ?_)
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  exact pmf_toReal_pos _ (hh x hx)

theorem naiveLik_nonneg (E : Environment Θ A) (h : Hist Θ) (θ : Θ) : 0 ≤ naiveLik E h θ := by
  unfold naiveLik
  refine mul_nonneg ENNReal.toReal_nonneg (List.prod_nonneg ?_)
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨x, _, rfl⟩ := ha
  exact ENNReal.toReal_nonneg


end Infra

end SelectiveDisclosure


/-! The play law of a sender strategy, and the identification of `ν(· | Ω)` with it. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-! ### Support of `addRun` -/

theorem prefix_append_unique {l hs : Hist Θ} {a b : Experiment Θ × ℕ}
    (ha : l ++ [a] <+: hs) (hb : l ++ [b] <+: hs) : a = b := by
  have h2 : l ++ [a] = l ++ [b] := by
    have hl : (l ++ [a]).length = (l ++ [b]).length := by simp
    rcases List.prefix_of_prefix_length_le ha hb hl.le with h
    exact h.eq_of_length hl
  simpa using h2

theorem addRun_support (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (m : ℕ) (h hs : Hist Θ), σs.addRun θ t m h hs ≠ 0 →
      h <+: hs ∧ hs.length ≤ h.length + m ∧
        ((∀ x ∈ h, x.1 θ x.2 ≠ 0) → ∀ x ∈ hs, x.1 θ x.2 ≠ 0) := by
  intro m
  induction m with
  | zero =>
    intro h hs hne
    simp only [SenderStrategy.addRun, PMF.pure_apply, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at hne
    subst hne
    exact ⟨List.prefix_refl _, by simp, fun h x hx => h x hx⟩
  | succ m ih =>
    intro h hs hne
    simp only [SenderStrategy.addRun] at hne
    rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hne
    obtain ⟨o, ho, hs'⟩ := hne
    cases o with
    | none =>
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hs'
      subst hs'
      exact ⟨List.prefix_refl _, by simp, fun h x hx => h x hx⟩
    | some σ =>
      simp only [PMF.mem_support_bind_iff] at hs'
      obtain ⟨s, hs1, hs2⟩ := hs'
      obtain ⟨h1, h2, h3⟩ := ih _ _ ((PMF.mem_support_iff _ _).1 hs2)
      refine ⟨(List.prefix_append h [(σ, s)]).trans h1, by simp at h2; omega, fun hh => h3 ?_⟩
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hh x hx
      · exact (PMF.mem_support_iff _ _).1 hs1

theorem addRun_self (σs : SenderStrategy Θ) (θ : Θ) (t m : ℕ) (h : Hist Θ) :
    σs.addRun θ t (m + 1) h h = σs.next t h none := by
  simp only [SenderStrategy.addRun]
  rw [PMF.bind_apply, tsum_eq_single none]
  · simp
  · intro o ho
    cases o with
    | none => exact absurd rfl ho
    | some σ =>
      simp only
      rw [PMF.bind_apply]
      have : ∀ s, σs.addRun θ t m (h ++ [(σ, s)]) h = 0 := by
        intro s
        by_contra hc
        have := (addRun_support σs θ t m _ _ hc).1.length_le
        simp at this
      simp [this]

theorem addRun_step (σs : SenderStrategy Θ) (θ : Θ) (t m : ℕ) (h hs : Hist Θ)
    (x : Experiment Θ × ℕ) (hx : h ++ [x] <+: hs) :
    σs.addRun θ t (m + 1) h hs =
      σs.next t h (some x.1) * x.1 θ x.2 * σs.addRun θ t m (h ++ [x]) hs := by
  simp only [SenderStrategy.addRun]
  rw [PMF.bind_apply, tsum_eq_single (some x.1)]
  · simp only
    rw [PMF.bind_apply, tsum_eq_single x.2]
    · rw [mul_assoc]
    · intro s hs'
      have : σs.addRun θ t m (h ++ [(x.1, s)]) hs = 0 := by
        by_contra hc
        have := prefix_append_unique (addRun_support σs θ t m _ _ hc).1 hx
        exact hs' (by rw [← this])
      rw [this, mul_zero]
  · intro o ho
    cases o with
    | none =>
      simp only [PMF.pure_apply]
      have : hs ≠ h := by
        intro he; have := hx.length_le; rw [he] at this; simp at this
      simp [this]
    | some σ =>
      simp only
      rw [PMF.bind_apply]
      have : ∀ s, σs.addRun θ t m (h ++ [(σ, s)]) hs = 0 := by
        intro s
        by_contra hc
        have := prefix_append_unique (addRun_support σs θ t m _ _ hc).1 hx
        exact ho (by rw [← this])
      simp [this]

/-! ### Node sets -/

theorem nodeSet_eq_discSet' (p : PMF ℕ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length = t + 1) :
    nodeSet p θ t h = discSet p θ t h := by
  ext P
  constructor
  · rintro ⟨hF, hθ, ht, hpre⟩
    refine ⟨hF, hθ, ht, (hpre.eq_of_length_le ?_).symm⟩
    have := hF.2.2.1; rw [ht] at this; omega
  · rintro ⟨hF, hθ, ht, hhs⟩
    exact ⟨hF, hθ, ht, hhs ▸ List.prefix_refl _⟩

theorem leafSet_eq_singleton {p : PMF ℕ} {P : Play Θ} (hP : Feasible p P) :
    leafSet p P.θ P.t P.hs P.D = {P} := by
  ext Q
  simp only [leafSet, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, h1, h2, h3, h4⟩
    cases P; cases Q; simp_all
  · rintro rfl; exact ⟨hP, rfl, rfl, rfl, rfl⟩

theorem prefix_take_succ {h hs : Hist Θ} (hpre : h <+: hs) (hlt : h.length < hs.length) :
    h ++ [hs[h.length]] <+: hs := by
  have h1 : h = hs.take h.length := (List.prefix_iff_eq_take.1 hpre)
  have h2 : hs.take (h.length + 1) = hs.take h.length ++ [hs[h.length]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
  rw [← h1] at h2
  rw [← h2]
  exact List.take_prefix _ _

variable {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ} {ν : ConditionalLaw (Play Θ)}

theorem node_singleton (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (θ : Θ) (t : ℕ) :
    ∀ (m : ℕ) (h : Hist Θ), h ≠ [] → h.length + m = t + 1 → ∀ P ∈ nodeSet p θ t h,
      ν (nodeSet p θ t h) {P} = σs.addRun θ t m h P.hs * σs.disclose t P.hs P.D := by
  intro m
  induction m with
  | zero =>
    intro h hne hlen P hP
    have hPhs : P.hs = h := by
      obtain ⟨hF, hθ, ht, hpre⟩ := hP
      refine (hpre.eq_of_length_le ?_).symm
      have := hF.2.2.1; rw [ht] at this; omega
    rw [nodeSet_eq_discSet' p θ t h (by omega)] at hP ⊢
    have hl : leafSet p θ t h P.D = {P} := by
      have := leafSet_eq_singleton hP.1; rwa [hP.2.1, hP.2.2.1, hPhs] at this
    rw [← hl, hind.disc θ t h P.D ⟨P, hP⟩, hPhs]
    simp [SenderStrategy.addRun]
  | succ m ih =>
    intro h hne hlen P hP
    obtain ⟨hF, hθ, ht, hpre⟩ := hP
    have hPmem : P ∈ nodeSet p θ t h := ⟨hF, hθ, ht, hpre⟩
    have hsub : nodeSet p θ t h ⊆ feasibleSet p := fun Q hQ => hQ.1
    by_cases hPh : P.hs = h
    · have hPd : P ∈ discSet p θ t h := ⟨hF, hθ, ht, hPh⟩
      have hds : discSet p θ t h ⊆ nodeSet p θ t h :=
        fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2 ▸ List.prefix_refl _⟩
      have hc := hν.chain {P} (discSet p θ t h) (nodeSet p θ t h)
        (Set.singleton_subset_iff.2 hPd) hds hsub ⟨P, hPd⟩
      have hl : leafSet p θ t h P.D = {P} := by
        have := leafSet_eq_singleton hF; rwa [hθ, ht, hPh] at this
      rw [← hc, ← hl, hind.disc θ t h P.D ⟨P, hPd⟩,
        hind.stop θ t h hne (by omega) ⟨P, hPmem⟩, hPh, addRun_self, mul_comm]
    · have hlt : h.length < P.hs.length := by
        rcases Nat.lt_or_ge h.length P.hs.length with h1 | h1
        · exact h1
        · exact absurd (hpre.eq_of_length_le h1).symm hPh
      set x := P.hs[h.length] with hx
      have hpx := prefix_take_succ hpre hlt
      have hPx : P ∈ nodeSet p θ t (h ++ [x]) := ⟨hF, hθ, ht, hpx⟩
      have hns : nodeSet p θ t (h ++ [x]) ⊆ nodeSet p θ t h :=
        fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, (List.prefix_append h [x]).trans hQ.2.2.2⟩
      have hc := hν.chain {P} (nodeSet p θ t (h ++ [x])) (nodeSet p θ t h)
        (Set.singleton_subset_iff.2 hPx) hns hsub ⟨P, hPx⟩
      have hexp := hind.exp θ t h x.1 x.2 hne (by omega) ⟨P, hPmem⟩
      rw [← hc, ih (h ++ [x]) (by simp) (by simp; omega) P hPx, hexp,
        addRun_step σs θ t m h P.hs x hpx]
      ring

/-! ### The play law -/

/-- The law of the whole play `(θ, t, hs, D)` under the strategy `σs`. -/
noncomputable def playLaw (E : Environment Θ A) (p : PMF ℕ) (σs : SenderStrategy Θ) :
    PMF (Play Θ) :=
  E.prior.bind fun θ => p.bind fun t => (σs.fullHistLaw θ t).bind fun hs =>
    (σs.disclose t hs).map fun D => (⟨θ, t, hs, D⟩ : Play Θ)

theorem bind_apply_key {α β : Type*} (q : PMF α) (f : α → PMF β) (key : β → α)
    (hkey : ∀ a, ∀ b ∈ (f a).support, key b = a) (b : β) :
    (q.bind f) b = q (key b) * f (key b) b := by
  rw [PMF.bind_apply, tsum_eq_single (key b)]
  intro a ha
  have : f a b = 0 := by
    by_contra hc
    exact ha (hkey a b ((PMF.mem_support_iff _ _).2 hc)).symm
  rw [this, mul_zero]

theorem fullHistLaw_cons (θ : Θ) (t : ℕ) (x0 : Experiment Θ × ℕ) (rest : Hist Θ) :
    σs.fullHistLaw θ t (x0 :: rest) =
      σs.init x0.1 * x0.1 θ x0.2 * σs.addRun θ t t [x0] (x0 :: rest) := by
  unfold SenderStrategy.fullHistLaw
  rw [PMF.bind_apply, tsum_eq_single x0.1]
  · rw [PMF.bind_apply, tsum_eq_single x0.2, mul_assoc]
    intro s hs
    have : σs.addRun θ t t [(x0.1, s)] (x0 :: rest) = 0 := by
      by_contra hc
      have := (addRun_support σs θ t t _ _ hc).1
      simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at this
      exact hs (by rw [← this])
    rw [this, mul_zero]
  · intro σ hσ
    rw [PMF.bind_apply]
    have : ∀ s, σs.addRun θ t t [(σ, s)] (x0 :: rest) = 0 := by
      intro s
      by_contra hc
      have := (addRun_support σs θ t t _ _ hc).1
      simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at this
      exact hσ (by rw [← this])
    simp [this]

theorem fullHistLaw_nil (θ : Θ) (t : ℕ) : σs.fullHistLaw θ t [] = 0 := by
  unfold SenderStrategy.fullHistLaw
  rw [PMF.bind_apply]
  have : ∀ σ₀ : Experiment Θ, (σ₀ θ).bind (fun s₀ => σs.addRun θ t t [(σ₀, s₀)]) [] = 0 := by
    intro σ₀
    rw [PMF.bind_apply]
    have : ∀ s, σs.addRun θ t t [(σ₀, s)] [] = 0 := by
      intro s; by_contra hc
      have := (addRun_support σs θ t t _ _ hc).1.length_le
      simp at this
    simp [this]
  simp [this]

theorem playLaw_apply (P : Play Θ) :
    playLaw E p σs P =
      E.prior P.θ * p P.t * σs.fullHistLaw P.θ P.t P.hs * σs.disclose P.t P.hs P.D := by
  unfold playLaw
  rw [bind_apply_key _ _ (fun Q => Q.θ)]
  · rw [bind_apply_key _ _ (fun Q => Q.t)]
    · rw [bind_apply_key _ _ (fun Q => Q.hs)]
      · rw [PMF.map_apply, tsum_eq_single P.D]
        · simp only [ite_true]; ring
        · intro D hD; simp only [ite_eq_right_iff]; intro hP; exact absurd (by rw [hP]) hD
      · intro hs Q hQ
        simp only [PMF.support_map, Set.mem_image] at hQ
        obtain ⟨D, _, rfl⟩ := hQ; rfl
    · intro t Q hQ
      simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hQ
      obtain ⟨hs, _, D, _, rfl⟩ := hQ; rfl
  · intro θ Q hQ
    simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hQ
    obtain ⟨t, _, hs, _, D, _, rfl⟩ := hQ; rfl

attribute [local instance] measPlay

theorem root_singleton (hν : IsCPS p ν) (hind : IsInduced E p σs ν) {P : Play Θ}
    (hP : Feasible p P) : ν (feasibleSet p) {P} = playLaw E p σs P := by
  obtain ⟨θ, t, hs, D⟩ := P
  obtain ⟨hpt, hne, hlen, hpos, hD⟩ := hP
  simp only at hpt hne hlen hpos hD
  obtain ⟨x0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hPf : Feasible p (⟨θ, t, x0 :: rest, D⟩ : Play Θ) := ⟨hpt, hne, hlen, hpos, hD⟩
  have hP1 : (⟨θ, t, x0 :: rest, D⟩ : Play Θ) ∈ nodeSet p θ t [x0] :=
    ⟨hPf, rfl, rfl, by simp⟩
  have hP0 : (⟨θ, t, x0 :: rest, D⟩ : Play Θ) ∈ nodeSet p θ t [] :=
    ⟨hPf, rfl, rfl, List.nil_prefix⟩
  have hs10 : nodeSet p θ t [x0] ⊆ nodeSet p θ t [] :=
    fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, List.nil_prefix⟩
  have hs0 : nodeSet p θ t [] ⊆ feasibleSet p := fun Q hQ => hQ.1
  have c1 := hν.chain {(⟨θ, t, x0 :: rest, D⟩ : Play Θ)} (nodeSet p θ t [x0]) (nodeSet p θ t [])
    (Set.singleton_subset_iff.2 hP1) hs10 hs0 ⟨_, hP1⟩
  have c2 := hν.chain {(⟨θ, t, x0 :: rest, D⟩ : Play Θ)} (nodeSet p θ t []) (feasibleSet p)
    (Set.singleton_subset_iff.2 hP0) hs0 subset_rfl ⟨_, hP0⟩
  have hn := node_singleton hν hind θ t t [x0] (by simp) (by simp; omega) _ hP1
  have hi := hind.init θ t x0.1 x0.2 ⟨_, hP0⟩
  rw [show ((x0.1, x0.2) : Experiment Θ × ℕ) = x0 from rfl] at hi
  rw [← c2, ← c1, hn, hi, hind.root, playLaw_apply, fullHistLaw_cons]
  simp only
  ring

theorem playLaw_feasible (hν : IsCPS p ν) (hind : IsInduced E p σs ν) {P : Play Θ}
    (hP : playLaw E p σs P ≠ 0) : Feasible p P := by
  rw [playLaw_apply] at hP
  have h1 : E.prior P.θ * p P.t * σs.fullHistLaw P.θ P.t P.hs ≠ 0 := left_ne_zero_of_mul hP
  have hdisc : σs.disclose P.t P.hs P.D ≠ 0 := right_ne_zero_of_mul hP
  have hfh : σs.fullHistLaw P.θ P.t P.hs ≠ 0 := right_ne_zero_of_mul h1
  have hpt : p P.t ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
  obtain ⟨θ, t, hs, D⟩ := P
  simp only at hdisc hfh hpt ⊢
  cases hs with
  | nil => exact absurd (fullHistLaw_nil θ t) hfh
  | cons x0 rest =>
    rw [fullHistLaw_cons] at hfh
    have hx0 : x0.1 θ x0.2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hfh)
    obtain ⟨_, hlen, hpos⟩ := addRun_support σs θ t t _ _ (right_ne_zero_of_mul hfh)
    have hpos' := hpos (by simp [hx0])
    simp only [List.length_cons, List.length_nil] at hlen
    have hfe : Feasible p (⟨θ, t, x0 :: rest, ∅⟩ : Play Θ) :=
      ⟨hpt, by simp, by simp; omega, hpos', by simp⟩
    refine ⟨hpt, by simp, by simp; omega, hpos', ?_⟩
    by_contra hD
    have hdn : (discSet p θ t (x0 :: rest)).Nonempty := ⟨_, hfe, rfl, rfl, rfl⟩
    have hle : leafSet p θ t (x0 :: rest) D = ∅ := by
      ext Q; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hQ, -, -, h3, h4⟩
      exact hD (h3 ▸ h4 ▸ hQ.2.2.2.2)
    have := hind.disc θ t (x0 :: rest) D hdn
    rw [hle, hν.empty _ (fun Q hQ => hQ.1) hdn] at this
    exact hdisc this.symm

theorem feasible_nonempty (E : Environment Θ A) (p : PMF ℕ) :
    (feasibleSet p : Set (Play Θ)).Nonempty := by
  obtain ⟨t, ht⟩ : ∃ t, p t ≠ 0 := by
    obtain ⟨t, ht⟩ := p.support_nonempty; exact ⟨t, (PMF.mem_support_iff _ _).1 ht⟩
  obtain ⟨θ, -⟩ := E.prior.support_nonempty
  exact ⟨⟨θ, t, [(fun _ => PMF.pure 0, 0)], ∅⟩, ht, by simp, by simp, by simp, by simp⟩

theorem nu_root_apply (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (S : Set (Play Θ)) :
    ν (feasibleSet p) S = (playLaw E p σs).toOuterMeasure S := by
  have hΩ := feasible_nonempty E p
  set μ := cpsM hν (feasibleSet p) subset_rfl hΩ with hμ
  set T := (playLaw E p σs).support with hT
  have hTc : T.Countable := PMF.support_countable _
  have hST : ∀ S : Set (Play Θ), μ (S ∩ T) = (playLaw E p σs).toOuterMeasure (S ∩ T) := by
    intro S
    conv_lhs => rw [← Set.biUnion_of_singleton (S ∩ T)]
    rw [measure_biUnion (hTc.mono Set.inter_subset_right)
      (fun x _ y _ hxy => Set.disjoint_singleton.2 hxy) (fun _ _ => mset _)]
    rw [PMF.toOuterMeasure_apply, ← tsum_subtype (S ∩ T) (playLaw E p σs)]
    congr 1; ext x
    rw [hμ, cpsM_apply]
    exact root_singleton hν hind (playLaw_feasible hν hind ((PMF.mem_support_iff _ _).1 x.2.2))
  have hT1 : μ T = 1 := by
    have := hST Set.univ
    rw [Set.univ_inter] at this
    rw [this, PMF.toOuterMeasure_apply_eq_one_iff]
  have huniv : μ Set.univ = 1 := by rw [hμ, cpsM_apply, hν.univ _ subset_rfl hΩ]
  have hTc0 : μ Tᶜ = 0 := by
    rw [measure_compl (mset T) (by rw [hT1]; exact ENNReal.one_ne_top), huniv, hT1, tsub_self]
  rw [← cpsM_apply hν subset_rfl hΩ S, ← hμ, ← measure_inter_add_diff S (mset T), hST,
    PMF.toOuterMeasure_apply_inter_support]
  have : μ (S \ T) = 0 := measure_mono_null (fun x hx => hx.2) hTc0
  rw [this, add_zero]

theorem recvLaw_eq (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    σs.recvLaw θ t = (σs.fullHistLaw θ t).bind (σs.contDisc t) := by
  unfold SenderStrategy.recvLaw SenderStrategy.fullHistLaw SenderStrategy.contExp
  simp only [PMF.bind_bind, List.length_singleton, Nat.add_sub_cancel]

theorem playLaw_map (E : Environment Θ A) (p : PMF ℕ) (σs : SenderStrategy Θ) :
    (playLaw E p σs).map (fun P => (P.θ, disclosed P.hs P.D)) =
      E.prior.bind (fun θ => (p.bind fun t => σs.recvLaw θ t).map fun h => (θ, h)) := by
  unfold playLaw
  simp only [PMF.map_bind, PMF.map_comp, recvLaw_eq, SenderStrategy.contDisc]
  rfl

theorem nu_recv_theta (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (h : Hist Θ) (θ : Θ) :
    ν (feasibleSet p) (recvInfo p h ∩ {P | P.θ = θ}) =
      E.prior θ * ∑' t, p t * σs.recvLaw θ t h := by
  rw [nu_root_apply hν hind, ← PMF.toOuterMeasure_apply_inter_support]
  have hset : (recvInfo p h ∩ {P | P.θ = θ}) ∩ (playLaw E p σs).support =
      ((fun P : Play Θ => (P.θ, disclosed P.hs P.D)) ⁻¹' {(θ, h)}) ∩ (playLaw E p σs).support := by
    ext P
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_, h1⟩, h2⟩, h3⟩; exact ⟨⟨h2, h1⟩, h3⟩
    · rintro ⟨⟨h2, h1⟩, h3⟩
      exact ⟨⟨⟨playLaw_feasible hν hind ((PMF.mem_support_iff _ _).1 h3), h1⟩, h2⟩, h3⟩
  rw [hset, PMF.toOuterMeasure_apply_inter_support, ← PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply_singleton, playLaw_map,
    bind_apply_key _ _ Prod.fst]
  · simp only
    rw [PMF.map_apply, tsum_eq_single h]
    · simp [PMF.bind_apply]
    · intro b hb
      split_ifs with he
      · exact absurd (congrArg Prod.snd he) (Ne.symm hb)
      · rfl
  · intro θ' x hx
    simp only [PMF.support_map, Set.mem_image] at hx
    obtain ⟨_, _, rfl⟩ := hx; rfl

/-- On-path Bayes rule in `ℝ≥0∞`. -/
theorem recv_bayes (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (h : Hist Θ)
    (hR : (recvInfo p h).Nonempty) (θ : Θ) :
    ν (recvInfo p h) {P | P.θ = θ} * ν (feasibleSet p) (recvInfo p h) =
      E.prior θ * ∑' t, p t * σs.recvLaw θ t h := by
  have hRs : recvInfo p h ⊆ feasibleSet p := fun P hP => hP.1
  rw [← nu_recv_theta hν hind h θ, cps_inter hν hRs hR,
    hν.chain _ (recvInfo p h) (feasibleSet p) Set.inter_subset_right hRs subset_rfl hR,
    Set.inter_comm]

/-- Total mass of the receiver's information set. -/
theorem nu_recv (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (h : Hist Θ) :
    ν (feasibleSet p) (recvInfo p h) = ∑ θ, E.prior θ * ∑' t, p t * σs.recvLaw θ t h := by
  have hΩ := feasible_nonempty E p
  simp only [← nu_recv_theta hν hind h]
  rw [← cpsM_apply hν subset_rfl hΩ]
  simp only [← cpsM_apply hν subset_rfl hΩ]
  rw [← measure_biUnion_finset (fun i _ j _ hij => Set.disjoint_left.2
    fun P h1 h2 => hij (h1.2.symm.trans h2.2)) (fun _ _ => mset _)]
  congr 1
  ext P; simp

end Infra

end SelectiveDisclosure


/-! The distribution of the receiver's posterior is Bayes plausible; PEBE payoffs are at most `V̄`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false

open MeasureTheory

namespace SelectiveDisclosure

namespace Infra

open Play

attribute [local instance] measPlay

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-! ### Discrete integrals -/

theorem measurable_indicator_countable {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {S : Set α} (hS : S.Countable) (f : α → ℝ) :
    Measurable (S.indicator f) := by
  intro U _
  by_cases h0 : (0 : ℝ) ∈ U
  · have : S.indicator f ⁻¹' U = (S ∩ (S.indicator f ⁻¹' U)) ∪ Sᶜ := by
      ext x
      by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx, Set.indicator_of_notMem hx, h0]
    rw [this]
    exact ((hS.mono Set.inter_subset_left).measurableSet).union hS.measurableSet.compl
  · have : S.indicator f ⁻¹' U ⊆ S := by
      intro x hx
      by_contra hxs
      simp only [Set.mem_preimage, Set.indicator_of_notMem hxs] at hx
      exact h0 hx
    exact (hS.mono this).measurableSet

theorem integrable_pmf {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (q : PMF α) {f : α → ℝ} (hf : Bdd f) : Integrable f q.toMeasure := by
  obtain ⟨C, hC⟩ := hf
  have hae : f =ᵐ[q.toMeasure] q.support.indicator f := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := q.supportᶜ) ?_ ?_
    · intro x hx
      by_contra hxs
      simp only [Set.mem_compl_iff, not_not] at hxs
      exact hx (by rw [Set.indicator_of_mem hxs])
    · rw [PMF.toMeasure_apply_eq_zero_iff q q.support_countable.measurableSet.compl]
      exact disjoint_compl_right
  have hm : AEStronglyMeasurable f q.toMeasure :=
    ⟨_, (measurable_indicator_countable q.support_countable f).stronglyMeasurable, hae⟩
  exact Integrable.of_bound hm C (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

theorem integral_pmf {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (q : PMF α) {f : α → ℝ} (hf : Bdd f) : ∫ a, f a ∂q.toMeasure = expect q f := by
  rw [PMF.integral_eq_tsum q f (integrable_pmf q hf)]
  rfl

/-! ### Receiver best replies -/

variable (E : Environment Θ A)

theorem astar_nonempty [Nonempty A] (π : Θ → ℝ) : (E.Astar π).Nonempty := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (E.recvPayoff π) Finset.univ_nonempty
  exact ⟨a, fun a' => ha a' (Finset.mem_univ _)⟩

theorem us_le_uBar {π : Θ → ℝ} {a : A} (ha : a ∈ E.Astar π) : E.us a ≤ E.uBar π :=
  le_csSup ((Set.toFinite _).image _ |>.bddAbove) ⟨a, ha, rfl⟩

theorem uBar_mem [Nonempty A] (π : Θ → ℝ) : ∃ a ∈ E.Astar π, E.us a = E.uBar π := by
  have hne : (E.us '' E.Astar π).Nonempty := (astar_nonempty E π).image _
  obtain ⟨a, ha, h⟩ := hne.csSup_mem ((Set.toFinite _).image E.us)
  exact ⟨a, ha, h⟩

/-- the bound `Σ_a |uˢ(a)|` on sender payoffs -/
noncomputable def usBound : ℝ := ∑ a, |E.us a|

theorem abs_us_le (a : A) : |E.us a| ≤ usBound E :=
  Finset.single_le_sum (f := fun a => |E.us a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)

theorem abs_uBar_le [Nonempty A] (π : Θ → ℝ) : |E.uBar π| ≤ usBound E := by
  obtain ⟨a, _, ha⟩ := uBar_mem E π; rw [← ha]; exact abs_us_le E a

theorem abs_recvValue_le (α : ReceiverStrategy Θ A) (h : Hist Θ) :
    |recvValue E α h| ≤ usBound E := by
  unfold recvValue usBound
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have : (α h a).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)
  nlinarith [abs_nonneg (E.us a)]

theorem bdd_recvValue (α : ReceiverStrategy Θ A) : Bdd (recvValue E α) :=
  ⟨_, abs_recvValue_le E α⟩

theorem pmf_fintype_sum_toReal {Z : Type*} [Fintype Z] (q : PMF Z) : ∑ z, (q z).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun z _ => PMF.apply_ne_top q z)]
  have : ∑ z, q z = 1 := by rw [← tsum_fintype (L := SummationFilter.unconditional Z)]; exact q.tsum_coe
  rw [this, ENNReal.toReal_one]

theorem recvValue_le_uBar (α : ReceiverStrategy Θ A) (h : Hist Θ) (π : Θ → ℝ)
    (hα : ∀ a, α h a ≠ 0 → a ∈ E.Astar π) : recvValue E α h ≤ E.uBar π := by
  unfold recvValue
  calc ∑ a, (α h a).toReal * E.us a ≤ ∑ a, (α h a).toReal * E.uBar π := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : α h a = 0
        · simp [ha]
        · exact mul_le_mul_of_nonneg_left (us_le_uBar E (hα a ha)) ENNReal.toReal_nonneg
    _ = E.uBar π := by rw [← Finset.sum_mul, pmf_fintype_sum_toReal, one_mul]

theorem uLow_le_recvValue [Nonempty A] (α : ReceiverStrategy Θ A) (h : Hist Θ) (π : Θ → ℝ)
    (hα : ∀ a, α h a ≠ 0 → a ∈ E.Astar π) : E.uLow π ≤ recvValue E α h := by
  unfold recvValue
  calc E.uLow π = ∑ a, (α h a).toReal * E.uLow π := by
        rw [← Finset.sum_mul, pmf_fintype_sum_toReal, one_mul]
    _ ≤ ∑ a, (α h a).toReal * E.us a := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : α h a = 0
        · simp [ha]
        · exact mul_le_mul_of_nonneg_left
            (csInf_le ((Set.toFinite _).image _ |>.bddBelow) ⟨a, hα a ha, rfl⟩)
            ENNReal.toReal_nonneg

/-! ### The law of the receiver's information set -/

/-- The law of the receiver's information set. -/
noncomputable def recvMarg (p : PMF ℕ) (σs : SenderStrategy Θ) : PMF (Hist Θ) :=
  E.prior.bind fun θ => p.bind fun t => σs.recvLaw θ t

theorem senderPayoff_eq (p : PMF ℕ) (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) :
    senderPayoff E p σs α = expect (recvMarg E p σs) (recvValue E α) := by
  unfold recvMarg
  rw [expect_bind _ _ (bdd_recvValue E α), expect_fintype]
  unfold senderPayoff Environment.π0
  congr 1; ext θ; congr 1
  rw [expect_bind _ _ (bdd_recvValue E α)]
  rfl

theorem recvMarg_apply (p : PMF ℕ) (σs : SenderStrategy Θ) (h : Hist Θ) :
    recvMarg E p σs h = ∑ θ, E.prior θ * ∑' t, p t * σs.recvLaw θ t h := by
  unfold recvMarg
  rw [PMF.bind_apply, tsum_fintype]
  rfl

variable {E} {p : PMF ℕ} {σs : SenderStrategy Θ} {ν : ConditionalLaw (Play Θ)}

theorem recvInfo_nonempty_of_marg (hν : IsCPS p ν) (hind : IsInduced E p σs ν) {h : Hist Θ}
    (hh : recvMarg E p σs h ≠ 0) : (recvInfo p h).Nonempty := by
  rw [recvMarg_apply] at hh
  obtain ⟨θ, -, hθ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  rw [← nu_recv_theta hν hind h θ] at hθ
  by_contra hc
  rw [Set.not_nonempty_iff_eq_empty] at hc
  rw [hc, Set.empty_inter, hν.empty _ subset_rfl (feasible_nonempty E p)] at hθ
  exact hθ rfl

theorem recvBelief_simplex (hν : IsCPS p ν) {h : Hist Θ} (hR : (recvInfo p h).Nonempty) :
    recvBelief ν p h ∈ stdSimplex ℝ Θ := by
  have hRs : recvInfo p h ⊆ feasibleSet p := fun P hP => hP.1
  refine ⟨fun θ => ENNReal.toReal_nonneg, ?_⟩
  unfold recvBelief
  rw [← ENNReal.toReal_sum (fun θ _ => ne_top_of_le_ne_top ENNReal.one_ne_top
    (cps_le_one hν hRs hR _))]
  simp only [← cpsM_apply hν hRs hR]
  rw [← measure_biUnion_finset (fun i _ j _ hij => Set.disjoint_left.2
    fun P h1 h2 => hij (h1.symm.trans h2)) (fun _ _ => mset _)]
  have : (⋃ θ ∈ (Finset.univ : Finset Θ), {P : Play Θ | P.θ = θ}) = Set.univ := by
    ext P; simp
  rw [this, cpsM_apply, hν.univ _ hRs hR, ENNReal.toReal_one]

theorem prior_simplex (E : Environment Θ A) : E.π0 ∈ stdSimplex ℝ Θ :=
  ⟨fun θ => ENNReal.toReal_nonneg, by unfold Environment.π0; exact pmf_fintype_sum_toReal _⟩

/-- the receiver's posterior as a point of the simplex (the prior off the reachable sets) -/
noncomputable def post (E : Environment Θ A) (hν : IsCPS p ν) (h : Hist Θ) : Belief Θ := by
  classical
  exact if hR : (recvInfo p h).Nonempty then ⟨recvBelief ν p h, recvBelief_simplex hν hR⟩
    else ⟨E.π0, prior_simplex E⟩

theorem post_eq (hν : IsCPS p ν) {h : Hist Θ} (hR : (recvInfo p h).Nonempty) :
    (post E hν h : Θ → ℝ) = recvBelief ν p h := by
  unfold post; rw [dif_pos hR]; rfl

/-- Bayes rule in real numbers: `μ(θ | h) · P(h) = P(θ, h)`. -/
theorem post_mul_marg (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (h : Hist Θ) (θ : Θ) :
    (post E hν h : Θ → ℝ) θ * (recvMarg E p σs h).toReal =
      (E.prior θ * ∑' t, p t * σs.recvLaw θ t h).toReal := by
  by_cases hm : recvMarg E p σs h = 0
  · rw [hm, ENNReal.toReal_zero, mul_zero]
    rw [recvMarg_apply, Finset.sum_eq_zero_iff] at hm
    rw [hm θ (Finset.mem_univ _), ENNReal.toReal_zero]
  · have hR := recvInfo_nonempty_of_marg hν hind hm
    rw [post_eq hν hR]
    unfold recvBelief
    rw [← ENNReal.toReal_mul, recvMarg_apply, ← nu_recv hν hind h, recv_bayes hν hind h hR θ]

theorem bayesPlausible_post (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (θ : Θ) :
    expect (recvMarg E p σs) (fun h => (post E hν h : Θ → ℝ) θ) = E.π0 θ := by
  unfold expect
  simp only [mul_comm ((recvMarg E p σs _).toReal), post_mul_marg hν hind]
  rw [← ENNReal.tsum_toReal_eq]
  · rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    rfl
  · intro h
    refine ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    calc ∑' t, p t * σs.recvLaw θ t h ≤ ∑' t, p t * 1 :=
          ENNReal.tsum_le_tsum fun t => by gcongr; exact PMF.coe_le_one _ _
      _ = 1 := by simp

end Infra

end SelectiveDisclosure


/-! Off-path beliefs after a deviation in the initial experiment: type 0 pins them. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- A receiver information set reached with positive probability starts with an initial pair
whose experiment is chosen with positive probability. -/
theorem recvLaw_head (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) {hr : Hist Θ}
    (h : σs.recvLaw θ t hr ≠ 0) :
    ∃ σ0 s0 rest, σs.init σ0 ≠ 0 ∧ hr = (σ0, s0) :: rest := by
  unfold SenderStrategy.recvLaw SenderStrategy.contExp SenderStrategy.contDisc at h
  rw [← PMF.mem_support_iff] at h
  simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at h
  obtain ⟨σ0, hσ0, s0, hs0, hs, hhs, D, -, rfl⟩ := h
  rw [PMF.mem_support_iff] at hσ0 hhs
  obtain ⟨⟨rest, rfl⟩, -, -⟩ := addRun_support σs θ t _ _ _ hhs
  exact ⟨σ0, s0, ((rest.zipIdx 1).filter (fun y => y.2 ∈ D)).map Prod.fst, hσ0, rfl⟩

theorem recvLaw_head' (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) {hr : Hist Θ}
    (h : σs.recvLaw θ t hr ≠ 0) :
    ∃ σ0 s0 rest, σs.init σ0 ≠ 0 ∧ σ0 θ s0 ≠ 0 ∧ hr = (σ0, s0) :: rest := by
  unfold SenderStrategy.recvLaw SenderStrategy.contExp SenderStrategy.contDisc at h
  rw [← PMF.mem_support_iff] at h
  simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at h
  obtain ⟨σ0, hσ0, s0, hs0, hs, hhs, D, -, rfl⟩ := h
  rw [PMF.mem_support_iff] at hσ0 hhs hs0
  obtain ⟨⟨rest, rfl⟩, -, -⟩ := addRun_support σs θ t _ _ _ hhs
  exact ⟨σ0, s0, ((rest.zipIdx 1).filter (fun y => y.2 ∈ D)).map Prod.fst, hσ0, hs0, rfl⟩

/-- Plays whose full history begins with the initial pair `x`. -/
def initClass (p : PMF ℕ) (x : Experiment Θ × ℕ) : Set (Play Θ) :=
  {P | Feasible p P ∧ [x] <+: P.hs}

theorem recvInfo_sub_initClass (p : PMF ℕ) (x : Experiment Θ × ℕ) :
    recvInfo p [x] ⊆ initClass p x := by
  intro P hP
  refine ⟨hP.1, ?_⟩
  obtain ⟨hf, hd⟩ := hP
  cases hhs : P.hs with
  | nil => exact absurd hhs hf.2.1
  | cons y rest =>
    rw [hhs] at hd
    simp only [disclosed, List.cons.injEq] at hd
    rw [hd.1]; exact ⟨rest, rfl⟩

theorem node_sub_initClass (p : PMF ℕ) (x : Experiment Θ × ℕ) (θ : Θ) (t : ℕ) :
    nodeSet p θ t [x] ⊆ initClass p x := fun P hP => ⟨hP.1, hP.2.2.2⟩

/-- The node of type `0` after the initial pair is a set of plays of the information set `[x]`. -/
theorem node0_sub_recvInfo (p : PMF ℕ) (x : Experiment Θ × ℕ) (θ : Θ) :
    nodeSet p θ 0 [x] ⊆ recvInfo p [x] ∩ {P | P.θ = θ} := by
  intro P hP
  obtain ⟨hf, hθ, ht, hpre⟩ := hP
  refine ⟨⟨hf, ?_⟩, hθ⟩
  have hlen : P.hs.length ≤ 1 := by have := hf.2.2.1; rw [ht] at this; simpa using this
  have heq : [x] = P.hs := hpre.eq_of_length (le_antisymm (by simpa using hpre.length_le) hlen)
  rw [← heq]; simp [disclosed]

theorem initClass_sub (p : PMF ℕ) (x : Experiment Θ × ℕ) : initClass p x ⊆ feasibleSet p :=
  fun P hP => hP.1

theorem initClass_cover (p : PMF ℕ) (x : Experiment Θ × ℕ) :
    initClass p x ⊆ ⋃ i : ℕ × Θ, nodeSet p i.2 i.1 [x] := by
  intro P hP
  exact Set.mem_iUnion.2 ⟨(P.t, P.θ), hP.1, rfl, rfl, hP.2⟩

/-- After any initial pair `(σ₀, s₀)`, the type-0 node in a state `θ` with `σ₀(s₀|θ) > 0` has
positive conditional probability given the class of plays that begin with `(σ₀, s₀)`. -/
theorem node0_pos {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν) (hind : IsInduced E p σs ν)
    (σ₀ : Experiment Θ) (s₀ : ℕ) (θ : Θ) (hp0 : p 0 ≠ 0) (hq : σ₀ θ s₀ ≠ 0) :
    ν (initClass p (σ₀, s₀)) (nodeSet p θ 0 [(σ₀, s₀)]) ≠ 0 := by
  set x : Experiment Θ × ℕ := (σ₀, s₀)
  set Ψ := initClass p x
  have hΨF : Ψ ⊆ feasibleSet p := initClass_sub p x
  -- the type-0 play in state θ
  set P0 : Play Θ := ⟨θ, 0, [x], ∅⟩
  have hP0 : Feasible p P0 := by
    refine ⟨hp0, by simp [P0], by simp [P0], ?_, by simp [P0]⟩
    intro y hy; simp [P0] at hy; subst hy; exact hq
  have hP0node : P0 ∈ nodeSet p θ 0 [x] := ⟨hP0, rfl, rfl, List.prefix_refl _⟩
  have hΨne : Ψ.Nonempty := ⟨P0, node_sub_initClass p x θ 0 hP0node⟩
  -- some node of the class has positive conditional probability
  obtain ⟨⟨t1, θ1⟩, hpos1⟩ : ∃ i : ℕ × Θ, ν Ψ (nodeSet p i.2 i.1 [x]) ≠ 0 := by
    by_contra hall
    push_neg at hall
    have h1 : ν Ψ Ψ = 1 := hν.supported Ψ hΨF hΨne
    have h2 : cpsM hν Ψ hΨF hΨne (⋃ i : ℕ × Θ, nodeSet p i.2 i.1 [x]) = 0 := by
      rw [measure_iUnion_null_iff]
      intro i; rw [cpsM_apply]; exact hall i
    have h3 := measure_mono_null (initClass_cover p x) h2
    rw [cpsM_apply, h1] at h3
    exact one_ne_zero h3
  set X := nodeSet p θ 0 ([] : Hist Θ)
  set Y := nodeSet p θ1 t1 ([] : Hist Θ)
  set X' := nodeSet p θ 0 [x]
  set Y' := nodeSet p θ1 t1 [x]
  have hY'ne : Y'.Nonempty := by
    rcases Set.eq_empty_or_nonempty Y' with hc | hc
    · rw [hc] at hpos1; exact absurd (hν.empty Ψ hΨF hΨne) hpos1
    · exact hc
  obtain ⟨Q, hQ⟩ := hY'ne
  have hpt1 : p t1 ≠ 0 := by have := hQ.1.1; rw [hQ.2.2.1] at this; exact this
  have hXF : X ∪ Y ⊆ feasibleSet p := Set.union_subset (fun P hP => hP.1) (fun P hP => hP.1)
  have hXne : (X ∪ Y).Nonempty := ⟨P0, Or.inl ⟨hP0, rfl, rfl, List.nil_prefix⟩⟩
  have hXpos : ν (X ∪ Y) X ≠ 0 := by
    have hc := hν.chain X (X ∪ Y) (feasibleSet p) Set.subset_union_left hXF le_rfl hXne
    have hr : ν (feasibleSet p) X ≠ 0 := by
      rw [hind.root]; exact mul_ne_zero (E.prior_pos θ) hp0
    intro h0; rw [h0, zero_mul] at hc; exact hr hc.symm
  have hYpos : ν (X ∪ Y) Y ≠ 0 := by
    have hc := hν.chain Y (X ∪ Y) (feasibleSet p) Set.subset_union_right hXF le_rfl hXne
    have hr : ν (feasibleSet p) Y ≠ 0 := by
      rw [hind.root]; exact mul_ne_zero (E.prior_pos θ1) hpt1
    intro h0; rw [h0, zero_mul] at hc; exact hr hc.symm
  have hX'Ψ : X' ∪ Y' ⊆ Ψ :=
    Set.union_subset (node_sub_initClass p x θ 0) (node_sub_initClass p x θ1 t1)
  have hX'ne : (X' ∪ Y').Nonempty := ⟨Q, Or.inr hQ⟩
  have hY'pos : ν (X' ∪ Y') Y' ≠ 0 := by
    have hc := hν.chain Y' (X' ∪ Y') Ψ Set.subset_union_right hX'Ψ hΨF hX'ne
    intro h0; rw [h0, zero_mul] at hc; exact hpos1 hc.symm
  have hodds := hind.odds_init θ θ1 0 t1 σ₀ s₀
  unfold OddsCond at hodds
  have hX'pos : ν (X' ∪ Y') X' ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at hodds
    exact (mul_ne_zero (mul_ne_zero hY'pos hq) hXpos) hodds.symm
  have hΨX' : ν Ψ X' ≠ 0 := by
    have hc := hν.chain X' (X' ∪ Y') Ψ Set.subset_union_left hX'Ψ hΨF hX'ne
    have hU : ν Ψ (X' ∪ Y') ≠ 0 := by
      intro h0
      exact hpos1 (le_antisymm (h0 ▸ cps_mono hν hΨF hΨne Set.subset_union_right) (zero_le))
    rw [← hc]; exact mul_ne_zero hX'pos hU
  exact hΨX'

/-- **Type 0 pins the belief after an initial pair.** If type `0` has positive probability and
the outcome `s₀` of `σ₀` has positive probability in state `θ`, then in every induced CPS the
receiver's belief at the information set `[(σ₀, s₀)]` gives `θ` positive probability, even when
`σ₀` is never chosen. -/
theorem recvBelief_init_pos {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν) (hind : IsInduced E p σs ν)
    (σ₀ : Experiment Θ) (s₀ : ℕ) (θ : Θ) (hp0 : p 0 ≠ 0) (hq : σ₀ θ s₀ ≠ 0) :
    0 < recvBelief ν p [(σ₀, s₀)] θ := by
  set x : Experiment Θ × ℕ := (σ₀, s₀)
  set Ψ := initClass p x
  have hΨF : Ψ ⊆ feasibleSet p := initClass_sub p x
  set P0 : Play Θ := ⟨θ, 0, [x], ∅⟩
  have hP0 : Feasible p P0 := by
    refine ⟨hp0, by simp [P0], by simp [P0], ?_, by simp [P0]⟩
    intro y hy; simp [P0] at hy; subst hy; exact hq
  have hP0node : P0 ∈ nodeSet p θ 0 [x] := ⟨hP0, rfl, rfl, List.prefix_refl _⟩
  have hΨne : Ψ.Nonempty := ⟨P0, node_sub_initClass p x θ 0 hP0node⟩
  have hΨX' : ν Ψ (nodeSet p θ 0 [x]) ≠ 0 := node0_pos hν hind σ₀ s₀ θ hp0 hq
  -- pass to the information set
  set R := recvInfo p [x]
  have hRΨ : R ⊆ Ψ := recvInfo_sub_initClass p x
  have hRne : R.Nonempty := ⟨P0, (node0_sub_recvInfo p x θ hP0node).1⟩
  have hC : ν Ψ (R ∩ {P | P.θ = θ}) ≠ 0 := by
    intro h0
    exact hΨX' (le_antisymm (h0 ▸ cps_mono hν hΨF hΨne (node0_sub_recvInfo p x θ)) (zero_le))
  have hRF : R ⊆ feasibleSet p := hRΨ.trans hΨF
  have hRC : ν R (R ∩ {P | P.θ = θ}) ≠ 0 := by
    have hc := hν.chain (R ∩ {P | P.θ = θ}) R Ψ Set.inter_subset_left hRΨ hΨF hRne
    intro h0; rw [h0, zero_mul] at hc; exact hC hc.symm
  have hge : ν R (R ∩ {P | P.θ = θ}) ≤ ν R {P | P.θ = θ} :=
    cps_mono hν hRF hRne Set.inter_subset_right
  unfold recvBelief
  exact ENNReal.toReal_pos (fun h0 => hRC (le_antisymm (h0 ▸ hge) (zero_le)))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (cps_le_one hν hRF hRne _))

end Infra

end SelectiveDisclosure


/-! Two-sided bounds on the receiver's belief after an initial pair, from type 0. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem node_sub_root (p : PMF ℕ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    nodeSet p θ t h ⊆ nodeSet p θ t [] :=
  fun P hP => ⟨hP.1, hP.2.1, hP.2.2.1, List.nil_prefix⟩

/-- Cross-multiplied odds between two nodes after the initial pair, relative to the class of plays
beginning with it. -/
theorem init_cross {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν) (hind : IsInduced E p σs ν)
    (σ₀ : Experiment Θ) (s₀ : ℕ) (hΨne : (initClass p (σ₀, s₀)).Nonempty)
    (θ θ' : Θ) (t t' : ℕ) :
    ν (initClass p (σ₀, s₀)) (nodeSet p θ t [(σ₀, s₀)]) *
        (σ₀ θ' s₀ * ν (feasibleSet p) (nodeSet p θ' t' [])) =
      ν (initClass p (σ₀, s₀)) (nodeSet p θ' t' [(σ₀, s₀)]) *
        (σ₀ θ s₀ * ν (feasibleSet p) (nodeSet p θ t [])) := by
  set x : Experiment Θ × ℕ := (σ₀, s₀)
  set Ψ := initClass p x
  have hΨF : Ψ ⊆ feasibleSet p := initClass_sub p x
  set X := nodeSet p θ t ([] : Hist Θ)
  set Y := nodeSet p θ' t' ([] : Hist Θ)
  set X' := nodeSet p θ t [x]
  set Y' := nodeSet p θ' t' [x]
  have hXX : X' ⊆ X := node_sub_root p θ t [x]
  have hYY : Y' ⊆ Y := node_sub_root p θ' t' [x]
  have hU : X' ∪ Y' ⊆ Ψ :=
    Set.union_subset (node_sub_initClass p x θ t) (node_sub_initClass p x θ' t')
  rcases Set.eq_empty_or_nonempty (X' ∪ Y') with hUe | hUne
  · have h1 : X' = ∅ := Set.subset_eq_empty Set.subset_union_left hUe
    have h2 : Y' = ∅ := Set.subset_eq_empty Set.subset_union_right hUe
    rw [h1, h2, hν.empty Ψ hΨF hΨne, zero_mul, zero_mul]
  · have hV : (X ∪ Y).Nonempty := hUne.mono (Set.union_subset_union hXX hYY)
    have hVF : X ∪ Y ⊆ feasibleSet p := Set.union_subset (fun P hP => hP.1) (fun P hP => hP.1)
    have c1 := hν.chain X' (X' ∪ Y') Ψ Set.subset_union_left hU hΨF hUne
    have c2 := hν.chain Y' (X' ∪ Y') Ψ Set.subset_union_right hU hΨF hUne
    have c3 := hν.chain X (X ∪ Y) (feasibleSet p) Set.subset_union_left hVF le_rfl hV
    have c4 := hν.chain Y (X ∪ Y) (feasibleSet p) Set.subset_union_right hVF le_rfl hV
    have hodds := hind.odds_init θ θ' t t' σ₀ s₀
    unfold OddsCond at hodds
    rw [← c1, ← c2, ← c3, ← c4]
    calc ν (X' ∪ Y') X' * ν Ψ (X' ∪ Y') * (σ₀ θ' s₀ * (ν (X ∪ Y) Y * ν (feasibleSet p) (X ∪ Y)))
        = (ν (X' ∪ Y') X' * σ₀ θ' s₀ * ν (X ∪ Y) Y) * (ν Ψ (X' ∪ Y') * ν (feasibleSet p) (X ∪ Y)) := by
          ring
      _ = (ν (X' ∪ Y') Y' * σ₀ θ s₀ * ν (X ∪ Y) X) * (ν Ψ (X' ∪ Y') * ν (feasibleSet p) (X ∪ Y)) := by
          rw [hodds]
      _ = _ := by ring

/-- **Belief bounds after an initial pair.** At the information set `[(σ₀, s₀)]`, type 0 forces
`μ(θ) · p(0) π₀(θ') σ₀(s₀|θ') ≤ μ(θ') · π₀(θ) σ₀(s₀|θ)` for all states `θ, θ'`. -/
theorem recvBelief_init_le_ennreal {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν) (hind : IsInduced E p σs ν)
    (σ₀ : Experiment Θ) (s₀ : ℕ) (hp0 : p 0 ≠ 0) (hR : (recvInfo p [(σ₀, s₀)]).Nonempty)
    (θ θ' : Θ) :
    ν (recvInfo p [(σ₀, s₀)]) {P | P.θ = θ} * (p 0 * (E.prior θ' * σ₀ θ' s₀)) ≤
      ν (recvInfo p [(σ₀, s₀)]) {P | P.θ = θ'} * (E.prior θ * σ₀ θ s₀) := by
  set x : Experiment Θ × ℕ := (σ₀, s₀)
  set Ψ := initClass p x
  set R := recvInfo p [x]
  have hΨF : Ψ ⊆ feasibleSet p := initClass_sub p x
  have hRΨ : R ⊆ Ψ := recvInfo_sub_initClass p x
  have hRF : R ⊆ feasibleSet p := hRΨ.trans hΨF
  have hΨne : Ψ.Nonempty := hR.mono hRΨ
  set n : ℕ → ENNReal := fun t => ν Ψ (nodeSet p θ t [x])
  set n' := ν Ψ (nodeSet p θ' 0 [x])
  have hcross : ∀ t, n t * (σ₀ θ' s₀ * (E.prior θ' * p 0)) = n' * (σ₀ θ s₀ * (E.prior θ * p t)) := by
    intro t
    have := init_cross hν hind σ₀ s₀ hΨne θ θ' t 0
    rw [hind.root, hind.root] at this
    exact this
  -- the θ-part of the information set is covered by the θ-nodes
  have hcov : R ∩ {P | P.θ = θ} ⊆ ⋃ t, nodeSet p θ t [x] := by
    intro P ⟨hPR, hPθ⟩
    exact Set.mem_iUnion.2 ⟨P.t, (hRΨ hPR).1, hPθ, rfl, (hRΨ hPR).2⟩
  have hup : ν Ψ (R ∩ {P | P.θ = θ}) ≤ ∑' t, n t := by
    rw [← cpsM_apply hν hΨF hΨne]
    refine (measure_mono hcov).trans ((measure_iUnion_le _).trans (le_of_eq ?_))
    simp only [n, cpsM_apply]
  have hsum : (∑' t, n t) * (p 0 * (E.prior θ' * σ₀ θ' s₀)) = n' * (E.prior θ * σ₀ θ s₀) := by
    rw [← ENNReal.tsum_mul_right]
    have : ∀ t, n t * (p 0 * (E.prior θ' * σ₀ θ' s₀)) = n' * (E.prior θ * σ₀ θ s₀) * p t := by
      intro t
      calc n t * (p 0 * (E.prior θ' * σ₀ θ' s₀)) = n t * (σ₀ θ' s₀ * (E.prior θ' * p 0)) := by ring
        _ = n' * (σ₀ θ s₀ * (E.prior θ * p t)) := hcross t
        _ = n' * (E.prior θ * σ₀ θ s₀) * p t := by ring
    simp_rw [this]
    rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  have hlow : n' ≤ ν Ψ (R ∩ {P | P.θ = θ'}) :=
    cps_mono hν hΨF hΨne (node0_sub_recvInfo p x θ')
  have key : ν Ψ (R ∩ {P | P.θ = θ}) * (p 0 * (E.prior θ' * σ₀ θ' s₀)) ≤
      ν Ψ (R ∩ {P | P.θ = θ'}) * (E.prior θ * σ₀ θ s₀) := by
    calc _ ≤ (∑' t, n t) * (p 0 * (E.prior θ' * σ₀ θ' s₀)) := by gcongr
      _ = n' * (E.prior θ * σ₀ θ s₀) := hsum
      _ ≤ _ := by gcongr
  -- divide by ν(R | Ψ)
  have hch : ∀ θ'', ν R {P | P.θ = θ''} * ν Ψ R = ν Ψ (R ∩ {P | P.θ = θ''}) := by
    intro θ''
    rw [cps_inter hν hRF hR, Set.inter_comm]
    exact hν.chain _ R Ψ Set.inter_subset_left hRΨ hΨF hR
  obtain ⟨P1, hP1⟩ := hR
  have hpos : ν Ψ R ≠ 0 := by
    have hq1 : σ₀ P1.θ s₀ ≠ 0 := by
      obtain ⟨hf, hd⟩ := hP1
      have hhs : P1.hs ≠ [] := hf.2.1
      obtain ⟨y, rest, hyr⟩ := List.exists_cons_of_ne_nil hhs
      rw [hyr] at hd
      simp only [disclosed, List.cons.injEq] at hd
      have := hf.2.2.2.1 y (by rw [hyr]; exact List.mem_cons_self)
      rw [hd.1] at this; exact this
    have h0 := node0_pos hν hind σ₀ s₀ P1.θ hp0 hq1
    intro hz
    exact h0 (le_antisymm (hz ▸ cps_mono hν hΨF hΨne
      ((node0_sub_recvInfo p x P1.θ).trans Set.inter_subset_left)) zero_le)
  have htop : ν Ψ R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (cps_le_one hν hΨF hΨne _)
  rw [← hch, ← hch] at key
  have key2 : ν R {P | P.θ = θ} * (p 0 * (E.prior θ' * σ₀ θ' s₀)) * ν Ψ R ≤
      ν R {P | P.θ = θ'} * (E.prior θ * σ₀ θ s₀) * ν Ψ R := by
    calc _ = ν R {P | P.θ = θ} * ν Ψ R * (p 0 * (E.prior θ' * σ₀ θ' s₀)) := by ring
      _ ≤ ν R {P | P.θ = θ'} * ν Ψ R * (E.prior θ * σ₀ θ s₀) := key
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_left hpos htop).1 key2

/-- Real form of the belief bounds after an initial pair. -/
theorem recvBelief_init_le {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {ν : ConditionalLaw (Play Θ)} (hν : IsCPS p ν) (hind : IsInduced E p σs ν)
    (σ₀ : Experiment Θ) (s₀ : ℕ) (hp0 : p 0 ≠ 0) (hR : (recvInfo p [(σ₀, s₀)]).Nonempty)
    (θ θ' : Θ) :
    recvBelief ν p [(σ₀, s₀)] θ * ((p 0).toReal * (E.π0 θ' * (σ₀ θ' s₀).toReal)) ≤
      recvBelief ν p [(σ₀, s₀)] θ' * (E.π0 θ * (σ₀ θ s₀).toReal) := by
  have hRF : recvInfo p [(σ₀, s₀)] ⊆ feasibleSet p := fun P hP => hP.1
  have key := recvBelief_init_le_ennreal hν hind σ₀ s₀ hp0 hR θ θ'
  have hfin : ν (recvInfo p [(σ₀, s₀)]) {P | P.θ = θ'} * (E.prior θ * σ₀ θ s₀) ≠ ⊤ :=
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (cps_le_one hν hRF hR _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
  have := ENNReal.toReal_mono hfin key
  simp only [ENNReal.toReal_mul] at this
  unfold recvBelief Environment.π0
  exact this

end Infra

end SelectiveDisclosure


/-! A PEBE whose initial experiments are fully revealing earns at most `V̲(π₀)`. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
variable {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ} {α : ReceiverStrategy Θ A}
  {ν : ConditionalLaw (Play Θ)}

theorem recvMarg_ne_zero' {t : ℕ} (ht : p t ≠ 0) {θ : Θ} {hr : Hist Θ}
    (h : σs.recvLaw θ t hr ≠ 0) : recvMarg E p σs hr ≠ 0 := by
  rw [recvMarg_apply]
  intro hz
  rw [Finset.sum_eq_zero_iff] at hz
  have := hz θ (Finset.mem_univ _)
  rw [mul_eq_zero] at this
  rcases this with h0 | h0
  · exact E.prior_pos θ h0
  · rw [ENNReal.tsum_eq_zero] at h0
    exact mul_ne_zero ht h (h0 t)

theorem belief_of_sure (hν : IsCPS p ν) {h : Hist Θ} {θ : Θ} (hR : (recvInfo p h).Nonempty)
    (hsub : recvInfo p h ⊆ {P : Play Θ | P.θ = θ}) : recvBelief ν p h = Pi.single θ 1 := by
  have hRs : recvInfo p h ⊆ feasibleSet p := fun P hP => hP.1
  ext θ'
  unfold recvBelief
  by_cases hθ : θ' = θ
  · subst hθ; rw [cps_eq_one hν hRs hR hsub]; simp
  · have : ν (recvInfo p h) {P | P.θ = θ'} = 0 := by
      rw [cps_inter hν hRs hR]
      have : {P : Play Θ | P.θ = θ'} ∩ recvInfo p h = ∅ := by
        ext P; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h1 h2; exact hθ (h1.symm.trans (hsub h2))
      rw [this, hν.empty _ hRs hR]
    rw [this]; simp [Pi.single_apply, hθ]

/-- On the support of `recvLaw θ t` (with `p t > 0`), if every initial experiment used is fully
revealing, the receiver is sure of `θ` and the sender gets at most `u(θ)`. -/
theorem recvValue_le_uState_of_FR (hpebe : IsPEBE E p σs α ν)
    (hFR : ∀ σ₀, σs.init σ₀ ≠ 0 → FullyRevealing σ₀) {θ : Θ} {t : ℕ} (ht : p t ≠ 0)
    {h : Hist Θ} (hh : σs.recvLaw θ t h ≠ 0) : recvValue E α h ≤ E.uState θ := by
  have hν := hpebe.1
  have hR : (recvInfo p h).Nonempty :=
    recvInfo_nonempty_of_marg hν hpebe.2.1 (recvMarg_ne_zero' ht hh)
  obtain ⟨σ0, s0, rest, hσ0, hpos, rfl⟩ := recvLaw_head' σs θ t hh
  have hsub : recvInfo p ((σ0, s0) :: rest) ⊆ {P : Play Θ | P.θ = θ} := by
    intro P hP
    obtain ⟨hf, hd⟩ := hP
    obtain ⟨y, r, hyr⟩ := List.exists_cons_of_ne_nil hf.2.1
    rw [hyr] at hd
    simp only [disclosed, List.cons.injEq] at hd
    have hq := hf.2.2.2.1 y (by rw [hyr]; exact List.mem_cons_self)
    rw [hd.1] at hq
    exact hFR σ0 hσ0 P.θ θ s0 hq hpos
  have hbel := belief_of_sure hν hR hsub
  have hα := hpebe.2.2.1 _ hR
  rw [hbel] at hα
  exact recvValue_le_uBar E α _ _ hα

theorem payoff_le_VLow_of_FR [Nonempty A] (hpebe : IsPEBE E p σs α ν)
    (hFR : ∀ σ₀, σs.init σ₀ ≠ 0 → FullyRevealing σ₀) : senderPayoff E p σs α ≤ E.VLow := by
  unfold senderPayoff Environment.VLow
  refine Finset.sum_le_sum fun θ _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hb : ∀ t, (p t).toReal * expect (σs.recvLaw θ t) (recvValue E α) ≤
      (p t).toReal * E.uState θ := by
    intro t
    by_cases ht : p t = 0
    · simp [ht]
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      calc expect (σs.recvLaw θ t) (recvValue E α)
          ≤ expect (σs.recvLaw θ t) (fun _ => E.uState θ) :=
            expect_mono _ (bdd_recvValue E α) ⟨|E.uState θ|, fun _ => le_rfl⟩
              (fun h hh => recvValue_le_uState_of_FR hpebe hFR ht hh)
        _ = E.uState θ := expect_const _ _
  calc ∑' t, (p t).toReal * expect (σs.recvLaw θ t) (recvValue E α)
      ≤ ∑' t, (p t).toReal * E.uState θ :=
        (summable_mul p (bdd_expect (fun t => σs.recvLaw θ t) (bdd_recvValue E α))).tsum_le_tsum hb
          ((pmf_summable_toReal p).mul_right _)
    _ = E.uState θ := by rw [tsum_mul_right, pmf_tsum_toReal, one_mul]

end Infra

end SelectiveDisclosure


/-! The three-action example environment of Section 4 / Appendix F (prior `1/2`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

/-- receiver payoffs `uʳ(θ₀, ·) = (0, -1/3, -1)`, `uʳ(θ₁, ·) = (0, 2/3, 1)`: at belief `x = π(θ₁)`
the actions are worth `0`, `x - 1/3`, `2x - 1`. -/
noncomputable def exUr : Fin 2 → Fin 3 → ℝ := ![![0, -1/3, -1], ![0, 2/3, 1]]

/-- the example environment with uniform prior -/
noncomputable def exEnv : Environment (Fin 2) (Fin 3) where
  prior := PMF.uniformOfFintype (Fin 2)
  prior_pos := fun θ => by simp [PMF.uniformOfFintype_apply]
  us := ![0, 2, 3]
  ur := exUr

theorem exEnv_us : exEnv.us = ![0, 2, 3] := rfl

theorem exEnv_π0 (θ : Fin 2) : exEnv.π0 θ = 1 / 2 := by
  simp [Environment.π0, exEnv, PMF.uniformOfFintype_apply]

theorem exEnv_recvPayoff (π : Fin 2 → ℝ) (a : Fin 3) :
    exEnv.recvPayoff π a = π 0 * exUr 0 a + π 1 * exUr 1 a := by
  simp [Environment.recvPayoff, exEnv, Fin.sum_univ_two]

theorem exEnv_br : ∀ π ∈ stdSimplex ℝ (Fin 2), ∀ a, a ∈ exEnv.Astar π ↔ π 1 ∈ region3 a := by
  intro π hπ a
  have hsum : π 0 + π 1 = 1 := by have := hπ.2; simpa [Fin.sum_univ_two] using this
  have h0 : 0 ≤ π 0 := hπ.1 0
  have h1 : 0 ≤ π 1 := hπ.1 1
  simp only [Environment.Astar, Set.mem_setOf_eq, exEnv_recvPayoff]
  constructor
  · intro h
    have e0 := h 0
    have e1 := h 1
    have e2 := h 2
    fin_cases a <;> simp [exUr, region3] at e0 e1 e2 ⊢ <;>
      constructor <;> linarith
  · intro hx a'
    fin_cases a <;> fin_cases a' <;> simp [exUr, region3] at hx ⊢ <;> linarith [hx.1, hx.2]

/-- the type distribution of Appendix F -/
noncomputable def pFg (t : ℕ) : ℝ := if t = 0 then 1 / 3 else 1 / 3 * (1 / 2) ^ (t - 1)

theorem pFg_nonneg (t : ℕ) : 0 ≤ pFg t := by unfold pFg; split_ifs <;> positivity

theorem pFg_succ (n : ℕ) : pFg (n + 1) = 1 / 3 * (1 / 2) ^ n := by simp [pFg]

theorem pFg_summable : Summable pFg := by
  refine Summable.of_nonneg_of_le pFg_nonneg (fun t => ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (2 / 3))
  cases t with
  | zero => simp [pFg]; norm_num
  | succ n => rw [pFg_succ, pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

theorem pFg_tsum : ∑' t, pFg t = 1 := by
  rw [pFg_summable.tsum_eq_zero_add]
  simp only [pFg_succ]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  simp [pFg]; norm_num

/-- `p(0) = 1/3`, `p(t) = (1/3)(1/2)^{t-1}` -/
noncomputable def pF : PMF ℕ :=
  ⟨fun t => ENNReal.ofReal (pFg t), by
    rw [ENNReal.summable.hasSum_iff, ← ENNReal.ofReal_tsum_of_nonneg pFg_nonneg pFg_summable,
      pFg_tsum, ENNReal.ofReal_one]⟩

theorem pF_toReal (t : ℕ) : (pF t).toReal = pFg t := ENNReal.toReal_ofReal (pFg_nonneg t)

theorem pF_zero : (pF 0).toReal = 1 / 3 := by rw [pF_toReal]; simp [pFg]

theorem pF_pos (t : ℕ) (ht : 1 ≤ t) : (pF t).toReal = 1 / 3 * (1 / 2) ^ (t - 1) := by
  rw [pF_toReal]; simp [pFg]; omega

end Infra

end SelectiveDisclosure


/-! Compactness and semicontinuity facts on the space of distributions of beliefs (Lemma 4). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace SelectiveDisclosure

namespace Infra

section General

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [HasOuterApproxClosed X]

/-- `σ ↦ σ(F)` is upper semicontinuous for closed `F` (portmanteau). -/
theorem usc_measure_closed {F : Set X} (hF : IsClosed F) :
    UpperSemicontinuous fun σ : ProbabilityMeasure X => ((σ : Measure X) F).toReal := by
  intro σ y hy
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (L := 𝓝 σ) (μs := id) tendsto_id hF
  have hy0 : 0 < y := lt_of_le_of_lt ENNReal.toReal_nonneg hy
  have h1 : (σ : Measure X) F < ENNReal.ofReal y := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ F)]
    exact (ENNReal.ofReal_lt_ofReal_iff hy0).2 hy
  have := eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim h1)
  filter_upwards [this] with σ' h
  exact ENNReal.toReal_lt_of_lt_ofReal h

/-- `σ ↦ σ(G)` is lower semicontinuous for open `G` (portmanteau). -/
theorem lsc_measure_open {G : Set X} (hG : IsOpen G) :
    LowerSemicontinuous fun σ : ProbabilityMeasure X => (σ : Measure X) G := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro σ
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto (L := 𝓝 σ) (μs := id) tendsto_id hG

theorem integral_const_prob (σ : ProbabilityMeasure X) (c : ℝ) :
    ∫ _x, c ∂(σ : Measure X) = c := by
  simp

/-- The integral of a function with finitely many values and closed superlevel sets is upper
semicontinuous in the measure. -/
theorem usc_integral_finite :
    ∀ (n : ℕ) (f : X → ℝ) (V : Finset ℝ), V.card ≤ n → (∀ x, f x ∈ V) →
      (∀ c, IsClosed {x | c ≤ f x}) →
      UpperSemicontinuous fun σ : ProbabilityMeasure X => ∫ x, f x ∂(σ : Measure X) := by
  intro n
  induction n with
  | zero =>
    intro f V hV hf _
    have : V = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hV)
    have hc : ∀ x, f x = 0 := fun x => by have := hf x; simp_all
    have : (fun σ : ProbabilityMeasure X => ∫ x, f x ∂(σ : Measure X)) = fun _ => 0 := by
      funext σ; simp [hc]
    rw [this]; exact upperSemicontinuous_const
  | succ n ih =>
    intro f V hV hf hcl
    by_cases h1 : V.card ≤ 1
    · -- constant function
      have hconst : ∃ c, ∀ x, f x = c := by
        rcases Finset.card_le_one.1 h1 with hle
        by_cases hX : Nonempty X
        · obtain ⟨x0⟩ := hX
          exact ⟨f x0, fun x => hle _ (hf x) _ (hf x0)⟩
        · exact ⟨0, fun x => (hX ⟨x⟩).elim⟩
      obtain ⟨c, hc⟩ := hconst
      have : (fun σ : ProbabilityMeasure X => ∫ x, f x ∂(σ : Measure X)) = fun _ => c := by
        funext σ; simp [hc]
      rw [this]; exact upperSemicontinuous_const
    · push_neg at h1
      have hVne : V.Nonempty := Finset.card_pos.1 (by omega)
      set M := V.max' hVne with hM
      set V' := V.erase M with hV'
      have hV'card : V'.card = V.card - 1 := Finset.card_erase_of_mem (V.max'_mem hVne)
      have hV'ne : V'.Nonempty := Finset.card_pos.1 (by omega)
      set M' := V'.max' hV'ne with hM'
      have hM'V : M' ∈ V := Finset.mem_of_mem_erase (V'.max'_mem hV'ne)
      have hM'ne : M' ≠ M := Finset.ne_of_mem_erase (V'.max'_mem hV'ne)
      have hM'le : M' ≤ M := V.le_max' _ hM'V
      have hM'lt : M' < M := lt_of_le_of_ne hM'le hM'ne
      set g : X → ℝ := fun x => min (f x) M' with hg
      set F : Set X := {x | M ≤ f x} with hF
      have hgV : ∀ x, g x ∈ V' := by
        intro x
        by_cases hx : f x = M
        · simp only [hg, hx, min_eq_right hM'le]; exact V'.max'_mem hV'ne
        · have hxV' : f x ∈ V' := Finset.mem_erase.2 ⟨hx, hf x⟩
          have : f x ≤ M' := V'.le_max' _ hxV'
          simp only [hg, min_eq_left this]; exact hxV'
      have hgcl : ∀ c, IsClosed {x | c ≤ g x} := by
        intro c
        have : {x | c ≤ g x} = {x | c ≤ f x} ∩ {_x | c ≤ M'} := by
          ext x; simp [hg, le_min_iff]
        rw [this]
        exact (hcl c).inter (by by_cases hc : c ≤ M' <;> simp [hc])
      have ihg := ih g V' (by omega) hgV hgcl
      have hFcl : IsClosed F := hcl M
      have hdecomp : ∀ x, f x = g x + (M - M') * F.indicator (fun _ => (1 : ℝ)) x := by
        intro x
        by_cases hx : M ≤ f x
        · have hfx : f x = M := le_antisymm (V.le_max' _ (hf x)) hx
          simp [hg, hF, Set.indicator, hx, hfx, min_eq_right hM'le]
        · have hxV' : f x ∈ V' := Finset.mem_erase.2 ⟨fun h => hx h.ge, hf x⟩
          have : f x ≤ M' := V'.le_max' _ hxV'
          simp [hg, hF, Set.indicator, hx, min_eq_left this]
      -- measurability and boundedness
      have hmeas : ∀ (h : X → ℝ), (∀ c, IsClosed {x | c ≤ h x}) → Measurable h := fun h hh =>
        measurable_of_Ici fun c => (hh c).measurableSet
      have hbdd : ∀ (h : X → ℝ) (W : Finset ℝ), (∀ x, h x ∈ W) → ∀ x, ‖h x‖ ≤ ∑ w ∈ W, |w| :=
        fun h W hW x => by
          rw [Real.norm_eq_abs]
          exact Finset.single_le_sum (f := fun w => |w|) (fun w _ => abs_nonneg w) (hW x)
      have hint : ∀ σ : ProbabilityMeasure X, Integrable g (σ : Measure X) := fun σ =>
        Integrable.of_bound (hmeas g hgcl).aestronglyMeasurable (∑ w ∈ V', |w|)
          (Eventually.of_forall (hbdd g V' hgV))
      have hintF : ∀ σ : ProbabilityMeasure X,
          Integrable (fun x => (M - M') * F.indicator (fun _ => (1 : ℝ)) x) (σ : Measure X) :=
        fun σ => ((integrable_const (1 : ℝ)).indicator hFcl.measurableSet).const_mul _
      have heq : (fun σ : ProbabilityMeasure X => ∫ x, f x ∂(σ : Measure X)) =
          fun σ : ProbabilityMeasure X => (∫ x, g x ∂(σ : Measure X)) + (fun t => (M - M') * t)
            (((σ : Measure X) F).toReal) := by
        funext σ
        simp_rw [hdecomp]
        rw [integral_add (hint σ) (hintF σ), integral_const_mul,
          integral_indicator_const _ hFcl.measurableSet]
        simp [Measure.real]
      rw [heq]
      refine ihg.add ?_
      exact Continuous.comp_upperSemicontinuous (g := fun t : ℝ => (M - M') * t)
        (continuous_const.mul continuous_id) (usc_measure_closed hFcl)
        (fun a b hab => mul_le_mul_of_nonneg_left hab (by linarith))

end General

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

instance compactBelief : CompactSpace (Belief Θ) :=
  isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ Θ)

theorem continuous_coord (θ : Θ) : Continuous fun π : Belief Θ => (π : Θ → ℝ) θ :=
  (continuous_apply θ).comp continuous_subtype_val

theorem isClosed_astar (E : Environment Θ A) (a : A) :
    IsClosed {π : Belief Θ | a ∈ E.Astar (π : Θ → ℝ)} := by
  have : {π : Belief Θ | a ∈ E.Astar (π : Θ → ℝ)} =
      ⋂ a', {π : Belief Θ | E.recvPayoff (π : Θ → ℝ) a' ≤ E.recvPayoff (π : Θ → ℝ) a} := by
    ext π; simp [Environment.Astar]
  rw [this]
  refine isClosed_iInter fun a' => isClosed_le ?_ ?_ <;>
  · unfold Environment.recvPayoff
    exact continuous_finsetSum _ fun θ _ => (continuous_coord θ).mul continuous_const

theorem le_uBar_iff [Nonempty A] (E : Environment Θ A) (c : ℝ) (π : Θ → ℝ) :
    c ≤ E.uBar π ↔ ∃ a, a ∈ E.Astar π ∧ c ≤ E.us a := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := uBar_mem E π
    exact ⟨a, ha, he ▸ h⟩
  · rintro ⟨a, ha, hc⟩
    exact hc.trans (us_le_uBar E ha)

theorem isClosed_uBar_ge [Nonempty A] (E : Environment Θ A) (c : ℝ) :
    IsClosed {π : Belief Θ | c ≤ E.uBar (π : Θ → ℝ)} := by
  have : {π : Belief Θ | c ≤ E.uBar (π : Θ → ℝ)} =
      ⋃ a ∈ (Finset.univ.filter fun a => c ≤ E.us a),
        {π : Belief Θ | a ∈ E.Astar (π : Θ → ℝ)} := by
    ext π
    simp only [Set.mem_setOf_eq, le_uBar_iff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨a, ha, hc⟩; exact ⟨a, hc, ha⟩
    · rintro ⟨a, hc, ha⟩; exact ⟨a, ha, hc⟩
  rw [this]
  exact isClosed_biUnion_finset fun a _ => isClosed_astar E a

/-- `σ ↦ E_σ ū` is upper semicontinuous. -/
theorem usc_expUBar [Nonempty A] (E : Environment Θ A) :
    UpperSemicontinuous fun σ : ProbabilityMeasure (Belief Θ) => E.expUBar σ := by
  unfold Environment.expUBar
  refine usc_integral_finite _ (fun π : Belief Θ => E.uBar (π : Θ → ℝ))
    (Finset.univ.image E.us) le_rfl (fun π => ?_) (isClosed_uBar_ge E)
  obtain ⟨a, _, ha⟩ := uBar_mem E (π : Θ → ℝ)
  rw [← ha]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)

theorem coord_abs_le (π : Belief Θ) (θ : Θ) : |(π : Θ → ℝ) θ| ≤ 1 := by
  have h0 : 0 ≤ (π : Θ → ℝ) θ := π.2.1 θ
  have h1 : (π : Θ → ℝ) θ ≤ 1 :=
    (Finset.single_le_sum (fun θ' _ => π.2.1 θ') (Finset.mem_univ θ)).trans_eq π.2.2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- the coordinate as a bounded continuous function -/
noncomputable def coordBCF (θ : Θ) : Belief Θ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    (⟨fun π : Belief Θ => (π : Θ → ℝ) θ, continuous_coord θ⟩ : C(Belief Θ, ℝ)) 2
    (fun (π π' : Belief Θ) => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 := coord_abs_le π θ
      have h2 := coord_abs_le π' θ
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])

end Infra

end SelectiveDisclosure


/-! The three-action example environment satisfies Assumptions 1 and 2, with `V̄ = 5/2` and
`V̲ = 3/2`. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

theorem simplex_two {π : Fin 2 → ℝ} (hπ : π ∈ stdSimplex ℝ (Fin 2)) :
    π 0 = 1 - π 1 ∧ 0 ≤ π 1 ∧ π 1 ≤ 1 := by
  have hsum : π 0 + π 1 = 1 := by have := hπ.2; simpa [Fin.sum_univ_two] using this
  have h0 := hπ.1 0
  have h1 := hπ.1 1
  refine ⟨by linarith, h1, by linarith⟩

theorem ex_us (a : Fin 3) : exEnv.us a = ![0, 2, 3] a := rfl

/-- `ū ≤ 1 + 3π(θ₁)` -/
theorem ex_uBar_le {π : Fin 2 → ℝ} (hπ : π ∈ stdSimplex ℝ (Fin 2)) :
    exEnv.uBar π ≤ 1 + 3 * π 1 := by
  obtain ⟨-, h0, h1⟩ := simplex_two hπ
  obtain ⟨a, ha, he⟩ := uBar_mem exEnv π
  rw [← he, ex_us]
  rw [exEnv_br π hπ] at ha
  fin_cases a <;> simp [region3] at ha ⊢ <;> linarith [ha.1, ha.2]

/-- `ū < 1 + 3π(θ₁)` off the two kinks -/
theorem ex_uBar_lt {π : Fin 2 → ℝ} (hπ : π ∈ stdSimplex ℝ (Fin 2)) (h1 : π 1 ≠ 1 / 3)
    (h2 : π 1 ≠ 2 / 3) : exEnv.uBar π < 1 + 3 * π 1 := by
  obtain ⟨-, h0, h1'⟩ := simplex_two hπ
  obtain ⟨a, ha, he⟩ := uBar_mem exEnv π
  rw [← he, ex_us]
  rw [exEnv_br π hπ] at ha
  fin_cases a <;> simp [region3] at ha ⊢
  · linarith
  · have hl : (1 / 3 : ℝ) ≤ π 1 := by have := ha.1; norm_num at this ⊢; linarith
    have : 1 / 3 < π 1 := lt_of_le_of_ne hl (Ne.symm h1)
    linarith
  · have hl : (2 / 3 : ℝ) ≤ π 1 := by have := ha.1; norm_num at this ⊢; linarith
    have : 2 / 3 < π 1 := lt_of_le_of_ne hl (Ne.symm h2)
    linarith

theorem ex_uBar_le' (π : Belief (Fin 2)) :
    exEnv.uBar (π : Fin 2 → ℝ) ≤ 1 + 3 * (π : Fin 2 → ℝ) 1 := ex_uBar_le π.2

theorem ex_uBar_lt' (π : Belief (Fin 2)) (h1 : (π : Fin 2 → ℝ) 1 ≠ 1 / 3)
    (h2 : (π : Fin 2 → ℝ) 1 ≠ 2 / 3) :
    exEnv.uBar (π : Fin 2 → ℝ) < 1 + 3 * (π : Fin 2 → ℝ) 1 := ex_uBar_lt π.2 h1 h2

theorem uBar_eq_of {E : Environment (Fin 2) (Fin 3)} {π : Fin 2 → ℝ} {a : Fin 3}
    (ha : a ∈ E.Astar π) (hmax : ∀ b ∈ E.Astar π, E.us b ≤ E.us a) : E.uBar π = E.us a := by
  obtain ⟨a0, ha0, he⟩ := uBar_mem E π
  exact le_antisymm (he ▸ hmax a0 ha0) (us_le_uBar E ha)

/-- the two beliefs of the optimal experiment -/
noncomputable def b1 : Belief (Fin 2) :=
  ⟨![2 / 3, 1 / 3], fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

noncomputable def b2 : Belief (Fin 2) :=
  ⟨![1 / 3, 2 / 3], fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

theorem b1_one : (b1 : Fin 2 → ℝ) 1 = 1 / 3 := rfl
theorem b2_one : (b2 : Fin 2 → ℝ) 1 = 2 / 3 := rfl
theorem b1_zero : (b1 : Fin 2 → ℝ) 0 = 2 / 3 := rfl
theorem b2_zero : (b2 : Fin 2 → ℝ) 0 = 1 / 3 := rfl

theorem b1_ne_b2 : b1 ≠ b2 := by
  intro h
  have := congrArg (fun π : Belief (Fin 2) => (π : Fin 2 → ℝ) 1) h
  simp only [b1_one, b2_one] at this; norm_num at this

theorem eq_b1 {π : Belief (Fin 2)} (h : (π : Fin 2 → ℝ) 1 = 1 / 3) : π = b1 := by
  obtain ⟨h0, -, -⟩ := simplex_two π.2
  apply Subtype.ext; funext i; fin_cases i
  · have h' : π.1 1 = 1 / 3 := h
    have h0' : π.1 0 = 1 - π.1 1 := h0
    show π.1 0 = 2 / 3; rw [h0', h']; norm_num
  · exact h

theorem eq_b2 {π : Belief (Fin 2)} (h : (π : Fin 2 → ℝ) 1 = 2 / 3) : π = b2 := by
  obtain ⟨h0, -, -⟩ := simplex_two π.2
  apply Subtype.ext; funext i; fin_cases i
  · have h' : π.1 1 = 2 / 3 := h
    have h0' : π.1 0 = 1 - π.1 1 := h0
    show π.1 0 = 1 / 3; rw [h0', h']; norm_num
  · exact h

theorem ex_uBar_b1 : exEnv.uBar (b1 : Fin 2 → ℝ) = 2 := by
  have hr : b1.1 1 ∈ region3 1 := by
    rw [show b1.1 1 = 1 / 3 from rfl]; simp [region3]; norm_num
  have ha : (1 : Fin 3) ∈ exEnv.Astar (b1 : Fin 2 → ℝ) := (exEnv_br _ b1.2 1).2 hr
  rw [uBar_eq_of ha]; · rfl
  intro b hb
  have hb' := (exEnv_br _ b1.2 b).1 hb
  rw [show b1.1 1 = 1 / 3 from rfl] at hb'
  fin_cases b <;> simp [region3, ex_us] at hb' ⊢ <;> (try norm_num at hb' ⊢) <;> (try linarith [hb'.1])

theorem ex_uBar_b2 : exEnv.uBar (b2 : Fin 2 → ℝ) = 3 := by
  have hr : b2.1 1 ∈ region3 2 := by
    rw [show b2.1 1 = 2 / 3 from rfl]; simp [region3]; norm_num
  have ha : (2 : Fin 3) ∈ exEnv.Astar (b2 : Fin 2 → ℝ) := (exEnv_br _ b2.2 2).2 hr
  rw [uBar_eq_of ha]; · rfl
  intro b hb
  fin_cases b <;> simp [ex_us] <;> norm_num

theorem single_simplex (θ : Fin 2) : (Pi.single θ 1 : Fin 2 → ℝ) ∈ stdSimplex ℝ (Fin 2) :=
  ⟨fun i => by by_cases h : i = θ <;> simp [Pi.single_apply, h], by simp⟩

theorem ex_uState0 : exEnv.uState 0 = 0 := by
  unfold Environment.uState
  have ha : (0 : Fin 3) ∈ exEnv.Astar (Pi.single 0 1) := by
    rw [exEnv_br _ (single_simplex 0)]; simp [region3]
  rw [uBar_eq_of ha]; · rfl
  intro b hb
  rw [exEnv_br _ (single_simplex 0)] at hb
  fin_cases b <;> simp [region3, ex_us] at hb ⊢ <;> norm_num at hb

theorem ex_uState1 : exEnv.uState 1 = 3 := by
  unfold Environment.uState
  have ha : (2 : Fin 3) ∈ exEnv.Astar (Pi.single 1 1) := by
    rw [exEnv_br _ (single_simplex 1)]; simp [region3]; norm_num
  rw [uBar_eq_of ha]; · rfl
  intro b hb
  fin_cases b <;> simp [ex_us] <;> norm_num

theorem ex_VLow : exEnv.VLow = 3 / 2 := by
  unfold Environment.VLow
  rw [Fin.sum_univ_two, exEnv_π0, exEnv_π0, ex_uState0, ex_uState1]; norm_num

/-- Assumption 1 for the example -/
theorem ex_A1 : exEnv.Assumption1 := by
  intro a π hπ ha
  obtain ⟨hp0, h0, h1⟩ := simplex_two hπ
  rw [exEnv_br π hπ] at ha
  have hsing : ∀ (π' : Fin 2 → ℝ), π' ∈ stdSimplex ℝ (Fin 2) →
      (∀ b : Fin 3, π' 1 ∈ region3 b ↔ b = a) → exEnv.Astar π' = {a} := by
    intro π' hπ' hb
    ext b; rw [exEnv_br π' hπ', hb]; rfl
  fin_cases a
  · -- action 0: the degenerate belief on θ₀
    simp [region3] at ha
    refine ⟨Pi.single 0 1, single_simplex 0, fun θ hθ => ?_, hsing _ (single_simplex 0) ?_⟩
    · fin_cases θ
      · simp; linarith
      · simp at hθ
    · intro b; fin_cases b <;> simp [region3] <;> norm_num
  · -- action 2: the belief 1/2
    simp [region3] at ha
    have hm : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ stdSimplex ℝ (Fin 2) :=
      ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
    refine ⟨![1 / 2, 1 / 2], hm, fun θ hθ => ?_, hsing _ hm ?_⟩
    · fin_cases θ
      · simp; linarith
      · simp; linarith
    · intro b; fin_cases b <;> simp [region3] <;> norm_num
  · -- action 3: the degenerate belief on θ₁
    simp [region3] at ha
    refine ⟨Pi.single 1 1, single_simplex 1, fun θ hθ => ?_, hsing _ (single_simplex 1) ?_⟩
    · fin_cases θ
      · simp at hθ
      · simp; linarith
    · intro b; fin_cases b <;> simp [region3] <;> norm_num

/-! ### Assumption 2 -/

theorem measurable_uBar_ex : Measurable fun π : Belief (Fin 2) => exEnv.uBar (π : Fin 2 → ℝ) :=
  measurable_of_Ici fun c => (isClosed_uBar_ge exEnv c).measurableSet

theorem integrable_uBar_ex (σ : ProbabilityMeasure (Belief (Fin 2))) :
    Integrable (fun π : Belief (Fin 2) => exEnv.uBar (π : Fin 2 → ℝ)) (σ : Measure (Belief (Fin 2))) :=
  Integrable.of_bound measurable_uBar_ex.aestronglyMeasurable (usBound exEnv)
    (ae_of_all _ fun π => by rw [Real.norm_eq_abs]; exact abs_uBar_le exEnv _)

theorem integrable_coord_ex (σ : ProbabilityMeasure (Belief (Fin 2))) (θ : Fin 2) :
    Integrable (fun π : Belief (Fin 2) => (π : Fin 2 → ℝ) θ) (σ : Measure (Belief (Fin 2))) :=
  Integrable.of_bound (continuous_coord θ).measurable.aestronglyMeasurable 1
    (ae_of_all _ fun π => by rw [Real.norm_eq_abs]; exact coord_abs_le π θ)

theorem integrable_g_ex (σ : ProbabilityMeasure (Belief (Fin 2))) :
    Integrable (fun π : Belief (Fin 2) => 1 + 3 * (π : Fin 2 → ℝ) 1) (σ : Measure (Belief (Fin 2))) :=
  (integrable_const 1).add ((integrable_coord_ex σ 1).const_mul 3)

theorem integral_g_ex {σ : ProbabilityMeasure (Belief (Fin 2))} (hσ : exEnv.BayesPlausible σ) :
    ∫ π, (1 + 3 * (π : Fin 2 → ℝ) 1) ∂(σ : Measure (Belief (Fin 2))) = 5 / 2 := by
  rw [integral_add (integrable_const 1) ((integrable_coord_ex σ 1).const_mul 3),
    integral_const_mul, hσ 1, exEnv_π0]
  simp; norm_num

theorem expUBar_le_ex {σ : ProbabilityMeasure (Belief (Fin 2))} (hσ : exEnv.BayesPlausible σ) :
    exEnv.expUBar σ ≤ 5 / 2 := by
  unfold Environment.expUBar
  rw [← integral_g_ex hσ]
  exact integral_mono (integrable_uBar_ex σ) (integrable_g_ex σ) fun π => ex_uBar_le' π

/-- the optimal experiment `½ δ_{b₁} + ½ δ_{b₂}` -/
noncomputable def σstarEx : ProbabilityMeasure (Belief (Fin 2)) :=
  ⟨(2⁻¹ : ENNReal) • Measure.dirac b1 + (2⁻¹ : ENNReal) • Measure.dirac b2,
    ⟨by simp [Measure.add_apply, ENNReal.inv_two_add_inv_two]⟩⟩

theorem integral_two_point {σ : ProbabilityMeasure (Belief (Fin 2))} {m1 m2 : ENNReal}
    (hσ : (σ : Measure (Belief (Fin 2))) = m1 • Measure.dirac b1 + m2 • Measure.dirac b2)
    {f : Belief (Fin 2) → ℝ} (hf : Integrable f (σ : Measure (Belief (Fin 2)))) :
    ∫ π, f π ∂(σ : Measure (Belief (Fin 2))) = m1.toReal * f b1 + m2.toReal * f b2 := by
  rw [hσ] at hf ⊢
  rw [integral_add_measure (hf.mono_measure (Measure.le_add_right le_rfl))
      (hf.mono_measure (Measure.le_add_left le_rfl)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp

theorem σstarEx_coe : (σstarEx : Measure (Belief (Fin 2))) =
    (2⁻¹ : ENNReal) • Measure.dirac b1 + (2⁻¹ : ENNReal) • Measure.dirac b2 := rfl

theorem σstarEx_bp : exEnv.BayesPlausible σstarEx := by
  intro θ
  rw [integral_two_point σstarEx_coe (integrable_coord_ex σstarEx θ), exEnv_π0]
  fin_cases θ
  · show (2⁻¹ : ENNReal).toReal * (b1 : Fin 2 → ℝ) 0 + (2⁻¹ : ENNReal).toReal * (b2 : Fin 2 → ℝ) 0 = 1 / 2
    rw [b1_zero, b2_zero]; simp; norm_num
  · show (2⁻¹ : ENNReal).toReal * (b1 : Fin 2 → ℝ) 1 + (2⁻¹ : ENNReal).toReal * (b2 : Fin 2 → ℝ) 1 = 1 / 2
    rw [b1_one, b2_one]; simp; norm_num

theorem σstarEx_val : exEnv.expUBar σstarEx = 5 / 2 := by
  unfold Environment.expUBar
  rw [integral_two_point σstarEx_coe (integrable_uBar_ex σstarEx), ex_uBar_b1, ex_uBar_b2]
  simp; norm_num

theorem ex_Vbar : exEnv.Vbar = 5 / 2 := by
  unfold Environment.Vbar
  refine IsGreatest.csSup_eq ⟨⟨σstarEx, σstarEx_bp, σstarEx_val⟩, ?_⟩
  rintro v ⟨σ, hσ, rfl⟩
  exact expUBar_le_ex hσ

/-- an optimal experiment is concentrated on `{b₁, b₂}` -/
theorem optimal_two_point {σ : ProbabilityMeasure (Belief (Fin 2))} (hσ : exEnv.BayesPlausible σ)
    (hv : exEnv.expUBar σ = 5 / 2) :
    (σ : Measure (Belief (Fin 2))) {b1, b2}ᶜ = 0 := by
  set g : Belief (Fin 2) → ℝ := fun π => 1 + 3 * (π : Fin 2 → ℝ) 1 - exEnv.uBar (π : Fin 2 → ℝ)
  have hgi : Integrable g (σ : Measure (Belief (Fin 2))) :=
    (integrable_g_ex σ).sub (integrable_uBar_ex σ)
  have hg0 : 0 ≤ᵐ[(σ : Measure (Belief (Fin 2)))] g :=
    ae_of_all _ fun π => by simp only [g, Pi.zero_apply]; linarith [ex_uBar_le' π]
  have hint : ∫ π, g π ∂(σ : Measure (Belief (Fin 2))) = 0 := by
    simp only [g]
    rw [integral_sub (integrable_g_ex σ) (integrable_uBar_ex σ), integral_g_ex hσ]
    unfold Environment.expUBar at hv; rw [hv]; ring
  have hae := (integral_eq_zero_iff_of_nonneg_ae hg0 hgi).1 hint
  rw [Filter.EventuallyEq, ae_iff] at hae
  refine measure_mono_null (fun π hπ => ?_) hae
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hπ
  simp only [Set.mem_setOf_eq, Pi.zero_apply, g]
  have h1 : (π : Fin 2 → ℝ) 1 ≠ 1 / 3 := fun h => hπ.1 (eq_b1 h)
  have h2 : (π : Fin 2 → ℝ) 1 ≠ 2 / 3 := fun h => hπ.2 (eq_b2 h)
  linarith [ex_uBar_lt' π h1 h2]

theorem measure_two_point {σ : ProbabilityMeasure (Belief (Fin 2))}
    (h : (σ : Measure (Belief (Fin 2))) {b1, b2}ᶜ = 0) :
    (σ : Measure (Belief (Fin 2))) = (σ : Measure (Belief (Fin 2))) {b1} • Measure.dirac b1 +
      (σ : Measure (Belief (Fin 2))) {b2} • Measure.dirac b2 := by
  ext S hS
  set μ := (σ : Measure (Belief (Fin 2)))
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hS,
    Measure.dirac_apply' _ hS]
  have hT : MeasurableSet ({b1, b2} : Set (Belief (Fin 2))) :=
    (measurableSet_singleton b2).insert b1
  have e1 : μ (S \ {b1, b2}) = 0 := measure_mono_null (fun x hx => hx.2) h
  have hpt : ∀ b, μ (S ∩ {b}) = μ {b} * S.indicator 1 b := by
    intro b; by_cases hb : b ∈ S
    · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hb)]; simp [hb]
    · rw [Set.inter_singleton_eq_empty.2 hb]; simp [hb]
  have hdisj : Disjoint (S ∩ {b1}) (S ∩ {b2}) :=
    Set.disjoint_left.2 fun x hx1 hx2 => b1_ne_b2 ((Set.mem_singleton_iff.1 hx1.2).symm.trans
      (Set.mem_singleton_iff.1 hx2.2))
  rw [← measure_inter_add_diff S hT, e1, add_zero, Set.insert_eq, Set.inter_union_distrib_left,
    measure_union hdisj (hS.inter (measurableSet_singleton b2)), hpt, hpt]
  simp [smul_eq_mul]

/-- Assumption 2 for the example: `½ δ_{b₁} + ½ δ_{b₂}` is the unique optimal experiment. -/
theorem ex_A2 : exEnv.Assumption2 := by
  refine ⟨σstarEx, ⟨σstarEx_bp, σstarEx_val.trans ex_Vbar.symm⟩, ?_⟩
  rintro σ ⟨hσ, hv⟩
  rw [ex_Vbar] at hv
  have hm := measure_two_point (optimal_two_point hσ hv)
  set μ := (σ : Measure (Belief (Fin 2)))
  have htot : μ {b1} + μ {b2} = 1 := by
    have := congrArg (fun m : Measure (Belief (Fin 2)) => m Set.univ) hm
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at this
    exact this.symm
  have h1 : μ {b1} ≠ ⊤ := measure_ne_top _ _
  have h2 : μ {b2} ≠ ⊤ := measure_ne_top _ _
  have htotr : (μ {b1}).toReal + (μ {b2}).toReal = 1 := by
    rw [← ENNReal.toReal_add h1 h2, htot]; simp
  have hbp := hσ 1
  rw [integral_two_point hm (integrable_coord_ex σ 1), b1_one, b2_one, exEnv_π0] at hbp
  have e1 : (μ {b1}).toReal = 1 / 2 := by linarith
  have e2 : (μ {b2}).toReal = 1 / 2 := by linarith
  have f1 : μ {b1} = 2⁻¹ := by
    rw [← ENNReal.ofReal_toReal h1, e1, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have f2 : μ {b2} = 2⁻¹ := by
    rw [← ENNReal.ofReal_toReal h2, e2, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  apply Subtype.ext
  show μ = _
  rw [hm, f1, f2]; rfl

end Infra

end SelectiveDisclosure


namespace SelectiveDisclosure.Infra

open Play

/-- a type distribution with `p(0) = 2/3` and every type positive -/
noncomputable def pPg (t : ℕ) : ℝ := if t = 0 then 2 / 3 else 1 / 3 * (1 / 2) ^ t

theorem pPg_pos (t : ℕ) : 0 < pPg t := by unfold pPg; split_ifs <;> positivity

theorem pPg_succ (n : ℕ) : pPg (n + 1) = 1 / 6 * (1 / 2) ^ n := by
  simp [pPg, pow_succ]; ring

theorem pPg_summable : Summable pPg := by
  refine Summable.of_nonneg_of_le (fun t => (pPg_pos t).le) (fun t => ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (2 / 3))
  cases t with
  | zero => simp [pPg]
  | succ n => rw [pPg_succ, pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

theorem pPg_tsum : ∑' t, pPg t = 1 := by
  rw [pPg_summable.tsum_eq_zero_add]
  simp only [pPg_succ]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  simp [pPg]; norm_num

noncomputable def pP : PMF ℕ :=
  ⟨fun t => ENNReal.ofReal (pPg t), by
    rw [ENNReal.summable.hasSum_iff, ← ENNReal.ofReal_tsum_of_nonneg (fun t => (pPg_pos t).le)
      pPg_summable, pPg_tsum, ENNReal.ofReal_one]⟩

theorem pP_ne_zero (t : ℕ) : pP t ≠ 0 := by
  show ENNReal.ofReal (pPg t) ≠ 0
  exact (ENNReal.ofReal_pos.2 (pPg_pos t)).ne'

theorem pP_zero : (pP 0).toReal = 2 / 3 := by
  show (ENNReal.ofReal (pPg 0)).toReal = 2 / 3
  rw [ENNReal.toReal_ofReal (pPg_pos 0).le]; simp [pPg]

theorem pP_infinite : {t | pP t ≠ 0}.Infinite := by
  have : {t | pP t ≠ 0} = Set.univ := Set.eq_univ_of_forall fun t => pP_ne_zero t
  rw [this]; exact Set.infinite_univ

/-- the uninformative experiment -/
noncomputable def σu : Experiment (Fin 2) := fun _ => PMF.pure 0

/-- the deviation: uninformative initial experiment, no additional experiments, no disclosure -/
noncomputable def devU : SenderStrategy (Fin 2) where
  init := PMF.pure σu
  next := fun _ _ => PMF.pure none
  disclose := fun _ _ => PMF.pure ∅

theorem devU_recvLaw (θ : Fin 2) (t : ℕ) : devU.recvLaw θ t = PMF.pure [(σu, 0)] := by
  have hrun : ∀ m (h : Hist (Fin 2)), devU.addRun θ t m h = PMF.pure h := by
    intro m; induction m with
    | zero => intro h; rfl
    | succ m ih => intro h; simp [SenderStrategy.addRun, devU]
  unfold SenderStrategy.recvLaw
  rw [show devU.init = PMF.pure σu from rfl, PMF.pure_bind, show σu θ = PMF.pure 0 from rfl,
    PMF.pure_bind]
  unfold SenderStrategy.contExp
  rw [hrun, PMF.pure_bind]
  unfold SenderStrategy.contDisc
  rw [show devU.disclose t [(σu, 0)] = PMF.pure ∅ from rfl, PMF.pure_map]
  simp [disclosed]

theorem devU_payoff (α : ReceiverStrategy (Fin 2) (Fin 3)) :
    senderPayoff exEnv pP devU α = recvValue exEnv α [(σu, 0)] := by
  unfold senderPayoff
  simp only [devU_recvLaw, expect_pure]
  rw [show (fun t => (pP t).toReal * recvValue exEnv α [(σu, 0)]) =
      fun t => (pP t).toReal * recvValue exEnv α [(σu, 0)] from rfl, tsum_mul_right,
    pmf_tsum_toReal, one_mul, ← Finset.sum_mul, pi0_sum', one_mul]
where
  pi0_sum' : ∑ θ, exEnv.π0 θ = 1 := by rw [Fin.sum_univ_two, exEnv_π0, exEnv_π0]; norm_num

end SelectiveDisclosure.Infra

open SelectiveDisclosure SelectiveDisclosure.Infra Play MeasureTheory in
theorem solution : ¬ (∀ {Θ A : Type} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A), E.Assumption1 → E.Assumption2 → ∀ (p : PMF ℕ),
    {t | p t ≠ 0}.Infinite →
    ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (ν : ConditionalLaw (Play Θ)),
      IsPEBE E p σs α ν ∧
      (∀ σ₀, σs.init σ₀ ≠ 0 → FullyRevealing σ₀) ∧
      (∀ θ t, p t ≠ 0 → ∀ hs, σs.fullHistLaw θ t hs ≠ 0 → hs.length = 1)) := by
  intro H
  obtain ⟨σs, α, ν, hpebe, hFR, -⟩ := H exEnv ex_A1 ex_A2 pP pP_infinite
  -- on path: at most the full-disclosure payoff 3/2
  have hon : senderPayoff exEnv pP σs α ≤ 3 / 2 := ex_VLow ▸ payoff_le_VLow_of_FR hpebe hFR
  -- the receiver's belief after the uninformative deviation
  set h0 : Hist (Fin 2) := [(σu, 0)]
  have hq : ∀ θ, σu θ 0 = 1 := fun θ => by simp [σu]
  have hR : (recvInfo pP h0).Nonempty := by
    refine ⟨⟨0, 0, h0, ∅⟩, ⟨pP_ne_zero 0, by simp [h0], by simp [h0], ?_, by simp⟩,
      by simp [h0, disclosed]⟩
    intro y hy; simp [h0] at hy; subst hy; simp [hq]
  have hb01 := recvBelief_init_le hpebe.1 hpebe.2.1 σu 0 (pP_ne_zero 0) hR 0 1
  have hb10 := recvBelief_init_le hpebe.1 hpebe.2.1 σu 0 (pP_ne_zero 0) hR 1 0
  simp only [hq, ENNReal.toReal_one, mul_one, exEnv_π0, pP_zero] at hb01 hb10
  have hsimp := recvBelief_simplex hpebe.1 hR
  obtain ⟨hβ0, hβ0', hβ1'⟩ := simplex_two hsimp
  set β := recvBelief ν pP h0
  have hlo : 1 / 3 < β 1 := by nlinarith
  have hhi : β 1 < 2 / 3 := by nlinarith
  -- the receiver plays the middle action, worth 2
  have hα : ∀ a, α h0 a ≠ 0 → a = 1 := by
    intro a ha
    have := (exEnv_br β hsimp a).1 (hpebe.2.2.1 h0 hR a ha)
    fin_cases a
    · simp [region3] at this; linarith [this.2]
    · rfl
    · simp [region3] at this; linarith [this.1]
  have hval : recvValue exEnv α h0 = 2 := by
    unfold recvValue
    have : ∀ a, (α h0 a).toReal * exEnv.us a = (α h0 a).toReal * 2 := by
      intro a
      by_cases ha : α h0 a = 0
      · simp [ha]
      · rw [hα a ha]; rfl
    simp_rw [this]
    rw [← Finset.sum_mul, pmf_fintype_sum_toReal, one_mul]
  have hdev := hpebe.2.2.2.1 devU
  rw [devU_payoff, hval] at hdev
  linarith
