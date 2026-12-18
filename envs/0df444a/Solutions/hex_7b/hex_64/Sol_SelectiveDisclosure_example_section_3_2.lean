-- Prove2me | solution 1 for SelectiveDisclosure.example_section_3_2
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:05:45.111103+00:00
-- url     : https://prove2.me/submissions/bc795450-9fff-49f3-ab8e-c21134fe45aa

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


/-! The CPS conditioned on any sender node is the law of the strategy's continuation. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- the law of the play continuing from the node `(θ, t, h)` -/
noncomputable def nodeLaw (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) : PMF (Play Θ) :=
  (σs.addRun θ t (t + 1 - h.length) h).bind fun hs =>
    (σs.disclose t hs).map fun D => (⟨θ, t, hs, D⟩ : Play Θ)

theorem nodeLaw_apply (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (P : Play Θ)
    (hθ : P.θ = θ) (ht : P.t = t) :
    nodeLaw σs θ t h P = σs.addRun θ t (t + 1 - h.length) h P.hs * σs.disclose t P.hs P.D := by
  unfold nodeLaw
  rw [bind_apply_key _ _ (fun Q => Q.hs)]
  · rw [PMF.map_apply, tsum_eq_single P.D]
    · obtain ⟨θ', t', hs, D⟩ := P
      simp only at hθ ht ⊢
      subst hθ ht
      simp
    · intro D hD
      rw [if_neg]
      intro hP; apply hD; rw [hP]
  · intro hs Q hQ
    simp only [PMF.support_map, Set.mem_image] at hQ
    obtain ⟨D, _, rfl⟩ := hQ; rfl

theorem nodeLaw_support (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) {P : Play Θ}
    (hP : nodeLaw σs θ t h P ≠ 0) :
    P.θ = θ ∧ P.t = t ∧ σs.addRun θ t (t + 1 - h.length) h P.hs ≠ 0 ∧
      σs.disclose t P.hs P.D ≠ 0 := by
  unfold nodeLaw at hP
  rw [← PMF.mem_support_iff] at hP
  simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hP
  obtain ⟨hs, hhs, D, hD, rfl⟩ := hP
  exact ⟨rfl, rfl, (PMF.mem_support_iff _ _).1 hhs, (PMF.mem_support_iff _ _).1 hD⟩

variable {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ} {ν : ConditionalLaw (Play Θ)}

theorem nodeLaw_mem (hν : IsCPS p ν) (hind : IsInduced E p σs ν) {θ : Θ} {t : ℕ} {h : Hist Θ}
    (hne : h ≠ []) (hlen : h.length ≤ t + 1) (hN : (nodeSet p θ t h).Nonempty) {P : Play Θ}
    (hP : nodeLaw σs θ t h P ≠ 0) : P ∈ nodeSet p θ t h := by
  obtain ⟨hθ, ht, hadd, hdisc⟩ := nodeLaw_support σs θ t h hP
  obtain ⟨Q, hQF, hQθ, hQt, hQpre⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hhpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0 := fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQpre.subset hx)
  obtain ⟨hpre, hl, hpos⟩ := addRun_support σs θ t _ _ _ hadd
  have hpos' := hpos hhpos
  obtain ⟨θ', t', hs, D⟩ := P
  simp only at hθ ht hdisc hpre hl hpos'
  subst hθ ht
  have hsne : hs ≠ [] := fun h0 => hne (List.prefix_nil.1 (h0 ▸ hpre))
  have hlen' : hs.length ≤ t' + 1 := by omega
  have hfe : Feasible p (⟨θ', t', hs, ∅⟩ : Play Θ) := ⟨hpt, hsne, hlen', hpos', by simp⟩
  have hF : Feasible p (⟨θ', t', hs, D⟩ : Play Θ) := by
    refine ⟨hpt, hsne, hlen', hpos', ?_⟩
    by_contra hD
    have hdn : (discSet p θ' t' hs).Nonempty := ⟨_, hfe, rfl, rfl, rfl⟩
    have hle : leafSet p θ' t' hs D = ∅ := by
      ext Q; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hQ, -, -, h3, h4⟩
      exact hD (h3 ▸ h4 ▸ hQ.2.2.2.2)
    have := hind.disc θ' t' hs D hdn
    rw [hle, hν.empty _ (fun Q hQ => hQ.1) hdn] at this
    exact hdisc this.symm
  exact ⟨hF, rfl, rfl, hpre⟩

attribute [local instance] measPlay

/-- **The CPS at a node is the continuation law.** -/
theorem nu_node_apply (hν : IsCPS p ν) (hind : IsInduced E p σs ν) {θ : Θ} {t : ℕ}
    {h : Hist Θ} (hne : h ≠ []) (hlen : h.length ≤ t + 1) (hN : (nodeSet p θ t h).Nonempty)
    (S : Set (Play Θ)) :
    ν (nodeSet p θ t h) S = (nodeLaw σs θ t h).toOuterMeasure S := by
  have hsub : nodeSet p θ t h ⊆ feasibleSet p := fun Q hQ => hQ.1
  set μ := cpsM hν (nodeSet p θ t h) hsub hN with hμ
  set T := (nodeLaw σs θ t h).support with hT
  have hTc : T.Countable := PMF.support_countable _
  have hST : ∀ S : Set (Play Θ), μ (S ∩ T) = (nodeLaw σs θ t h).toOuterMeasure (S ∩ T) := by
    intro S
    conv_lhs => rw [← Set.biUnion_of_singleton (S ∩ T)]
    rw [measure_biUnion (hTc.mono Set.inter_subset_right)
      (fun x _ y _ hxy => Set.disjoint_singleton.2 hxy) (fun _ _ => mset _)]
    rw [PMF.toOuterMeasure_apply, ← tsum_subtype (S ∩ T) (nodeLaw σs θ t h)]
    congr 1; ext x
    rw [hμ, cpsM_apply]
    have hx := (PMF.mem_support_iff _ _).1 x.2.2
    have hmem := nodeLaw_mem hν hind hne hlen hN hx
    obtain ⟨hθ, ht, -, -⟩ := nodeLaw_support σs θ t h hx
    rw [node_singleton hν hind θ t (t + 1 - h.length) h hne (by omega) _ hmem,
      nodeLaw_apply σs θ t h _ hθ ht]
  have hT1 : μ T = 1 := by
    have := hST Set.univ
    rw [Set.univ_inter] at this
    rw [this, PMF.toOuterMeasure_apply_eq_one_iff]
  have huniv : μ Set.univ = 1 := by rw [hμ, cpsM_apply, hν.univ _ hsub hN]
  have hTc0 : μ Tᶜ = 0 := by
    rw [measure_compl (mset T) (by rw [hT1]; exact ENNReal.one_ne_top), huniv, hT1, tsub_self]
  rw [← cpsM_apply hν hsub hN S, ← hμ, ← measure_inter_add_diff S (mset T), hST,
    PMF.toOuterMeasure_apply_inter_support]
  have : μ (S \ T) = 0 := measure_mono_null (fun x hx => hx.2) hTc0
  rw [this, add_zero]

theorem contExp_eq_map (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    σs.contExp θ t h = (nodeLaw σs θ t h).map fun P => disclosed P.hs P.D := by
  unfold SenderStrategy.contExp SenderStrategy.contDisc nodeLaw
  rw [PMF.map_bind]
  congr 1; funext hs
  rw [PMF.map_comp]
  rfl

/-- **Receiver information sets seen from a node**: `ν(R(h') | (θ, t, h))` is the probability that
the continuation from `(θ, t, h)` discloses `h'`. -/
theorem nu_node_recv (hν : IsCPS p ν) (hind : IsInduced E p σs ν) {θ : Θ} {t : ℕ}
    {h : Hist Θ} (hne : h ≠ []) (hlen : h.length ≤ t + 1) (hN : (nodeSet p θ t h).Nonempty)
    (h' : Hist Θ) :
    ν (nodeSet p θ t h) (recvInfo p h') = σs.contExp θ t h h' := by
  rw [nu_node_apply hν hind hne hlen hN, contExp_eq_map, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_apply_inter_support,
    ← PMF.toOuterMeasure_apply_inter_support (s := (fun P : Play Θ => disclosed P.hs P.D) ⁻¹' {h'})]
  congr 1
  ext P
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, recvInfo,
    Set.mem_setOf_eq, PMF.mem_support_iff]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨(nodeLaw_mem hν hind hne hlen hN h2).1, h1⟩, h2⟩

end Infra

end SelectiveDisclosure


/-! The four-action example environment of Section 3.2 (prior `3/8`, `p = (1/3, 2/3)`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

/-- receiver payoffs: at belief `x = π(θ₁)` the actions are worth `0`, `x - 1/4`, `2x - 3/4`,
`3x - 3/2` -/
noncomputable def ur32 : Fin 2 → Fin 4 → ℝ := ![![0, -1/4, -3/4, -3/2], ![0, 3/4, 5/4, 3/2]]

theorem sum_prior32 : ∑ i, (![ENNReal.ofReal (5/8), ENNReal.ofReal (3/8)] : Fin 2 → ENNReal) i = 1 := by
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

noncomputable def prior32 : PMF (Fin 2) := PMF.ofFintype _ sum_prior32

noncomputable def env32 : Environment (Fin 2) (Fin 4) where
  prior := prior32
  prior_pos := fun θ => by
    fin_cases θ <;> simp [prior32, PMF.ofFintype_apply]
  us := ![0, 2, 3, 7/2]
  ur := ur32

theorem env32_us : env32.us = ![0, 2, 3, 7/2] := rfl

theorem env32_π0_one : env32.π0 1 = 3 / 8 := by
  simp only [Environment.π0, env32, prior32, PMF.ofFintype_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  rw [ENNReal.toReal_ofReal (by norm_num)]

theorem env32_π0_zero : env32.π0 0 = 5 / 8 := by
  simp only [Environment.π0, env32, prior32, PMF.ofFintype_apply, Matrix.cons_val_zero]
  rw [ENNReal.toReal_ofReal (by norm_num)]

theorem env32_recvPayoff (π : Fin 2 → ℝ) (a : Fin 4) :
    env32.recvPayoff π a = π 0 * ur32 0 a + π 1 * ur32 1 a := by
  simp [Environment.recvPayoff, env32, Fin.sum_univ_two]

theorem env32_br : ∀ π ∈ stdSimplex ℝ (Fin 2), ∀ a, a ∈ env32.Astar π ↔ π 1 ∈ region32 a := by
  intro π hπ a
  have hsum : π 0 + π 1 = 1 := by have := hπ.2; simpa [Fin.sum_univ_two] using this
  have h0 : 0 ≤ π 0 := hπ.1 0
  have h1 : 0 ≤ π 1 := hπ.1 1
  simp only [Environment.Astar, Set.mem_setOf_eq, env32_recvPayoff]
  constructor
  · intro h
    have e0 := h 0
    have e1 := h 1
    have e2 := h 2
    have e3 := h 3
    fin_cases a <;> simp [ur32, region32] at e0 e1 e2 e3 ⊢ <;>
      constructor <;> linarith
  · intro hx a'
    fin_cases a <;> fin_cases a' <;> simp [ur32, region32] at hx ⊢ <;> linarith [hx.1, hx.2]

/-- `p(0) = 1/3`, `p(1) = 2/3` -/
theorem sum_p32 : ∑ i, (![ENNReal.ofReal (1/3), ENNReal.ofReal (2/3)] : Fin 2 → ENNReal) i = 1 := by
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

noncomputable def p32 : PMF ℕ := (PMF.ofFintype _ sum_p32).map Fin.val

theorem map_apply_inj' {X Y : Type*} {f : X → Y} (hf : Function.Injective f) (q : PMF X) (x : X) :
    (q.map f) (f x) = q x := by
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro y hy
    rw [if_neg (hf.ne hy).symm]

theorem p32_zero : (p32 0).toReal = 1 / 3 := by
  have := map_apply_inj' Fin.val_injective (PMF.ofFintype _ sum_p32) (0 : Fin 2)
  simp only [Fin.val_zero] at this
  unfold p32; rw [this, PMF.ofFintype_apply]
  simp only [Matrix.cons_val_zero]
  rw [ENNReal.toReal_ofReal (by norm_num)]

theorem p32_one : (p32 1).toReal = 2 / 3 := by
  have := map_apply_inj' Fin.val_injective (PMF.ofFintype _ sum_p32) (1 : Fin 2)
  simp only [Fin.val_one] at this
  unfold p32; rw [this, PMF.ofFintype_apply]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [ENNReal.toReal_ofReal (by norm_num)]

theorem p32_ge_two {t : ℕ} (ht : 2 ≤ t) : p32 t = 0 := by
  unfold p32
  rw [PMF.map_apply]
  refine ENNReal.tsum_eq_zero.2 fun i => ?_
  rw [if_neg]
  intro h; have := i.2; omega

/-- the off-path initial experiment: outcome `0` has probability `7/10` in `θ₀` and `1/2` in `θ₁` -/
theorem sum_wA (θ : Fin 2) : ∑ i, (![![ENNReal.ofReal (7/10), ENNReal.ofReal (3/10)],
    ![ENNReal.ofReal (1/2), ENNReal.ofReal (1/2)]] : Fin 2 → Fin 2 → ENNReal) θ i = 1 := by
  rw [Fin.sum_univ_two]
  fin_cases θ <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num

noncomputable def σA : Experiment (Fin 2) := fun θ => (PMF.ofFintype _ (sum_wA θ)).map Fin.val

theorem σA_zero_zero : (σA 0 0).toReal = 7 / 10 := by
  have := map_apply_inj' Fin.val_injective (PMF.ofFintype _ (sum_wA 0)) (0 : Fin 2)
  simp only [Fin.val_zero] at this
  unfold σA; rw [this, PMF.ofFintype_apply]
  simp only [Matrix.cons_val_zero]
  rw [ENNReal.toReal_ofReal (by norm_num)]

theorem σA_one_zero : (σA 1 0).toReal = 1 / 2 := by
  have := map_apply_inj' Fin.val_injective (PMF.ofFintype _ (sum_wA 1)) (0 : Fin 2)
  simp only [Fin.val_zero] at this
  unfold σA; rw [this, PMF.ofFintype_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ENNReal.toReal_ofReal (by norm_num)]

theorem σA_ne_zero (θ : Fin 2) : σA θ 0 ≠ 0 := by
  intro h
  fin_cases θ
  · have := σA_zero_zero; simp only [Fin.zero_eta] at h; rw [h] at this; norm_num at this
  · have := σA_one_zero; simp only [Fin.mk_one] at h; rw [h] at this; norm_num at this

theorem σA_informative : σA 0 ≠ σA 1 := by
  intro h
  have h1 := σA_zero_zero
  rw [h, σA_one_zero] at h1
  norm_num at h1

end Infra

end SelectiveDisclosure


/-! Example of Section 3.2: beliefs after the off-path initial pair `(σA, 0)`. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

/-- the off-path initial pair -/
noncomputable def xA : Experiment (Fin 2) × ℕ := (σA, 0)

theorem naive_xA_zero : naiveBelief env32 [xA] 0 = 7 / 10 := by
  unfold naiveBelief naiveLik
  simp only [xA, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Fin.sum_univ_two, σA_zero_zero, σA_one_zero, env32_π0_zero, env32_π0_one]
  norm_num

theorem naive_xA_one : naiveBelief env32 [xA] 1 = 3 / 10 := by
  unfold naiveBelief naiveLik
  simp only [xA, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Fin.sum_univ_two, σA_zero_zero, σA_one_zero, env32_π0_zero, env32_π0_one]
  norm_num

theorem p32_zero_ne : p32 0 ≠ 0 := fun h => by have := p32_zero; rw [h] at this; norm_num at this
theorem p32_one_ne : p32 1 ≠ 0 := fun h => by have := p32_one; rw [h] at this; norm_num at this

variable {σs : SenderStrategy (Fin 2)} {α : ReceiverStrategy (Fin 2) (Fin 4)}
  {ν : ConditionalLaw (Play (Fin 2))}

theorem offpath_xA (hinit : ∀ σ₀, σs.init σ₀ ≠ 0 → σ₀ 0 = σ₀ 1) (rest : Hist (Fin 2)) :
    ¬ OnPath p32 σs (xA :: rest) := by
  rintro ⟨θ, t, -, hl⟩
  obtain ⟨σ0, s0, rest', hσ0, heq⟩ := recvLaw_head σs θ t hl
  simp only [xA, List.cons.injEq, Prod.mk.injEq] at heq
  rw [← heq.1.1] at hσ0
  exact σA_informative (hinit σA hσ0)

theorem nodeA_nonempty (θ : Fin 2) {t : ℕ} (ht : p32 t ≠ 0) (htl : 1 ≤ t + 1) :
    (nodeSet p32 θ t [xA]).Nonempty :=
  ⟨⟨θ, t, [xA], ∅⟩, ⟨ht, by simp, by simp, by
    intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact σA_ne_zero θ, by simp⟩,
    rfl, rfl, List.prefix_refl _⟩

/-- the real masses of the nodes after `xA`, relative to the class of plays starting with `xA` -/
theorem cross_real (hν : IsCPS p32 ν) (hind : IsInduced env32 p32 σs ν)
    (θ θ' : Fin 2) (t t' : ℕ) :
    (ν (initClass p32 xA) (nodeSet p32 θ t [xA])).toReal *
        ((σA θ' 0).toReal * (env32.π0 θ' * (p32 t').toReal)) =
      (ν (initClass p32 xA) (nodeSet p32 θ' t' [xA])).toReal *
        ((σA θ 0).toReal * (env32.π0 θ * (p32 t).toReal)) := by
  have hΨne : (initClass p32 xA).Nonempty :=
    (nodeA_nonempty 0 p32_zero_ne (by omega)).mono (node_sub_initClass p32 xA 0 0)
  have h := init_cross hν hind σA 0 hΨne θ θ' t t'
  rw [hind.root, hind.root] at h
  have := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_mul] at this
  unfold Environment.π0
  exact this

/-- **Beliefs after `xA`**: the "naive off-path belief" requirement at `[xA]` forces type 1's
probability of ending at `[xA]` to be the same in both states; the sender's belief at `(1, [xA])` is
`(7/10, 3/10)`. -/
theorem beliefs_xA (hν : IsCPS p32 ν) (hind : IsInduced env32 p32 σs ν)
    (hnaive : ∀ θ, recvBelief ν p32 [xA] θ = naiveBelief env32 [xA] θ) :
    (σs.contExp 0 1 [xA] [xA]).toReal = (σs.contExp 1 1 [xA] [xA]).toReal ∧
      senderBelief ν p32 1 [xA] 0 = 7 / 10 ∧ senderBelief ν p32 1 [xA] 1 = 3 / 10 := by
  set Ψ := initClass p32 xA
  set R := recvInfo p32 [xA]
  have hΨF : Ψ ⊆ feasibleSet p32 := initClass_sub p32 xA
  have hRΨ : R ⊆ Ψ := recvInfo_sub_initClass p32 xA
  have hRF : R ⊆ feasibleSet p32 := hRΨ.trans hΨF
  have hN0 : ∀ θ, (nodeSet p32 θ 0 [xA]).Nonempty := fun θ => nodeA_nonempty θ p32_zero_ne (by omega)
  have hN1 : ∀ θ, (nodeSet p32 θ 1 [xA]).Nonempty := fun θ => nodeA_nonempty θ p32_one_ne (by omega)
  have hΨne : Ψ.Nonempty := (hN0 0).mono (node_sub_initClass p32 xA 0 0)
  have hR : R.Nonempty := (hN0 0).mono ((node0_sub_recvInfo p32 xA 0).trans Set.inter_subset_left)
  have hfin : ∀ B C, B ⊆ feasibleSet p32 → B.Nonempty → ν B C ≠ ⊤ := fun B C hB hBn =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (cps_le_one hν hB hBn C)
  set n : Fin 2 → ℕ → ℝ := fun θ t => (ν Ψ (nodeSet p32 θ t [xA])).toReal
  have hn0pos : ∀ θ, 0 < n θ 0 := fun θ =>
    ENNReal.toReal_pos (node0_pos hν hind σA 0 θ p32_zero_ne (σA_ne_zero θ))
      (hfin _ _ hΨF hΨne)
  have ha : ∀ θ, 0 < (σA θ 0).toReal := fun θ => ENNReal.toReal_pos (σA_ne_zero θ) (PMF.apply_ne_top _ _)
  have hπ : ∀ θ, 0 < env32.π0 θ := fun θ =>
    ENNReal.toReal_pos (env32.prior_pos θ) (PMF.apply_ne_top _ _)
  -- (r1) n θ 1 = 2 n θ 0
  have hr1 : ∀ θ, n θ 1 = 2 * n θ 0 := by
    intro θ
    have h := cross_real hν hind θ θ 1 0
    rw [p32_zero, p32_one] at h
    have hk : 0 < (σA θ 0).toReal * env32.π0 θ := mul_pos (ha θ) (hπ θ)
    simp only [n]
    nlinarith
  -- (r2) 3 n 0 0 = 7 n 1 0
  have hr2 : 3 * n 0 0 = 7 * n 1 0 := by
    have h := cross_real hν hind 0 1 0 0
    rw [σA_zero_zero, σA_one_zero, env32_π0_zero, env32_π0_one, p32_zero] at h
    simp only [n]
    linarith
  -- receiver belief at [xA]
  have hch : ∀ θ : Fin 2, ν R {P | P.θ = θ} * ν Ψ R = ν Ψ (R ∩ {P | P.θ = θ}) := by
    intro θ
    rw [cps_inter hν hRF hR, Set.inter_comm]
    exact hν.chain _ R Ψ Set.inter_subset_left hRΨ hΨF hR
  have hsplit : ∀ θ : Fin 2, ν Ψ (R ∩ {P | P.θ = θ}) =
      ν Ψ (nodeSet p32 θ 0 [xA]) + σs.contExp θ 1 [xA] [xA] * ν Ψ (nodeSet p32 θ 1 [xA]) := by
    intro θ
    have hset : R ∩ {P | P.θ = θ} =
        nodeSet p32 θ 0 [xA] ∪ (nodeSet p32 θ 1 [xA] ∩ R) := by
      ext P
      constructor
      · rintro ⟨hPR, hPθ⟩
        have hPΨ := hRΨ hPR
        have ht : P.t ≤ 1 := by
          by_contra hc
          exact hPR.1.1 (p32_ge_two (by omega))
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ht with h0 | h1
        · exact Or.inl ⟨hPR.1, hPθ, h0, hPΨ.2⟩
        · exact Or.inr ⟨⟨hPR.1, hPθ, h1, hPΨ.2⟩, hPR⟩
      · rintro (hP | ⟨hP, hPR⟩)
        · exact node0_sub_recvInfo p32 xA θ hP
        · exact ⟨hPR, hP.2.1⟩
    rw [hset, cps_union hν hΨF hΨne]
    · congr 1
      have hsub1 : nodeSet p32 θ 1 [xA] ⊆ Ψ := node_sub_initClass p32 xA θ 1
      have c := hν.chain (nodeSet p32 θ 1 [xA] ∩ R) (nodeSet p32 θ 1 [xA]) Ψ
        Set.inter_subset_left hsub1 hΨF (hN1 θ)
      have hint : ν (nodeSet p32 θ 1 [xA]) (nodeSet p32 θ 1 [xA] ∩ R) =
          ν (nodeSet p32 θ 1 [xA]) R := by
        rw [cps_inter hν (fun P hP => hP.1) (hN1 θ) R, Set.inter_comm]
      rw [← c, hint, nu_node_recv hν hind (by simp) (by simp) (hN1 θ)]
    · refine Set.disjoint_left.2 fun P h0 h1 => ?_
      have := h0.2.2.1.symm.trans h1.1.2.2.1
      omega
  set Z := (ν Ψ R).toReal
  set c : Fin 2 → ℝ := fun θ => (σs.contExp θ 1 [xA] [xA]).toReal
  have hbel : ∀ θ, naiveBelief env32 [xA] θ * Z = n θ 0 + c θ * n θ 1 := by
    intro θ
    rw [← hnaive θ]
    unfold recvBelief
    rw [← ENNReal.toReal_mul, hch θ, hsplit θ, ENNReal.toReal_add (hfin _ _ hΨF hΨne)
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hfin _ _ hΨF hΨne)), ENNReal.toReal_mul]
  have hb0 := hbel 0
  have hb1 := hbel 1
  rw [naive_xA_zero, hr1] at hb0
  rw [naive_xA_one, hr1] at hb1
  have hn10 := hn0pos 1
  have hceq : c 0 = c 1 := by
    have e1 : 7 / 10 * Z = n 0 0 * (1 + 2 * c 0) := by linear_combination hb0
    have e2 : 3 / 10 * Z = n 1 0 * (1 + 2 * c 1) := by linear_combination hb1
    have e3 : n 1 0 * (1 + 2 * c 0) = n 1 0 * (1 + 2 * c 1) := by
      linear_combination (-(1 + 2 * c 0) / 7) * hr2 - (3 / 7) * e1 + e2
    have := mul_left_cancel₀ hn10.ne' e3
    linarith
  refine ⟨hceq, ?_⟩
  -- the sender's belief at (1, [xA])
  set SI := senderInfo p32 1 [xA]
  have hSIΨ : SI ⊆ Ψ := fun P hP => ⟨hP.1, hP.2.2⟩
  have hSIF : SI ⊆ feasibleSet p32 := hSIΨ.trans hΨF
  have hNSI : ∀ θ, nodeSet p32 θ 1 [xA] ⊆ SI := fun θ P hP => ⟨hP.1, hP.2.2.1, hP.2.2.2⟩
  have hSIne : SI.Nonempty := (hN1 0).mono (hNSI 0)
  have hsch : ∀ θ, ν SI (nodeSet p32 θ 1 [xA]) * ν Ψ SI = ν Ψ (nodeSet p32 θ 1 [xA]) :=
    fun θ => hν.chain _ SI Ψ (hNSI θ) hSIΨ hΨF hSIne
  have hSIu : SI = nodeSet p32 0 1 [xA] ∪ nodeSet p32 1 1 [xA] := by
    ext P
    constructor
    · intro hP
      have hθ : P.θ = 0 ∨ P.θ = 1 := by
        generalize P.θ = q; fin_cases q <;> simp
      rcases hθ with hθ | hθ
      · exact Or.inl ⟨hP.1, hθ, hP.2.1, hP.2.2⟩
      · exact Or.inr ⟨hP.1, hθ, hP.2.1, hP.2.2⟩
    · rintro (hP | hP) <;> exact hNSI _ hP
  have hsum1 : ν SI (nodeSet p32 0 1 [xA]) + ν SI (nodeSet p32 1 1 [xA]) = 1 := by
    rw [← cps_union hν hSIF hSIne, ← hSIu, hν.supported _ hSIF hSIne]
    refine Set.disjoint_left.2 fun P h0 h1 => ?_
    have := h0.2.1.symm.trans h1.2.1
    exact absurd this (by decide)
  set s : Fin 2 → ℝ := fun θ => (ν SI (nodeSet p32 θ 1 [xA])).toReal
  set W := (ν Ψ SI).toReal
  have hsW : ∀ θ, s θ * W = n θ 1 := by
    intro θ
    rw [← ENNReal.toReal_mul, hsch θ]
  have hs1 : s 0 + s 1 = 1 := by
    rw [← ENNReal.toReal_add (hfin _ _ hSIF hSIne) (hfin _ _ hSIF hSIne), hsum1, ENNReal.toReal_one]
  have e0 := hsW 0
  have e1 := hsW 1
  rw [hr1] at e0 e1
  have hn00 := hn0pos 0
  have hW : W = 2 * n 0 0 + 2 * n 1 0 := by nlinarith
  have hWpos : 0 < W := by rw [hW]; linarith
  have hs1v : s 1 = 3 / 10 := by
    have : s 1 * W = 2 * n 1 0 := e1
    field_simp at this ⊢
    nlinarith
  refine ⟨?_, hs1v⟩
  · show s 0 = 7 / 10
    linarith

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


/-! Proposition 1, part 1: every PEBE payoff lies in `[V̲(π₀), V̄(π₀)]`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false

open MeasureTheory

namespace SelectiveDisclosure

namespace Infra

open Play

attribute [local instance] measPlay

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem expUBar_le_bound [Nonempty A] (E : Environment Θ A)
    (σ : ProbabilityMeasure (Belief Θ)) : E.expUBar σ ≤ usBound E := by
  unfold Environment.expUBar
  have := norm_integral_le_of_norm_le_const (μ := (σ : Measure (Belief Θ)))
    (f := fun π : Belief Θ => E.uBar (π : Θ → ℝ)) (C := usBound E)
    (Filter.Eventually.of_forall fun π => by rw [Real.norm_eq_abs]; exact abs_uBar_le E _)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

theorem le_Vbar [Nonempty A] (E : Environment Θ A) (σ : ProbabilityMeasure (Belief Θ))
    (hσ : E.BayesPlausible σ) : E.expUBar σ ≤ E.Vbar :=
  le_csSup ⟨usBound E, by rintro v ⟨σ', -, rfl⟩; exact expUBar_le_bound E σ'⟩ ⟨σ, hσ, rfl⟩

theorem belief_coord_le (π : Belief Θ) (θ : Θ) : |(π : Θ → ℝ) θ| ≤ 1 := by
  have h0 : 0 ≤ (π : Θ → ℝ) θ := π.2.1 θ
  have h1 : (π : Θ → ℝ) θ ≤ 1 :=
    (Finset.single_le_sum (fun θ' _ => π.2.1 θ') (Finset.mem_univ θ)).trans_eq π.2.2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- the probability measure of a law of beliefs -/
noncomputable def ofPMF (q : PMF (Belief Θ)) : ProbabilityMeasure (Belief Θ) :=
  ⟨q.toMeasure, inferInstance⟩

theorem expUBar_ofPMF [Nonempty A] (E : Environment Θ A) (q : PMF (Belief Θ)) :
    E.expUBar (ofPMF q) = expect q (fun π => E.uBar (π : Θ → ℝ)) :=
  integral_pmf q ⟨_, fun π => abs_uBar_le E _⟩

theorem bayesPlausible_ofPMF (E : Environment Θ A) (q : PMF (Belief Θ))
    (hq : ∀ θ, expect q (fun π => (π : Θ → ℝ) θ) = E.π0 θ) : E.BayesPlausible (ofPMF q) := by
  intro θ
  have hb : Bdd fun π : Belief Θ => (π : Θ → ℝ) θ := ⟨1, fun π => belief_coord_le π θ⟩
  have := integral_pmf q hb
  unfold ofPMF
  simp only [ProbabilityMeasure.coe_mk]
  rw [this, hq]

theorem payoff_le_Vbar [Nonempty A] {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ}
    {α : ReceiverStrategy Θ A} {ν : ConditionalLaw (Play Θ)} (hpebe : IsPEBE E p σs α ν) :
    senderPayoff E p σs α ≤ E.Vbar := by
  have hν := hpebe.1
  have hind := hpebe.2.1
  have hrecv := hpebe.2.2.1
  set M := recvMarg E p σs
  set q : PMF (Belief Θ) := M.map (post E hν)
  have hbu : Bdd fun π : Belief Θ => E.uBar (π : Θ → ℝ) := ⟨_, fun π => abs_uBar_le E _⟩
  calc senderPayoff E p σs α = expect M (recvValue E α) := senderPayoff_eq E p σs α
    _ ≤ expect M (fun h => E.uBar (post E hν h : Θ → ℝ)) := by
        refine expect_mono M (bdd_recvValue E α) ⟨_, fun h => abs_uBar_le E _⟩ fun h hh => ?_
        have hR := recvInfo_nonempty_of_marg hν hind hh
        rw [post_eq hν hR]
        exact recvValue_le_uBar E α h _ (hrecv h hR)
    _ = expect q (fun π => E.uBar (π : Θ → ℝ)) := (expect_map M _ hbu).symm
    _ = E.expUBar (ofPMF q) := (expUBar_ofPMF E q).symm
    _ ≤ E.Vbar := by
        refine le_Vbar E _ (bayesPlausible_ofPMF E q fun θ => ?_)
        rw [expect_map M _ ⟨1, fun π => belief_coord_le π θ⟩]
        exact bayesPlausible_post hν hind θ

/-! ### The full-revelation deviation -/

/-- index of a state -/
noncomputable def idx (θ : Θ) : ℕ := (Fintype.equivFin Θ θ : ℕ)

theorem idx_inj {θ θ' : Θ} (h : idx θ = idx θ') : θ = θ' :=
  (Fintype.equivFin Θ).injective (Fin.ext h)

/-- A fully revealing experiment. -/
noncomputable def expFR (Θ : Type*) [Fintype Θ] [DecidableEq Θ] : Experiment Θ :=
  fun θ => PMF.pure (idx θ)

/-- Reveal the state initially, then do nothing and disclose nothing. -/
noncomputable def stratFR (Θ : Type*) [Fintype Θ] [DecidableEq Θ] : SenderStrategy Θ where
  init := PMF.pure (expFR Θ)
  next := fun _ _ => PMF.pure none
  disclose := fun _ _ => PMF.pure ∅

theorem addRun_stop (σs : SenderStrategy Θ) (hσ : ∀ t h, σs.next t h = PMF.pure none)
    (θ : Θ) (t : ℕ) : ∀ m h, σs.addRun θ t m h = PMF.pure h := by
  intro m
  induction m with
  | zero => intro h; rfl
  | succ m ih => intro h; simp [SenderStrategy.addRun, hσ]

theorem recvLaw_stratFR (θ : Θ) (t : ℕ) :
    (stratFR Θ).recvLaw θ t = PMF.pure [(expFR Θ, idx θ)] := by
  unfold SenderStrategy.recvLaw SenderStrategy.contExp SenderStrategy.contDisc
  simp only [addRun_stop (stratFR Θ) (fun _ _ => rfl)]
  simp [stratFR, expFR, disclosed, PMF.pure_map]

/-- Astar at a degenerate belief is a singleton under Assumption 1. -/
theorem astar_single [Nonempty A] (E : Environment Θ A) (hA1 : E.Assumption1) (θ : Θ) :
    ∃ a, E.Astar (Pi.single θ 1) = {a} := by
  obtain ⟨a, ha⟩ := astar_nonempty E (Pi.single θ 1)
  have hδ : (Pi.single θ 1 : Θ → ℝ) ∈ stdSimplex ℝ Θ := by
    refine ⟨fun θ' => ?_, ?_⟩
    · by_cases h : θ' = θ
      · subst h; simp
      · simp [Pi.single_apply, h]
    · simp
  obtain ⟨π', hπ', hsupp, hA⟩ := hA1 a _ hδ ha
  have : π' = Pi.single θ 1 := by
    have h0 : ∀ θ', θ' ≠ θ → π' θ' = 0 := by
      intro θ' hθ'
      by_contra hc
      have := hsupp θ' hc
      simp [Pi.single_apply, hθ'] at this
    have hs := hπ'.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ θ)] at hs
    rw [Finset.sum_eq_zero (fun θ' h' => h0 θ' (Finset.ne_of_mem_erase h'))] at hs
    ext θ'
    by_cases h : θ' = θ
    · subst h; simp; linarith
    · simp [Pi.single_apply, h, h0 θ' h]
  exact ⟨a, this ▸ hA⟩

theorem uLow_eq_uBar_of_single [Nonempty A] (E : Environment Θ A) {π : Θ → ℝ} {a : A}
    (h : E.Astar π = {a}) : E.uLow π = E.us a ∧ E.uBar π = E.us a := by
  unfold Environment.uLow Environment.uBar
  rw [h, Set.image_singleton, csInf_singleton, csSup_singleton]
  exact ⟨rfl, rfl⟩

theorem payoff_ge_VLow [Nonempty A] {E : Environment Θ A} (hA1 : E.Assumption1) {p : PMF ℕ}
    {σs : SenderStrategy Θ} {α : ReceiverStrategy Θ A} {ν : ConditionalLaw (Play Θ)}
    (hpebe : IsPEBE E p σs α ν) : E.VLow ≤ senderPayoff E p σs α := by
  have hν := hpebe.1
  have hrecv := hpebe.2.2.1
  refine le_trans (le_of_eq ?_) (hpebe.2.2.2.1 (stratFR Θ))
  obtain ⟨t0, ht0⟩ : ∃ t, p t ≠ 0 := by
    obtain ⟨t, ht⟩ := p.support_nonempty; exact ⟨t, (PMF.mem_support_iff _ _).1 ht⟩
  -- the receiver's value at a revealing history
  have hval : ∀ θ, recvValue E α [(expFR Θ, idx θ)] = E.uState θ := by
    intro θ
    set h : Hist Θ := [(expFR Θ, idx θ)]
    have hR : (recvInfo p h).Nonempty :=
      ⟨⟨θ, t0, h, ∅⟩, ⟨ht0, by simp [h], by simp [h], by simp [h, expFR], by simp⟩,
        by simp [h, disclosed]⟩
    have hRs : recvInfo p h ⊆ feasibleSet p := fun P hP => hP.1
    have hsub : recvInfo p h ⊆ {P : Play Θ | P.θ = θ} := by
      rintro P ⟨hF, hd⟩
      have hx : (expFR Θ, idx θ) ∈ P.hs := mem_of_mem_disclosed (by rw [hd]; exact List.mem_singleton_self _)
      have := hF.2.2.2.1 _ hx
      simp only [expFR, PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        not_not] at this
      exact idx_inj this.symm
    have hbel : recvBelief ν p h = Pi.single θ 1 := by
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
    obtain ⟨a, ha⟩ := astar_single E hA1 θ
    obtain ⟨h1, h2⟩ := uLow_eq_uBar_of_single E ha
    have hα := hrecv h hR
    rw [hbel] at hα
    have le1 := recvValue_le_uBar E α h _ hα
    have le2 := uLow_le_recvValue E α h _ hα
    unfold Environment.uState
    rw [h2] at le1 ⊢; rw [h1] at le2
    linarith
  unfold senderPayoff Environment.VLow
  refine Finset.sum_congr rfl fun θ _ => ?_
  congr 1
  simp only [recvLaw_stratFR, expect_pure, hval]
  rw [tsum_mul_right, pmf_tsum_toReal, one_mul]

end Infra

end SelectiveDisclosure


set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem isClosed_bayesPlausible (E : Environment Θ A) :
    IsClosed {σ : ProbabilityMeasure (Belief Θ) | E.BayesPlausible σ} := by
  have : {σ : ProbabilityMeasure (Belief Θ) | E.BayesPlausible σ} =
      ⋂ θ, (fun σ : ProbabilityMeasure (Belief Θ) =>
        ∫ π, coordBCF θ π ∂(σ : Measure (Belief Θ))) ⁻¹' {E.π0 θ} := by
    ext σ; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, Environment.BayesPlausible]
    rfl
  rw [this]
  exact isClosed_iInter fun θ =>
    (isClosed_singleton.preimage (ProbabilityMeasure.continuous_integral_boundedContinuousFunction _))

theorem isClosed_measure_le {G : Set (Belief Θ)} (hG : IsOpen G) (c : ENNReal) :
    IsClosed {σ : ProbabilityMeasure (Belief Θ) | (σ : Measure (Belief Θ)) G ≤ c} :=
  (lsc_measure_open hG).isClosed_preimage c

/-- Lemma 4, abstract form. -/
theorem lemma4_core [Nonempty A] (E : Environment Θ A) (σstar : ProbabilityMeasure (Belief Θ))
    (hA2 : E.IsUniqueOptimal σstar) (πl : Belief Θ) (hπl : Induces σstar πl) (θ : Θ) (r : ℝ)
    (hr : 0 < r) (hball : ∀ π : Belief Θ, dist π πl < r → (πl : Θ → ℝ) θ / 2 < (π : Θ → ℝ) θ) :
    ∃ η > 0, ∃ ε > 0, ∀ σ : ProbabilityMeasure (Belief Θ), E.BayesPlausible σ →
      E.Vbar - η < E.expUBar σ → ε ≤ E.condOnState σ θ (Metric.ball πl r) := by
  set B := Metric.ball πl r with hB
  set m := ((σstar : Measure (Belief Θ)) B).toReal with hm
  have hm0 : 0 < m := by
    have h1 : (σstar : Measure (Belief Θ)) {πl} ≤ (σstar : Measure (Belief Θ)) B :=
      measure_mono (Set.singleton_subset_iff.2 (Metric.mem_ball_self hr))
    have h2 : (σstar : Measure (Belief Θ)) B ≠ 0 := fun h => hπl (le_antisymm (h ▸ h1) bot_le)
    exact ENNReal.toReal_pos h2 (measure_ne_top _ _)
  set C := {σ : ProbabilityMeasure (Belief Θ) | E.BayesPlausible σ ∧
    (σ : Measure (Belief Θ)) B ≤ ENNReal.ofReal (m / 2)} with hC
  have hCc : IsCompact C :=
    ((isClosed_bayesPlausible E).inter (isClosed_measure_le Metric.isOpen_ball _)).isCompact
  -- the key gap: some η > 0 with η ≤ m/2 such that BP σ with large value lies outside C
  obtain ⟨η, hη0, hηm, hηC⟩ : ∃ η > 0, η ≤ m / 2 ∧ ∀ σ ∈ C, E.expUBar σ ≤ E.Vbar - η := by
    by_cases hne : C.Nonempty
    · obtain ⟨σc, hσc, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn hne hCc ((usc_expUBar E).upperSemicontinuousOn C)
      have hle : E.expUBar σc ≤ E.Vbar := le_Vbar E σc hσc.1
      have hlt : E.expUBar σc < E.Vbar := by
        refine lt_of_le_of_ne hle fun heq => ?_
        have hopt : E.IsOptimal σc := ⟨hσc.1, heq⟩
        have := hA2.2 σc hopt
        subst this
        have h2 := hσc.2
        have : m ≤ m / 2 := by
          rw [hm]
          exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 h2
            |>.trans (ENNReal.toReal_ofReal (by linarith)).le
        linarith
      refine ⟨min (E.Vbar - E.expUBar σc) (m / 2), lt_min (by linarith) (by linarith),
        min_le_right _ _, fun σ hσ => ?_⟩
      have := hmax hσ
      simp only [Set.mem_setOf_eq] at this
      linarith [min_le_left (E.Vbar - E.expUBar σc) (m / 2)]
    · refine ⟨m / 2, by linarith, le_rfl, fun σ hσ => (hne ⟨σ, hσ⟩).elim⟩
  have hπlθ : 0 < (πl : Θ → ℝ) θ := by
    have := hball πl (by rw [dist_self]; exact hr)
    linarith
  have hπ0 : 0 < E.π0 θ := ENNReal.toReal_pos (E.prior_pos θ) (PMF.apply_ne_top _ _)
  refine ⟨η, hη0, (πl : Θ → ℝ) θ / (2 * E.π0 θ) * η, by positivity, fun σ hσ hval => ?_⟩
  have hout : σ ∉ C := fun hσC => by linarith [hηC σ hσC]
  have hgt : m / 2 < ((σ : Measure (Belief Θ)) B).toReal := by
    have : ¬ (σ : Measure (Belief Θ)) B ≤ ENNReal.ofReal (m / 2) := fun h => hout ⟨hσ, h⟩
    push_neg at this
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top _ _)).1 this
  unfold Environment.condOnState
  have hint : IntegrableOn (fun π : Belief Θ => (π : Θ → ℝ) θ / E.π0 θ) B
      (σ : Measure (Belief Θ)) := by
    refine Integrable.integrableOn ?_
    refine Integrable.of_bound ((continuous_coord θ).div_const _).aestronglyMeasurable
      (1 / E.π0 θ) (Eventually.of_forall fun π => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hπ0]
    exact div_le_div_of_nonneg_right (coord_abs_le π θ) hπ0.le
  calc (πl : Θ → ℝ) θ / (2 * E.π0 θ) * η
      ≤ (πl : Θ → ℝ) θ / (2 * E.π0 θ) * ((σ : Measure (Belief Θ)) B).toReal := by
        gcongr; linarith
    _ = ∫ _π in B, (πl : Θ → ℝ) θ / 2 / E.π0 θ ∂(σ : Measure (Belief Θ)) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]; ring
    _ ≤ ∫ π in B, (π : Θ → ℝ) θ / E.π0 θ ∂(σ : Measure (Belief Θ)) := by
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint
          Metric.isOpen_ball.measurableSet fun π hπ => ?_
        exact div_le_div_of_nonneg_right (hball π hπ).le hπ0.le

end Infra

end SelectiveDisclosure



/-! The "mimic" deviation of Appendix D: type `t + 1` runs a fully revealing experiment first and
then imitates type `t`, disclosing the revealing outcome only in a chosen state and event. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false

open MeasureTheory

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- insert a pair at position `1` of a history -/
def ins (y : Experiment Θ × ℕ) : Hist Θ → Hist Θ
  | [] => []
  | x :: rest => x :: y :: rest

/-- shift disclosed indices by one (ignoring index `0`) -/
def shiftD (D : Finset ℕ) : Finset ℕ := (D.filter (1 ≤ ·)).image (· + 1)

theorem mem_shiftD {D : Finset ℕ} {i : ℕ} (hi : 1 ≤ i) : i + 1 ∈ shiftD D ↔ i ∈ D := by
  unfold shiftD
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨j, ⟨hj, -⟩, hji⟩; have : j = i := by omega
    subst this; exact hj
  · intro h; exact ⟨i, ⟨h, hi⟩, rfl⟩

theorem one_not_mem_shiftD (D : Finset ℕ) : 1 ∉ shiftD D := by
  unfold shiftD
  simp only [Finset.mem_image, Finset.mem_filter, not_exists, not_and]
  intro j _ hj; omega

theorem filter_zipIdx_shift (rest : Hist Θ) :
    ∀ (k : ℕ) (D D' : Finset ℕ), (∀ i, k ≤ i → (i + 1 ∈ D' ↔ i ∈ D)) →
      ((rest.zipIdx (k + 1)).filter (fun y => decide (y.2 ∈ D'))).map Prod.fst =
        ((rest.zipIdx k).filter (fun y => decide (y.2 ∈ D))).map Prod.fst := by
  induction rest with
  | nil => intros; simp
  | cons z rest ih =>
    intro k D D' h
    simp only [List.zipIdx_cons, List.filter_cons]
    have ih' := ih (k + 1) D D' (fun i hi => h i (by omega))
    by_cases hk : k ∈ D
    · have hk' : k + 1 ∈ D' := (h k le_rfl).2 hk
      simp only [hk, hk', decide_true, if_true, List.map_cons, ih']
    · have hk' : k + 1 ∉ D' := fun hh => hk ((h k le_rfl).1 hh)
      simp only [hk, hk', decide_false, Bool.false_eq_true, if_false, ih']

theorem disclosed_ins_shift (x y : Experiment Θ × ℕ) (rest : Hist Θ) (D : Finset ℕ) :
    disclosed (x :: y :: rest) (shiftD D) = disclosed (x :: rest) D := by
  simp only [disclosed, List.zipIdx_cons, List.filter_cons, one_not_mem_shiftD, decide_false,
    Bool.false_eq_true, if_false, List.cons.injEq, true_and]
  exact filter_zipIdx_shift rest 1 D (shiftD D) (fun i hi => mem_shiftD hi)

theorem disclosed_ins_shift_one (x y : Experiment Θ × ℕ) (rest : Hist Θ) (D : Finset ℕ) :
    disclosed (x :: y :: rest) (shiftD D ∪ {1}) = ins y (disclosed (x :: rest) D) := by
  have h1 : (1 : ℕ) ∈ shiftD D ∪ {1} := by simp
  simp only [disclosed, ins, List.zipIdx_cons, List.filter_cons, h1, decide_true, if_true,
    List.map_cons, List.cons.injEq, true_and]
  refine filter_zipIdx_shift rest 1 D (shiftD D ∪ {1}) (fun i hi => ?_)
  rw [Finset.mem_union, Finset.mem_singleton, mem_shiftD hi]
  constructor
  · rintro (h | h)
    · exact h
    · omega
  · exact Or.inl

open Classical in
/-- The deviation of type `t + 1`: run the fully revealing experiment first, then imitate type `t`;
disclose the revealing outcome iff it shows `θl` and type `t`'s receiver history satisfies `c`. -/
noncomputable def mimic (σs : SenderStrategy Θ) (t : ℕ) (θl : Θ) (c : Hist Θ → Prop) :
    SenderStrategy Θ where
  init := σs.init
  next := fun t' h => if t' = t + 1 then
      (match h with
        | [] => PMF.pure none
        | [_] => PMF.pure (some (expFR Θ))
        | x :: _ :: rest => σs.next t (x :: rest))
    else σs.next t' h
  disclose := fun t' hs => if t' = t + 1 then
      (match hs with
        | x :: y :: rest => (σs.disclose t (x :: rest)).map fun D =>
            if y.2 = idx θl ∧ c (disclosed (x :: rest) D) then shiftD D ∪ {1} else shiftD D
        | _ => σs.disclose t hs)
    else σs.disclose t' hs

theorem bind_congr_supp {α β : Type*} (q : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ q.support, f a = g a) : q.bind f = q.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : q a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff _ _).2 ha)]

theorem addRun_congr {σ1 σ2 : SenderStrategy Θ} {θ : Θ} {t : ℕ}
    (hn : ∀ h, σ1.next t h = σ2.next t h) :
    ∀ m h, σ1.addRun θ t m h = σ2.addRun θ t m h := by
  intro m
  induction m with
  | zero => intro h; rfl
  | succ m ih =>
    intro h
    simp only [SenderStrategy.addRun, hn, ih]

theorem recvLaw_congr {σ1 σ2 : SenderStrategy Θ} {θ : Θ} {t : ℕ} (hi : σ1.init = σ2.init)
    (hn : ∀ h, σ1.next t h = σ2.next t h) (hd : ∀ hs, σ1.disclose t hs = σ2.disclose t hs) :
    σ1.recvLaw θ t = σ2.recvLaw θ t := by
  unfold SenderStrategy.recvLaw SenderStrategy.contExp SenderStrategy.contDisc
  simp only [hi, addRun_congr hn, hd]

theorem mimic_recvLaw_ne (σs : SenderStrategy Θ) (t : ℕ) (θl : Θ) (c : Hist Θ → Prop)
    {t' : ℕ} (ht : t' ≠ t + 1) (θ : Θ) :
    (mimic σs t θl c).recvLaw θ t' = σs.recvLaw θ t' :=
  recvLaw_congr rfl (fun h => by simp [mimic, ht]) (fun hs => by simp [mimic, ht])

theorem addRun_mimic (σs : SenderStrategy Θ) (t : ℕ) (θl : Θ) (c : Hist Θ → Prop) (θ : Θ)
    (y : Experiment Θ × ℕ) :
    ∀ m x rest, (mimic σs t θl c).addRun θ (t + 1) m (x :: y :: rest) =
      (σs.addRun θ t m (x :: rest)).map (ins y) := by
  intro m
  induction m with
  | zero => intro x rest; simp [SenderStrategy.addRun, PMF.pure_map, ins]
  | succ m ih =>
    intro x rest
    have hn : (mimic σs t θl c).next (t + 1) (x :: y :: rest) = σs.next t (x :: rest) := by
      simp [mimic]
    simp only [SenderStrategy.addRun, hn, PMF.map_bind]
    congr 1
    funext o
    cases o with
    | none => simp [PMF.pure_map, ins]
    | some σ =>
      simp only [PMF.map_bind]
      congr 1
      funext s
      have := ih x (rest ++ [(σ, s)])
      simpa using this

open Classical in
theorem contDisc_mimic (σs : SenderStrategy Θ) (t : ℕ) (θl : Θ) (c : Hist Θ → Prop)
    (x y : Experiment Θ × ℕ) (rest : Hist Θ) :
    (mimic σs t θl c).contDisc (t + 1) (x :: y :: rest) =
      (σs.contDisc t (x :: rest)).map
        (fun hr => if y.2 = idx θl ∧ c hr then ins y hr else hr) := by
  classical
  unfold SenderStrategy.contDisc
  have hd : (mimic σs t θl c).disclose (t + 1) (x :: y :: rest) =
      (σs.disclose t (x :: rest)).map fun D =>
        if y.2 = idx θl ∧ c (disclosed (x :: rest) D) then shiftD D ∪ {1} else shiftD D := by
    simp only [mimic, if_true]
  rw [hd, PMF.map_comp, PMF.map_comp]
  congr 1
  funext D
  simp only [Function.comp]
  split_ifs with h
  · exact disclosed_ins_shift_one x y rest D
  · exact disclosed_ins_shift x y rest D

/-- the receiver-history transformation produced by the mimic deviation in state `θ` -/
noncomputable def mimicT (θl : Θ) (c : Hist Θ → Prop) (θ : Θ) (hr : Hist Θ) : Hist Θ := by
  classical
  exact if idx θ = idx θl ∧ c hr then ins (expFR Θ, idx θ) hr else hr

theorem recvLaw_mimic (σs : SenderStrategy Θ) (t : ℕ) (θl : Θ) (c : Hist Θ → Prop) (θ : Θ) :
    (mimic σs t θl c).recvLaw θ (t + 1) = (σs.recvLaw θ t).map (mimicT θl c θ) := by
  classical
  unfold SenderStrategy.recvLaw
  simp only [PMF.map_bind]
  have hi : (mimic σs t θl c).init = σs.init := rfl
  rw [hi]
  congr 1; funext σ0; congr 1; funext s0
  unfold SenderStrategy.contExp
  simp only [List.length_singleton, Nat.add_sub_cancel]
  -- the first step runs the revealing experiment
  have h1 : (mimic σs t θl c).addRun θ (t + 1) (t + 1) [(σ0, s0)] =
      (σs.addRun θ t t [(σ0, s0)]).map (ins (expFR Θ, idx θ)) := by
    have hn : (mimic σs t θl c).next (t + 1) [(σ0, s0)] = PMF.pure (some (expFR Θ)) := by
      simp [mimic]
    simp only [SenderStrategy.addRun, hn, PMF.pure_bind]
    have : (expFR Θ) θ = PMF.pure (idx θ) := rfl
    rw [this, PMF.pure_bind]
    exact addRun_mimic σs t θl c θ _ t _ []
  rw [h1, PMF.bind_map, PMF.map_bind]
  refine bind_congr_supp _ _ _ fun hs hhs => ?_
  obtain ⟨hpre, -, -⟩ := addRun_support σs θ t t _ _ ((PMF.mem_support_iff _ _).1 hhs)
  obtain ⟨rest, rfl⟩ := hpre
  simp only [Function.comp, List.singleton_append, ins]
  rw [contDisc_mimic]
  congr 1

end Infra

end SelectiveDisclosure


/-! Per-type payoffs and the type-imitation inequality of Appendix D. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false

open MeasureTheory

namespace SelectiveDisclosure

namespace Infra

open Play

attribute [local instance] measPlay

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-! ### Per-type payoffs -/

/-- the payoff of type `t` -/
noncomputable def typeVal (E : Environment Θ A) (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A)
    (t : ℕ) : ℝ :=
  ∑ θ, E.π0 θ * expect (σs.recvLaw θ t) (recvValue E α)

theorem pi0_nonneg (E : Environment Θ A) (θ : Θ) : 0 ≤ E.π0 θ := ENNReal.toReal_nonneg

theorem pi0_sum (E : Environment Θ A) : ∑ θ, E.π0 θ = 1 := (prior_simplex E).2

theorem pi0_pos (E : Environment Θ A) (θ : Θ) : 0 < E.π0 θ :=
  ENNReal.toReal_pos (E.prior_pos θ) (PMF.apply_ne_top _ _)

theorem abs_typeVal_le (E : Environment Θ A) (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A)
    (t : ℕ) : |typeVal E σs α t| ≤ usBound E := by
  unfold typeVal
  calc |∑ θ, E.π0 θ * expect (σs.recvLaw θ t) (recvValue E α)|
      ≤ ∑ θ, |E.π0 θ * expect (σs.recvLaw θ t) (recvValue E α)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ θ, E.π0 θ * usBound E := by
        refine Finset.sum_le_sum fun θ _ => ?_
        rw [abs_mul, abs_of_nonneg (pi0_nonneg E θ)]
        exact mul_le_mul_of_nonneg_left (abs_expect_le _ (abs_recvValue_le E α))
          (pi0_nonneg E θ)
    _ = usBound E := by rw [← Finset.sum_mul, pi0_sum, one_mul]

theorem bdd_typeVal (E : Environment Θ A) (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) :
    Bdd (typeVal E σs α) := ⟨_, abs_typeVal_le E σs α⟩

theorem senderPayoff_tsum (E : Environment Θ A) (p : PMF ℕ) (σs : SenderStrategy Θ)
    (α : ReceiverStrategy Θ A) :
    senderPayoff E p σs α = ∑' t, (p t).toReal * typeVal E σs α t := by
  unfold senderPayoff typeVal
  simp only [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun θ _ => ?_]
  · refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← tsum_mul_left]
    congr 1; funext t; ring
  · have := summable_mul p (bdd_expect (fun t => σs.recvLaw θ t) (bdd_recvValue E α))
    exact (this.mul_left (E.π0 θ)).congr fun t => by ring

/-- changing only type `t1`'s strategy changes the ex ante payoff by `p(t1)` times the change of
type `t1`'s payoff -/
theorem senderPayoff_sub (E : Environment Θ A) (p : PMF ℕ) (σs σs' : SenderStrategy Θ)
    (α : ReceiverStrategy Θ A) (t1 : ℕ)
    (hsame : ∀ t, t ≠ t1 → ∀ θ, σs'.recvLaw θ t = σs.recvLaw θ t) :
    senderPayoff E p σs' α - senderPayoff E p σs α =
      (p t1).toReal * (typeVal E σs' α t1 - typeVal E σs α t1) := by
  rw [senderPayoff_tsum, senderPayoff_tsum, ← Summable.tsum_sub (summable_mul p (bdd_typeVal _ _ _))
    (summable_mul p (bdd_typeVal _ _ _))]
  rw [tsum_eq_single t1]
  · ring
  · intro t ht
    have : typeVal E σs' α t = typeVal E σs α t := by
      unfold typeVal; simp only [hsame t ht]
    rw [this]; ring

/-! ### Supports of receiver laws -/

theorem recvLaw_support (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) {hr : Hist Θ}
    (h : σs.recvLaw θ t hr ≠ 0) :
    hr ≠ [] ∧ hr.length ≤ t + 1 ∧ ∀ z ∈ hr, z.1 θ z.2 ≠ 0 := by
  unfold SenderStrategy.recvLaw SenderStrategy.contExp SenderStrategy.contDisc at h
  rw [← PMF.mem_support_iff] at h
  simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at h
  obtain ⟨σ0, -, s0, hs0, hs, hhs, D, -, rfl⟩ := h
  rw [PMF.mem_support_iff] at hs0 hhs
  obtain ⟨⟨rest, rfl⟩, hlen, hpos⟩ := addRun_support σs θ t _ _ _ hhs
  refine ⟨by simp [disclosed], ?_, fun z hz => ?_⟩
  · have := length_disclosed ([(σ0, s0)] ++ rest) D
    simp only [List.length_singleton, List.length_append] at hlen this ⊢
    omega
  · exact hpos (by intro x hx; simp at hx; subst hx; exact hs0) z (mem_of_mem_disclosed hz)

theorem disclosed_full' (hs : Hist Θ) (D : Finset ℕ) (hD : Finset.Icc 1 (hs.length - 1) ⊆ D) :
    disclosed hs D = hs := by
  cases hs with
  | nil => rfl
  | cons y rest =>
    simp only [disclosed, List.cons.injEq, true_and]
    have : (rest.zipIdx 1).filter (fun z => decide (z.2 ∈ D)) = rest.zipIdx 1 := by
      rw [List.filter_eq_self]
      intro z hz
      have h1 := List.le_snd_of_mem_zipIdx hz
      have h2 := List.snd_lt_add_of_mem_zipIdx hz
      simp only [decide_eq_true_eq]
      apply hD
      simp only [List.length_cons, Nat.add_sub_cancel, Finset.mem_Icc]
      omega
    rw [this, List.zipIdx_map_fst]

/-! ### Information sets where the receiver is sure of the state -/

variable {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ} {α : ReceiverStrategy Θ A}
  {ν : ConditionalLaw (Play Θ)}

theorem recvValue_of_sure [Nonempty A] (hA1 : E.Assumption1) (hpebe : IsPEBE E p σs α ν)
    {h : Hist Θ} {θ : Θ} (hR : (recvInfo p h).Nonempty)
    (hsub : recvInfo p h ⊆ {P : Play Θ | P.θ = θ}) : recvValue E α h = E.uState θ := by
  have hν := hpebe.1
  have hrecv := hpebe.2.2.1
  have hRs : recvInfo p h ⊆ feasibleSet p := fun P hP => hP.1
  have hbel : recvBelief ν p h = Pi.single θ 1 := by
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
  obtain ⟨a, ha⟩ := astar_single E hA1 θ
  obtain ⟨h1, h2⟩ := uLow_eq_uBar_of_single E ha
  have hα := hrecv h hR
  rw [hbel] at hα
  have le1 := recvValue_le_uBar E α h _ hα
  have le2 := uLow_le_recvValue E α h _ hα
  unfold Environment.uState
  rw [h2] at le1 ⊢; rw [h1] at le2
  linarith

/-- the revealed history produced by the mimic deviation is reached and pins down the state -/
theorem recvValue_ins [Nonempty A] (hA1 : E.Assumption1) (hpebe : IsPEBE E p σs α ν)
    {t : ℕ} (ht1 : p (t + 1) ≠ 0) {θl : Θ} {hr : Hist Θ} (hhr : σs.recvLaw θl t hr ≠ 0) :
    recvValue E α (ins (expFR Θ, idx θl) hr) = E.uState θl := by
  obtain ⟨hne, hlen, hpos⟩ := recvLaw_support σs θl t hhr
  obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  set y : Experiment Θ × ℕ := (expFR Θ, idx θl)
  have hy : y.1 θl y.2 ≠ 0 := by simp [y, expFR]
  refine recvValue_of_sure hA1 hpebe ?_ ?_
  · refine ⟨⟨θl, t + 1, x :: y :: rest, Finset.Icc 1 (rest.length + 1)⟩, ⟨ht1, by simp, ?_, ?_, ?_⟩,
      ?_⟩
    · simp only [List.length_cons] at hlen ⊢; omega
    · intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact hpos _ List.mem_cons_self
      · exact hy
      · exact hpos _ (List.mem_cons_of_mem _ hz)
    · simp
    · simp only [ins]
      exact disclosed_full' _ _ (by simp)
  · rintro P ⟨hF, hd⟩
    have hyP : y ∈ P.hs := mem_of_mem_disclosed (by rw [hd]; simp [ins])
    have := hF.2.2.2.1 _ hyP
    simp only [y, expFR, PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at this
    exact idx_inj this.symm

/-! ### The imitation inequality -/

theorem bdd_add {X : Type*} {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd fun x => f x + g x := by
  obtain ⟨C, hC⟩ := hf; obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem bdd_smul {X : Type*} (c : ℝ) {f : X → ℝ} (hf : Bdd f) : Bdd fun x => c * f x := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨|c| * C, fun x => by
    show |c * f x| ≤ _
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)⟩

theorem bdd_comp {X Y : Type*} {f : X → ℝ} (hf : Bdd f) (φ : Y → X) : Bdd fun y => f (φ y) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun y => hC _⟩

/-- the conditional probability that type `t`'s receiver posterior lies in `B` in state `θ` -/
noncomputable def hitProb (hν : IsCPS p ν) (E : Environment Θ A) (σs : SenderStrategy Θ)
    (B : Set (Belief Θ)) (θ : Θ) (t : ℕ) : ℝ :=
  expect (σs.recvLaw θ t) (fun h => B.indicator (fun _ => (1 : ℝ)) (post E hν h))

theorem bdd_ind (f : Hist Θ → Belief Θ) (B : Set (Belief Θ)) :
    Bdd (fun h => B.indicator (fun _ => (1 : ℝ)) (f h)) :=
  ⟨1, fun h => by
    by_cases hb : f h ∈ B <;> simp [Set.indicator, hb]⟩

theorem hitProb_nonneg (hν : IsCPS p ν) (B : Set (Belief Θ)) (θ : Θ) (t : ℕ) :
    0 ≤ hitProb hν E σs B θ t := by
  unfold hitProb expect
  exact tsum_nonneg fun h => mul_nonneg ENNReal.toReal_nonneg
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

theorem hitProb_le_one (hν : IsCPS p ν) (B : Set (Belief Θ)) (θ : Θ) (t : ℕ) :
    hitProb hν E σs B θ t ≤ 1 := by
  unfold hitProb
  calc expect (σs.recvLaw θ t) (fun h => B.indicator (fun _ => (1 : ℝ)) (post E hν h))
      ≤ expect (σs.recvLaw θ t) (fun _ => (1 : ℝ)) :=
        expect_mono _ (bdd_ind _ B) ⟨1, fun _ => by simp⟩ fun h _ =>
          Set.indicator_le_self' (fun _ _ => zero_le_one) _
    _ = 1 := expect_const _ _

theorem recvMarg_ne_zero {t : ℕ} (ht : p t ≠ 0) {θ : Θ} {hr : Hist Θ}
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

/-- Type `t + 1` earns at least type `t`'s payoff plus the gain from revealing `θl` on the event
that type `t`'s posterior lies in `B`. -/
theorem typeVal_step [Nonempty A] (hA1 : E.Assumption1) (hpebe : IsPEBE E p σs α ν)
    {t : ℕ} (ht : p t ≠ 0) (ht1 : p (t + 1) ≠ 0) (θl : Θ) (B : Set (Belief Θ)) (g : ℝ)
    (hB : ∀ π ∈ B, E.uBar (π : Θ → ℝ) ≤ E.uState θl - g) :
    typeVal E σs α t + E.π0 θl * g * hitProb hpebe.1 E σs B θl t ≤ typeVal E σs α (t + 1) := by
  have hν := hpebe.1
  have hind := hpebe.2.1
  have hrecv := hpebe.2.2.1
  set c : Hist Θ → Prop := fun hr => post E hν hr ∈ B
  set σs' := mimic σs t θl c
  have hopt := hpebe.2.2.2.1 σs'
  have hdiff := senderPayoff_sub E p σs σs' α (t + 1)
    (fun t' ht' θ => mimic_recvLaw_ne σs t θl c ht' θ)
  have hp1 : 0 < (p (t + 1)).toReal := ENNReal.toReal_pos ht1 (PMF.apply_ne_top _ _)
  have hle : typeVal E σs' α (t + 1) ≤ typeVal E σs α (t + 1) := by
    by_contra hc; push_neg at hc
    have : 0 < (p (t + 1)).toReal * (typeVal E σs' α (t + 1) - typeVal E σs α (t + 1)) :=
      mul_pos hp1 (by linarith)
    linarith
  refine le_trans ?_ hle
  -- compute the deviation's type payoff state by state
  have hstate : ∀ θ, expect (σs.recvLaw θ t) (recvValue E α) +
      (if θ = θl then g * hitProb hν E σs B θl t else 0) ≤
      expect (σs'.recvLaw θ (t + 1)) (recvValue E α) := by
    intro θ
    rw [recvLaw_mimic, expect_map _ _ (bdd_recvValue E α)]
    by_cases hθ : θ = θl
    · subst hθ
      rw [if_pos rfl]
      unfold hitProb
      have hbi := bdd_ind (post E hν) B
      rw [← expect_smul, ← expect_add _ (bdd_recvValue E α) (bdd_smul g hbi)]
      refine expect_mono _ (bdd_add (bdd_recvValue E α) (bdd_smul g hbi))
        (bdd_comp (bdd_recvValue E α) _) fun hr hhr => ?_
      · unfold mimicT
        by_cases hb : post E hν hr ∈ B
        · have hR := recvInfo_nonempty_of_marg hν hind (recvMarg_ne_zero ht hhr)
          have h1 := recvValue_le_uBar E α hr (post E hν hr : Θ → ℝ)
            (by rw [post_eq hν hR]; exact hrecv hr hR)
          have h2 := hB _ hb
          have h3 := recvValue_ins hA1 hpebe ht1 hhr
          simp only [Function.comp, c, hb, and_self, if_true, Set.indicator_of_mem hb, mul_one,
            h3]
          linarith
        · simp [c, hb, Set.indicator]
    · rw [if_neg hθ, add_zero]
      refine le_of_eq (expect_congr _ fun hr _ => ?_)
      unfold mimicT
      have : ¬ (idx θ = idx θl ∧ c hr) := fun h => hθ (idx_inj h.1)
      simp [this]
  unfold typeVal
  calc ∑ θ, E.π0 θ * expect (σs.recvLaw θ t) (recvValue E α) +
        E.π0 θl * g * hitProb hν E σs B θl t
      = ∑ θ, E.π0 θ * (expect (σs.recvLaw θ t) (recvValue E α) +
          (if θ = θl then g * hitProb hν E σs B θl t else 0)) := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        ring
    _ ≤ ∑ θ, E.π0 θ * expect (σs'.recvLaw θ (t + 1)) (recvValue E α) :=
        Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hstate θ) (pi0_nonneg E θ)

end Infra

end SelectiveDisclosure


/-! Region decomposition: every Bayes-plausible distribution of beliefs is weakly improved by a
finitely supported one that puts one barycentre in each best-reply region. Hence the unique optimal
experiment is finitely supported. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

section Regions

variable (E : Environment Θ A)

/-- lexicographic key `(uˢ(a), index of a)` -/
noncomputable def akey (a : A) : ℝ ×ₗ ℕ := toLex (E.us a, ((Fintype.equivFin A) a : ℕ))

theorem akey_inj : Function.Injective (akey E) := by
  intro a a' h
  have h2 := congrArg (fun z : ℝ ×ₗ ℕ => (ofLex z).2) h
  simp only [akey, ofLex_toLex] at h2
  exact (Fintype.equivFin A).injective (Fin.ext h2)

theorem akey_lt_of_us_lt {a a' : A} (h : E.us a < E.us a') : akey E a < akey E a' :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

/-- `S_a`: the beliefs at which `a` is the key-maximal receiver best reply -/
def region (a : A) : Set (Belief Θ) :=
  {π | a ∈ E.Astar (π : Θ → ℝ) ∧ ∀ a', akey E a < akey E a' → a' ∉ E.Astar (π : Θ → ℝ)}

theorem measurableSet_region (a : A) : MeasurableSet (region E a) := by
  have : region E a = {π : Belief Θ | a ∈ E.Astar (π : Θ → ℝ)} ∩
      ⋂ a' ∈ (Finset.univ.filter fun a' => akey E a < akey E a'),
        {π : Belief Θ | a' ∈ E.Astar (π : Θ → ℝ)}ᶜ := by
    ext π; simp [region]
  rw [this]
  exact (isClosed_astar E a).measurableSet.inter
    (Finset.measurableSet_biInter _ fun a' _ => (isClosed_astar E a').measurableSet.compl)

theorem region_disjoint : Pairwise (Function.onFun Disjoint (region E)) := by
  intro a a' hne
  refine Set.disjoint_left.2 fun π h1 h2 => ?_
  rcases lt_trichotomy (akey E a) (akey E a') with h | h | h
  · exact h1.2 a' h h2.1
  · exact hne (akey_inj E h)
  · exact h2.2 a h h1.1

theorem region_cover [Nonempty A] (π : Belief Θ) : ∃ a, π ∈ region E a := by
  classical
  have hne : (Finset.univ.filter fun a => a ∈ E.Astar (π : Θ → ℝ)).Nonempty := by
    obtain ⟨a, ha⟩ := astar_nonempty E (π : Θ → ℝ)
    exact ⟨a, by simpa using ha⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ (akey E) hne
  refine ⟨a, by simpa using ha, fun a' hlt ha' => ?_⟩
  exact absurd (hmax a' (by simpa using ha')) (not_le.2 hlt)

theorem iUnion_region [Nonempty A] : ⋃ a, region E a = Set.univ :=
  Set.eq_univ_of_forall fun π => Set.mem_iUnion.2 (region_cover E π)

theorem uBar_region [Nonempty A] {a : A} {π : Belief Θ} (h : π ∈ region E a) :
    E.uBar (π : Θ → ℝ) = E.us a := by
  obtain ⟨a0, ha0, he⟩ := uBar_mem E (π : Θ → ℝ)
  refine le_antisymm ?_ (us_le_uBar E h.1)
  rw [← he]
  by_contra hc; push_neg at hc
  exact h.2 a0 (akey_lt_of_us_lt E hc) ha0

end Regions

section Integrability

theorem integrable_coord (σ : ProbabilityMeasure (Belief Θ)) (θ : Θ) :
    Integrable (fun π : Belief Θ => (π : Θ → ℝ) θ) (σ : Measure (Belief Θ)) :=
  Integrable.of_bound (continuous_coord θ).measurable.aestronglyMeasurable 1
    (ae_of_all _ fun π => by rw [Real.norm_eq_abs]; exact coord_abs_le π θ)

theorem measurable_uBar [Nonempty A] (E : Environment Θ A) :
    Measurable fun π : Belief Θ => E.uBar (π : Θ → ℝ) :=
  measurable_of_Ici fun c => (isClosed_uBar_ge E c).measurableSet

theorem integrable_uBar [Nonempty A] (E : Environment Θ A) (σ : ProbabilityMeasure (Belief Θ)) :
    Integrable (fun π : Belief Θ => E.uBar (π : Θ → ℝ)) (σ : Measure (Belief Θ)) :=
  Integrable.of_bound (measurable_uBar E).aestronglyMeasurable (usBound E)
    (ae_of_all _ fun π => by rw [Real.norm_eq_abs]; exact abs_uBar_le E _)

theorem integrable_recvPayoff (E : Environment Θ A) (σ : ProbabilityMeasure (Belief Θ)) (a : A) :
    Integrable (fun π : Belief Θ => E.recvPayoff (π : Θ → ℝ) a) (σ : Measure (Belief Θ)) := by
  unfold Environment.recvPayoff
  exact integrable_finsetSum _ fun θ _ => (integrable_coord σ θ).mul_const _

end Integrability

section Decomp

variable [Nonempty A] (E : Environment Θ A) (σ : ProbabilityMeasure (Belief Θ))

/-- `m_a = σ(S_a)` -/
noncomputable def mass (a : A) : ENNReal := (σ : Measure (Belief Θ)) (region E a)

theorem sum_mass : ∑ a, mass E σ a = 1 := by
  unfold mass
  have := measure_biUnion_finset (μ := (σ : Measure (Belief Θ))) (s := Finset.univ)
    (f := region E) ((region_disjoint E).set_pairwise _) (fun a _ => measurableSet_region E a)
  rw [← this]; simp only [Finset.mem_univ, Set.iUnion_true]; rw [iUnion_region, measure_univ]

theorem mass_ne_top (a : A) : mass E σ a ≠ ⊤ := measure_ne_top _ _

/-- the barycentre of `σ` on `S_a` (the prior if `S_a` is null) -/
noncomputable def bary (a : A) (θ : Θ) : ℝ :=
  if mass E σ a = 0 then E.π0 θ
  else (∫ π in region E a, (π : Θ → ℝ) θ ∂(σ : Measure (Belief Θ))) / (mass E σ a).toReal

theorem mass_mul_bary (a : A) (θ : Θ) :
    (mass E σ a).toReal * bary E σ a θ =
      ∫ π in region E a, (π : Θ → ℝ) θ ∂(σ : Measure (Belief Θ)) := by
  unfold bary
  split_ifs with h
  · rw [h, setIntegral_measure_zero _ h]; simp
  · have : (mass E σ a).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨h, mass_ne_top E σ a⟩
    field_simp

theorem setIntegral_sum_coord (a : A) :
    ∑ θ, ∫ π in region E a, (π : Θ → ℝ) θ ∂(σ : Measure (Belief Θ)) = (mass E σ a).toReal := by
  rw [← integral_finsetSum _ fun θ _ => (integrable_coord σ θ).integrableOn]
  have : ∀ π : Belief Θ, ∑ θ, (π : Θ → ℝ) θ = 1 := fun π => π.2.2
  simp_rw [this]
  rw [setIntegral_const, smul_eq_mul, mul_one]; rfl

theorem bary_mem (a : A) : bary E σ a ∈ stdSimplex ℝ Θ := by
  by_cases h : mass E σ a = 0
  · have : bary E σ a = E.π0 := by funext θ; simp [bary, h]
    rw [this]; exact prior_simplex E
  · have hm : 0 < (mass E σ a).toReal := ENNReal.toReal_pos h (mass_ne_top E σ a)
    have hb : ∀ θ, bary E σ a θ =
        (∫ π in region E a, (π : Θ → ℝ) θ ∂(σ : Measure (Belief Θ))) / (mass E σ a).toReal :=
      fun θ => by simp [bary, h]
    refine ⟨fun θ => ?_, ?_⟩
    · rw [hb]
      exact div_nonneg (setIntegral_nonneg (measurableSet_region E a) fun π _ => π.2.1 θ) hm.le
    · simp_rw [hb]
      rw [← Finset.sum_div, setIntegral_sum_coord, div_self hm.ne']

/-- the barycentre as a belief -/
noncomputable def baryB (a : A) : Belief Θ := ⟨bary E σ a, bary_mem E σ a⟩

theorem recvPayoff_bary (a a' : A) :
    (mass E σ a).toReal * E.recvPayoff (bary E σ a) a' =
      ∫ π in region E a, E.recvPayoff (π : Θ → ℝ) a' ∂(σ : Measure (Belief Θ)) := by
  unfold Environment.recvPayoff
  rw [Finset.mul_sum, integral_finsetSum _ fun θ _ =>
    ((integrable_coord σ θ).mul_const _).integrableOn]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← mul_assoc, mass_mul_bary, integral_mul_const]

theorem astar_bary (a : A) (h : mass E σ a ≠ 0) : a ∈ E.Astar (bary E σ a) := by
  intro a'
  have hm : 0 < (mass E σ a).toReal := ENNReal.toReal_pos h (mass_ne_top E σ a)
  refine le_of_mul_le_mul_left ?_ hm
  rw [recvPayoff_bary, recvPayoff_bary]
  exact setIntegral_mono_on (integrable_recvPayoff E σ a').integrableOn
    (integrable_recvPayoff E σ a).integrableOn (measurableSet_region E a) fun π hπ => hπ.1 a'

/-- the law of the barycentres -/
noncomputable def massPMF : PMF A := PMF.ofFintype (mass E σ) (sum_mass E σ)

theorem massPMF_apply (a : A) : massPMF E σ a = mass E σ a := rfl

/-- the finitely supported improvement `Σ_a m_a δ_{b_a}` -/
noncomputable def decomp : ProbabilityMeasure (Belief Θ) :=
  ofPMF ((massPMF E σ).map (baryB E σ))

theorem integral_region_sum {f : Belief Θ → ℝ} (hf : Integrable f (σ : Measure (Belief Θ))) :
    ∑ a, ∫ π in region E a, f π ∂(σ : Measure (Belief Θ)) = ∫ π, f π ∂(σ : Measure (Belief Θ)) := by
  rw [← integral_iUnion_fintype (measurableSet_region E) (region_disjoint E)
    (fun a => hf.integrableOn), iUnion_region E, setIntegral_univ]

theorem decomp_bp (hσ : E.BayesPlausible σ) : E.BayesPlausible (decomp E σ) := by
  refine bayesPlausible_ofPMF E _ fun θ => ?_
  rw [expect_map _ _ ⟨1, fun π => coord_abs_le π θ⟩, expect_fintype]
  show ∑ a, (mass E σ a).toReal * bary E σ a θ = E.π0 θ
  simp_rw [mass_mul_bary]
  rw [integral_region_sum E σ (integrable_coord σ θ), hσ θ]

theorem decomp_ge : E.expUBar σ ≤ E.expUBar (decomp E σ) := by
  unfold decomp
  rw [expUBar_ofPMF, expect_map _ _ ⟨usBound E, fun π => abs_uBar_le E _⟩, expect_fintype]
  unfold Environment.expUBar
  rw [← integral_region_sum E σ (integrable_uBar E σ)]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [Function.comp, massPMF_apply, baryB]
  have hS : ∫ π in region E a, E.uBar (π : Θ → ℝ) ∂(σ : Measure (Belief Θ)) =
      (mass E σ a).toReal * E.us a := by
    rw [setIntegral_congr_fun (measurableSet_region E a) (fun π hπ => uBar_region E hπ),
      setIntegral_const, smul_eq_mul]; rfl
  rw [hS]
  by_cases h : mass E σ a = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (us_le_uBar E (astar_bary E σ a h)) ENNReal.toReal_nonneg

/-- **The unique optimal experiment is finitely supported**: it equals the law of finitely many
barycentres `b_a`, each having `a` as a receiver best reply whenever it carries mass. -/
theorem unique_optimal_finite {σstar : ProbabilityMeasure (Belief Θ)}
    (hA2 : E.IsUniqueOptimal σstar) :
    ∃ (q : PMF A) (b : A → Belief Θ), (∀ a, q a ≠ 0 → a ∈ E.Astar (b a : Θ → ℝ)) ∧
      σstar = ofPMF (q.map b) := by
  refine ⟨massPMF E σstar, baryB E σstar, fun a ha => astar_bary E σstar a ha, ?_⟩
  have hbp := decomp_bp E σstar hA2.1.1
  have hge := decomp_ge E σstar
  have hle := le_Vbar E (decomp E σstar) hbp
  rw [hA2.1.2] at hge
  exact (hA2.2 _ ⟨hbp, le_antisymm hle hge⟩).symm

end Decomp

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


/-! Example of Section 4: the action inequality `uˢ(a) ≤ 6 π(θ₁)` and `V̄(π₀) = 6 π₀(θ₁)`. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {E : Environment (Fin 2) (Fin 3)}

theorem s4_act (hus : E.us = ![0, 2, 3])
    (hbr : ∀ π ∈ stdSimplex ℝ (Fin 2), ∀ a, a ∈ E.Astar π ↔ π 1 ∈ region3 a)
    {π : Fin 2 → ℝ} (hπ : π ∈ stdSimplex ℝ (Fin 2)) {a : Fin 3} (ha : a ∈ E.Astar π) :
    E.us a ≤ 6 * π 1 ∧ (E.us a = 6 * π 1 → E.us a ≤ 2 ∧ (0 < π 1 → E.us a = 2)) := by
  obtain ⟨-, h0, h1⟩ := simplex_two hπ
  rw [hbr π hπ] at ha
  rw [hus]
  fin_cases a <;> simp [region3] at ha ⊢
  · refine ⟨h0, fun h => ?_⟩
    linarith
  · linarith [ha.1]
  · refine ⟨by linarith [ha.1], fun h => ?_⟩
    linarith [ha.1]

theorem s4_uBar_le (hus : E.us = ![0, 2, 3])
    (hbr : ∀ π ∈ stdSimplex ℝ (Fin 2), ∀ a, a ∈ E.Astar π ↔ π 1 ∈ region3 a)
    (π : Belief (Fin 2)) : E.uBar (π : Fin 2 → ℝ) ≤ 6 * (π : Fin 2 → ℝ) 1 := by
  obtain ⟨a, ha, he⟩ := uBar_mem E (π : Fin 2 → ℝ)
  rw [← he]
  exact (s4_act hus hbr π.2 ha).1

theorem s4_expUBar_le (hus : E.us = ![0, 2, 3])
    (hbr : ∀ π ∈ stdSimplex ℝ (Fin 2), ∀ a, a ∈ E.Astar π ↔ π 1 ∈ region3 a)
    {σ : ProbabilityMeasure (Belief (Fin 2))} (hσ : E.BayesPlausible σ) :
    E.expUBar σ ≤ 6 * E.π0 1 := by
  unfold Environment.expUBar
  calc ∫ π, E.uBar (π : Fin 2 → ℝ) ∂(σ : Measure (Belief (Fin 2)))
      ≤ ∫ π, 6 * (π : Fin 2 → ℝ) 1 ∂(σ : Measure (Belief (Fin 2))) :=
        integral_mono (integrable_uBar E σ) ((integrable_coord σ 1).const_mul 6)
          (fun π => s4_uBar_le hus hbr π)
    _ = 6 * E.π0 1 := by rw [integral_const_mul, hσ 1]

/-- the degenerate belief on `θ₀` -/
noncomputable def e0 : Belief (Fin 2) := ⟨Pi.single 0 1, single_simplex 0⟩

theorem e0_one : (e0 : Fin 2 → ℝ) 1 = 0 := rfl
theorem e0_zero : (e0 : Fin 2 → ℝ) 0 = 1 := rfl

theorem s4_uBar_e0 (hus : E.us = ![0, 2, 3])
    (hbr : ∀ π ∈ stdSimplex ℝ (Fin 2), ∀ a, a ∈ E.Astar π ↔ π 1 ∈ region3 a) :
    E.uBar (e0 : Fin 2 → ℝ) = 0 := by
  refine le_antisymm ?_ ?_
  · have := s4_uBar_le hus hbr e0
    rw [e0_one] at this; linarith
  · have h0 : (0 : Fin 3) ∈ E.Astar (e0 : Fin 2 → ℝ) := by
      exact (hbr _ e0.2 0).2 (by show (0 : ℝ) ∈ region3 0; simp [region3])
    have := us_le_uBar E h0
    rw [hus] at this; simpa using this

theorem s4_uBar_b1 (hus : E.us = ![0, 2, 3])
    (hbr : ∀ π ∈ stdSimplex ℝ (Fin 2), ∀ a, a ∈ E.Astar π ↔ π 1 ∈ region3 a) :
    E.uBar (b1 : Fin 2 → ℝ) = 2 := by
  refine le_antisymm ?_ ?_
  · have := s4_uBar_le hus hbr b1
    rw [b1_one] at this; linarith
  · have h0 : (1 : Fin 3) ∈ E.Astar (b1 : Fin 2 → ℝ) := by
      exact (hbr _ b1.2 1).2 (by show (1 / 3 : ℝ) ∈ region3 1; simp [region3]; norm_num)
    have := us_le_uBar E h0
    rw [hus] at this; simpa using this

/-- the optimal two-point experiment `(1 - 3π₁) δ_{θ₀} + 3π₁ δ_{1/3}` -/
noncomputable def w2 (E : Environment (Fin 2) (Fin 3)) : Fin 2 → ENNReal :=
  ![ENNReal.ofReal (1 - 3 * E.π0 1), ENNReal.ofReal (3 * E.π0 1)]

theorem sum_w2 (hprior : E.π0 1 < 1 / 3) : ∑ i, w2 E i = 1 := by
  rw [Fin.sum_univ_two]
  simp only [w2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith [pi0_nonneg E 1])]
  ring_nf
  exact ENNReal.ofReal_one

noncomputable def ptS4 : Fin 2 → Belief (Fin 2) := ![e0, b1]

noncomputable def Q2 (hprior : E.π0 1 < 1 / 3) : PMF (Belief (Fin 2)) :=
  (PMF.ofFintype (w2 E) (sum_w2 hprior)).map ptS4

theorem expect_Q2 (hprior : E.π0 1 < 1 / 3) {f : Belief (Fin 2) → ℝ} (hf : Bdd f) :
    expect (Q2 hprior) f = (1 - 3 * E.π0 1) * f e0 + 3 * E.π0 1 * f b1 := by
  unfold Q2
  rw [expect_map _ _ hf, expect_fintype, Fin.sum_univ_two]
  simp only [PMF.ofFintype_apply, w2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Function.comp, ptS4]
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith [pi0_nonneg E 1])]

theorem s4_bp (hprior : E.π0 1 < 1 / 3) : E.BayesPlausible (ofPMF (Q2 hprior)) := by
  refine bayesPlausible_ofPMF E _ fun θ => ?_
  rw [expect_Q2 hprior ⟨1, fun π => coord_abs_le π θ⟩]
  have hs := simplex_two (prior_simplex E)
  fin_cases θ
  · simp only [Fin.zero_eta, e0_zero, b1_zero]
    linarith [hs.1]
  · simp only [Fin.mk_one, e0_one, b1_one]
    ring

theorem s4_Vbar (hus : E.us = ![0, 2, 3])
    (hbr : ∀ π ∈ stdSimplex ℝ (Fin 2), ∀ a, a ∈ E.Astar π ↔ π 1 ∈ region3 a)
    (hprior : E.π0 1 < 1 / 3) : E.Vbar = 6 * E.π0 1 := by
  have hval : E.expUBar (ofPMF (Q2 hprior)) = 6 * E.π0 1 := by
    rw [expUBar_ofPMF, expect_Q2 hprior ⟨_, fun π => abs_uBar_le E _⟩, s4_uBar_e0 hus hbr,
      s4_uBar_b1 hus hbr]
    ring
  have hub : ∀ v ∈ {v | ∃ σ : ProbabilityMeasure (Belief (Fin 2)), E.BayesPlausible σ ∧
      E.expUBar σ = v}, v ≤ 6 * E.π0 1 := by
    rintro v ⟨σ, hσ, rfl⟩
    exact s4_expUBar_le hus hbr hσ
  unfold Environment.Vbar
  refine le_antisymm (csSup_le ⟨_, ofPMF (Q2 hprior), s4_bp hprior, rfl⟩ hub) ?_
  rw [← hval]
  exact le_csSup ⟨_, hub⟩ ⟨ofPMF (Q2 hprior), s4_bp hprior, rfl⟩

end Infra

end SelectiveDisclosure


/-! Example of Section 4: no PEBE attains `V̄(π₀)`. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

theorem expect_single {X : Type*} [DecidableEq X] (q : PMF X) (x0 : X) (c : ℝ) :
    expect q (fun y => if y = x0 then c else 0) = (q x0).toReal * c := by
  unfold expect
  rw [tsum_eq_single x0]
  · simp
  · intro y hy; simp [hy]

theorem expect_pos_of {X : Type*} (q : PMF X) {f : X → ℝ} (hf : Bdd f)
    (h0 : ∀ x, q x ≠ 0 → 0 ≤ f x) (x0 : X) (hq : q x0 ≠ 0) (hpos : 0 < f x0) :
    0 < expect q f := by
  unfold expect
  have hs := summable_mul q hf
  have hnn : ∀ x, 0 ≤ (q x).toReal * f x := fun x => by
    by_cases hx : q x = 0
    · simp [hx]
    · exact mul_nonneg ENNReal.toReal_nonneg (h0 x hx)
  calc 0 < (q x0).toReal * f x0 :=
        mul_pos (ENNReal.toReal_pos hq (PMF.apply_ne_top _ _)) hpos
    _ ≤ ∑' x, (q x).toReal * f x := hs.le_tsum x0 (fun j _ => hnn j)

theorem expect_sub' {X : Type*} (q : PMF X) {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) :
    expect q (fun x => f x - g x) = expect q f - expect q g := by
  have hg' : Bdd fun x => (-1) * g x := by
    obtain ⟨C, hC⟩ := hg; exact ⟨C, fun x => by rw [abs_mul]; simpa using hC x⟩
  have := expect_add q hf hg'
  rw [expect_smul] at this
  have e1 : (fun x => f x - g x) = fun x => f x + -1 * g x := by funext x; ring
  rw [e1, this]; ring

theorem recvLaw_ge {Θ : Type*} (σs : SenderStrategy Θ) (θ : Θ) (t : ℕ) (σ0 : Experiment Θ)
    (s0 : ℕ) (hr : Hist Θ) :
    σs.init σ0 * σ0 θ s0 * σs.contExp θ t [(σ0, s0)] hr ≤ σs.recvLaw θ t hr := by
  unfold SenderStrategy.recvLaw
  rw [PMF.bind_apply]
  refine le_trans ?_ (ENNReal.le_tsum σ0)
  rw [mul_assoc]
  gcongr
  rw [PMF.bind_apply]
  exact ENNReal.le_tsum (f := fun s => σ0 θ s * σs.contExp θ t [(σ0, s)] hr) s0

variable {E : Environment (Fin 2) (Fin 3)} {p : PMF ℕ} {σs : SenderStrategy (Fin 2)}
  {α : ReceiverStrategy (Fin 2) (Fin 3)} {ν : ConditionalLaw (Play (Fin 2))}

theorem s4_val_le (hus : E.us = ![0, 2, 3])
    (hbr : ∀ π ∈ stdSimplex ℝ (Fin 2), ∀ a, a ∈ E.Astar π ↔ π 1 ∈ region3 a)
    (hpebe : IsPEBE E p σs α ν) {h : Hist (Fin 2)} (hh : recvMarg E p σs h ≠ 0) :
    recvValue E α h ≤ 6 * (post E hpebe.1 h : Fin 2 → ℝ) 1 := by
  have hR := recvInfo_nonempty_of_marg hpebe.1 hpebe.2.1 hh
  unfold recvValue
  calc ∑ a, (α h a).toReal * E.us a ≤ ∑ a, (α h a).toReal * (6 * (post E hpebe.1 h : Fin 2 → ℝ) 1) := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : α h a = 0
        · simp [ha]
        · have hA := hpebe.2.2.1 h hR a ha
          rw [← post_eq (E := E) hpebe.1 hR] at hA
          exact mul_le_mul_of_nonneg_left (s4_act hus hbr (post E hpebe.1 h).2 hA).1
            ENNReal.toReal_nonneg
    _ = 6 * (post E hpebe.1 h : Fin 2 → ℝ) 1 := by
        rw [← Finset.sum_mul, pmf_fintype_sum_toReal (α h), one_mul]

theorem s4_val_eq (hus : E.us = ![0, 2, 3])
    (hbr : ∀ π ∈ stdSimplex ℝ (Fin 2), ∀ a, a ∈ E.Astar π ↔ π 1 ∈ region3 a)
    (hpebe : IsPEBE E p σs α ν) {h : Hist (Fin 2)} (hh : recvMarg E p σs h ≠ 0)
    (heq : recvValue E α h = 6 * (post E hpebe.1 h : Fin 2 → ℝ) 1) :
    recvValue E α h ≤ 2 ∧ (0 < (post E hpebe.1 h : Fin 2 → ℝ) 1 → recvValue E α h = 2) := by
  have hR := recvInfo_nonempty_of_marg hpebe.1 hpebe.2.1 hh
  set π := (post E hpebe.1 h : Fin 2 → ℝ)
  have hact : ∀ a, α h a ≠ 0 → a ∈ E.Astar π := fun a ha => by
    have hA := hpebe.2.2.1 h hR a ha
    rwa [← post_eq (E := E) hpebe.1 hR] at hA
  have hsum0 : ∑ a, (α h a).toReal * (6 * π 1 - E.us a) = 0 := by
    have : ∑ a, (α h a).toReal * (6 * π 1 - E.us a) = 6 * π 1 - recvValue E α h := by
      unfold recvValue
      simp only [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, pmf_fintype_sum_toReal (α h), one_mul, mul_comm]
    rw [this, heq, sub_self]
  have hnn : ∀ a ∈ Finset.univ, 0 ≤ (α h a).toReal * (6 * π 1 - E.us a) := fun a _ => by
    by_cases ha : α h a = 0
    · simp [ha]
    · have h1 : E.us a ≤ 6 * π 1 := (s4_act hus hbr (post E hpebe.1 h).2 (hact a ha)).1
      exact mul_nonneg ENNReal.toReal_nonneg (by linarith)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum0
  obtain ⟨a0, ha0⟩ : ∃ a, α h a ≠ 0 := by
    by_contra hc
    push_neg at hc
    have := pmf_fintype_sum_toReal (α h)
    simp [hc] at this
  have he : E.us a0 = 6 * π 1 := by
    have := hz a0 (Finset.mem_univ _)
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd ((ENNReal.toReal_eq_zero_iff _).1 h1) (by
        push_neg; exact ⟨ha0, PMF.apply_ne_top _ _⟩)
    · linarith
  have hb : E.us a0 ≤ 2 ∧ (0 < π 1 → E.us a0 = 2) :=
    (s4_act hus hbr (post E hpebe.1 h).2 (hact a0 ha0)).2 he
  rw [heq]
  exact ⟨by linarith [hb.1], fun hp => by linarith [hb.2 hp]⟩

theorem s4_post_pos (hpebe : IsPEBE E p σs α ν) {t : ℕ} (ht : p t ≠ 0) {θ : Fin 2}
    {h : Hist (Fin 2)} (hl : σs.recvLaw θ t h ≠ 0) :
    0 < (post E hpebe.1 h : Fin 2 → ℝ) θ := by
  have hm := recvMarg_ne_zero' (E := E) ht hl
  have hb := post_mul_marg hpebe.1 hpebe.2.1 h θ
  have hMpos : 0 < (recvMarg E p σs h).toReal := ENNReal.toReal_pos hm (PMF.apply_ne_top _ _)
  have hrhs : 0 < (E.prior θ * ∑' t, p t * σs.recvLaw θ t h).toReal := by
    refine ENNReal.toReal_pos (mul_ne_zero (E.prior_pos θ) ?_) ?_
    · intro hz
      rw [ENNReal.tsum_eq_zero] at hz
      exact mul_ne_zero ht hl (hz t)
    · refine ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
      calc ∑' t, p t * σs.recvLaw θ t h ≤ ∑' t, p t * 1 :=
            ENNReal.tsum_le_tsum fun t => by gcongr; exact PMF.coe_le_one _ _
        _ = 1 := by simp
  rw [← hb] at hrhs
  exact pos_of_mul_pos_left hrhs hMpos.le

end Infra

end SelectiveDisclosure


/-! Example of Section 4: the type-1 deviation (reveal `θ₁` with a fully informative experiment). -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

theorem contExp_zero_self {Θ : Type*} (σs : SenderStrategy Θ) (θ : Θ) (x : Experiment Θ × ℕ) :
    σs.contExp θ 0 [x] = PMF.pure [x] := by
  have hd : disclosed [x] = Function.const (Finset ℕ) [x] := by
    funext D; simp [disclosed]
  unfold SenderStrategy.contExp SenderStrategy.contDisc
  rw [show 0 + 1 - [x].length = 0 by simp]
  simp only [SenderStrategy.addRun, PMF.pure_bind, hd, PMF.map_const]

/-- the fully informative experiment on `Fin 2` -/
noncomputable def revE : Experiment (Fin 2) := fun θ => PMF.pure (θ : ℕ)

theorem revE_apply_ne {θ : Fin 2} (h : revE θ 1 ≠ 0) : θ = 1 := by
  by_contra hne
  apply h
  unfold revE
  rw [PMF.pure_apply, if_neg]
  intro h1
  apply hne
  ext
  simp only [Fin.val_one]
  omega

/-- the deviation of type `1` after the initial pair `x` -/
noncomputable def devS4 (σs : SenderStrategy (Fin 2)) (x : Experiment (Fin 2) × ℕ) :
    SenderStrategy (Fin 2) := by
  classical
  exact
  { init := σs.init
    next := fun t h => if t = 1 ∧ h = [x] then PMF.pure (some revE) else σs.next t h
    disclose := fun t hs => if t = 1 ∧ hs = [x, (revE, 1)] then PMF.pure {1}
      else if t = 1 ∧ hs = [x, (revE, 0)] then PMF.pure ∅ else σs.disclose t hs }

theorem devS4_init (σs : SenderStrategy (Fin 2)) (x : Experiment (Fin 2) × ℕ) :
    (devS4 σs x).init = σs.init := rfl

theorem devS4_next (σs : SenderStrategy (Fin 2)) (x : Experiment (Fin 2) × ℕ) (t : ℕ)
    (h : Hist (Fin 2)) (hc : ¬ (t = 1 ∧ h = [x])) : (devS4 σs x).next t h = σs.next t h := by
  simp only [devS4]; rw [if_neg hc]

theorem devS4_next_x (σs : SenderStrategy (Fin 2)) (x : Experiment (Fin 2) × ℕ) :
    (devS4 σs x).next 1 [x] = PMF.pure (some revE) := by
  simp only [devS4]; rw [if_pos (by simp)]

theorem devS4_disc (σs : SenderStrategy (Fin 2)) (x : Experiment (Fin 2) × ℕ) (t : ℕ)
    (hs : Hist (Fin 2)) (hc1 : ¬ (t = 1 ∧ hs = [x, (revE, 1)]))
    (hc0 : ¬ (t = 1 ∧ hs = [x, (revE, 0)])) : (devS4 σs x).disclose t hs = σs.disclose t hs := by
  simp only [devS4]; rw [if_neg hc1, if_neg hc0]

theorem devS4_disc1 (σs : SenderStrategy (Fin 2)) (x : Experiment (Fin 2) × ℕ) :
    (devS4 σs x).disclose 1 [x, (revE, 1)] = PMF.pure {1} := by
  simp only [devS4]; rw [if_pos (by simp)]

theorem devS4_disc0 (σs : SenderStrategy (Fin 2)) (x : Experiment (Fin 2) × ℕ) :
    (devS4 σs x).disclose 1 [x, (revE, 0)] = PMF.pure ∅ := by
  simp only [devS4]
  rw [if_neg (by simp), if_pos (by simp)]

theorem devS4_recvLaw_ne (σs : SenderStrategy (Fin 2)) (x : Experiment (Fin 2) × ℕ) {t : ℕ}
    (ht : t ≠ 1) (θ : Fin 2) : (devS4 σs x).recvLaw θ t = σs.recvLaw θ t :=
  recvLaw_congr rfl (fun h => devS4_next σs x t h (fun hc => ht hc.1))
    (fun hs => devS4_disc σs x t hs (fun hc => ht hc.1) (fun hc => ht hc.1))

theorem devS4_contExp_x (σs : SenderStrategy (Fin 2)) (x : Experiment (Fin 2) × ℕ) (θ : Fin 2) :
    (devS4 σs x).contExp θ 1 [x] =
      PMF.pure (if θ = 1 then [x, (revE, 1)] else [x]) := by
  unfold SenderStrategy.contExp
  rw [show 1 + 1 - [x].length = 1 by simp]
  simp only [SenderStrategy.addRun]
  rw [devS4_next_x, PMF.pure_bind]
  simp only []
  rw [show revE θ = PMF.pure (θ : ℕ) from rfl, PMF.pure_bind, PMF.pure_bind]
  unfold SenderStrategy.contDisc
  fin_cases θ
  · simp only [Fin.zero_eta, Fin.val_zero, List.singleton_append]
    rw [devS4_disc0, PMF.pure_map]
    simp [disclosed]
  · simp only [Fin.mk_one, Fin.val_one, List.singleton_append]
    rw [devS4_disc1, PMF.pure_map, disclosed_full']
    · simp
    · simp

theorem devS4_contExp_ne (σs : SenderStrategy (Fin 2)) (x y : Experiment (Fin 2) × ℕ)
    (hne : y ≠ x) (θ : Fin 2) :
    (devS4 σs x).contExp θ 1 [y] = σs.contExp θ 1 [y] := by
  unfold SenderStrategy.contExp
  rw [show 1 + 1 - [y].length = 1 by simp]
  have hadd : (devS4 σs x).addRun θ 1 1 [y] = σs.addRun θ 1 1 [y] := by
    simp only [SenderStrategy.addRun]
    rw [devS4_next σs x 1 [y] (fun hc => hne (List.singleton_inj.1 hc.2))]
  rw [hadd]
  refine bind_congr_supp _ _ _ fun hs hhs => ?_
  obtain ⟨⟨rest, rfl⟩, -⟩ := addRun_support σs θ 1 _ _ _ ((PMF.mem_support_iff _ _).1 hhs)
  unfold SenderStrategy.contDisc
  rw [devS4_disc]
  · rintro ⟨-, h⟩
    simp only [List.singleton_append, List.cons.injEq] at h
    exact hne h.1
  · rintro ⟨-, h⟩
    simp only [List.singleton_append, List.cons.injEq] at h
    exact hne h.1

end Infra

end SelectiveDisclosure


/-! Example of Section 3.2: the continuation values after the off-path initial pair `xA`. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

/-- comparison of two weighted expectations from a pointwise comparison -/
theorem weighted_le {X : Type*} (q0 q1 : PMF X) (b0 b1 : ℝ) {f0 f1 g0 g1 : X → ℝ}
    (hf0 : Bdd f0) (hf1 : Bdd f1) (hg0 : Bdd g0) (hg1 : Bdd g1)
    (h : ∀ x, b0 * ((q0 x).toReal * f0 x) + b1 * ((q1 x).toReal * f1 x) ≤
      b0 * ((q0 x).toReal * g0 x) + b1 * ((q1 x).toReal * g1 x)) :
    b0 * expect q0 f0 + b1 * expect q1 f1 ≤ b0 * expect q0 g0 + b1 * expect q1 g1 := by
  unfold expect
  have sf := ((summable_mul q0 hf0).mul_left b0).add ((summable_mul q1 hf1).mul_left b1)
  have sg := ((summable_mul q0 hg0).mul_left b0).add ((summable_mul q1 hg1).mul_left b1)
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_mul q0 hf0).mul_left b0).tsum_add ((summable_mul q1 hf1).mul_left b1),
    ← ((summable_mul q0 hg0).mul_left b0).tsum_add ((summable_mul q1 hg1).mul_left b1)]
  exact sf.tsum_le_tsum h sg

/-- the continuation integrand after `[x]` for type `1`, by the next choice -/
noncomputable def Gx {Θ : Type*} (σs : SenderStrategy Θ) (θ : Θ) (x : Experiment Θ × ℕ)
    (f : Hist Θ → ℝ) (o : Option (Experiment Θ)) : ℝ :=
  match o with
  | none => f [x]
  | some σ => expect (σ θ) (fun s => expect (σs.contDisc 1 [x, (σ, s)]) f)

theorem bdd_Gx {Θ : Type*} (σs : SenderStrategy Θ) (θ : Θ) (x : Experiment Θ × ℕ)
    {f : Hist Θ → ℝ} {C : ℝ} (hf : ∀ h, |f h| ≤ C) : Bdd (Gx σs θ x f) := by
  refine ⟨C, fun o => ?_⟩
  cases o with
  | none => exact hf _
  | some σ => exact abs_expect_le _ fun s => abs_expect_le _ hf

theorem expect_contExp_one {Θ : Type*} (σs : SenderStrategy Θ) (θ : Θ) (x : Experiment Θ × ℕ)
    {f : Hist Θ → ℝ} (hf : Bdd f) :
    expect (σs.contExp θ 1 [x]) f = expect (σs.next 1 [x]) (Gx σs θ x f) := by
  unfold SenderStrategy.contExp
  rw [show 1 + 1 - [x].length = 1 by simp, expect_bind _ _ hf]
  simp only [SenderStrategy.addRun]
  rw [expect_bind _ _ (bdd_expect _ hf)]
  congr 1; funext o
  cases o with
  | none =>
    simp only [Gx]
    rw [expect_pure, SenderStrategy.contDisc, expect_map _ _ hf]
    have hd : ∀ D : Finset ℕ, disclosed [x] D = [x] := fun D => by simp [disclosed]
    simp only [Function.comp_def, hd, expect_const]
  | some σ =>
    simp only [Gx]
    rw [expect_bind _ _ (bdd_expect _ hf)]
    simp only [expect_pure, List.singleton_append]

theorem disclosed_two {Θ : Type*} (x y : Experiment Θ × ℕ) (D : Finset ℕ) :
    disclosed [x, y] D = if 1 ∈ D then [x, y] else [x] := by
  by_cases h : 1 ∈ D <;> simp [disclosed, h]

/-- probability of concealing the first additional pair -/
noncomputable def dz {Θ : Type*} (σs : SenderStrategy Θ) (hs : Hist Θ) : ℝ :=
  expect (σs.disclose 1 hs) (fun D => if 1 ∈ D then 0 else 1)

theorem dz_nonneg {Θ : Type*} (σs : SenderStrategy Θ) (hs : Hist Θ) : 0 ≤ dz σs hs := by
  have := expect_mono (σs.disclose 1 hs) (f := fun _ => (0 : ℝ))
    (g := fun D => if 1 ∈ D then 0 else 1) ⟨0, fun _ => by simp⟩
    ⟨1, fun D => by show |(if 1 ∈ D then (0:ℝ) else 1)| ≤ 1; split_ifs <;> simp⟩ (fun D _ => by split_ifs <;> norm_num)
  rwa [expect_const] at this

theorem dz_le_one {Θ : Type*} (σs : SenderStrategy Θ) (hs : Hist Θ) : dz σs hs ≤ 1 := by
  have := expect_mono (σs.disclose 1 hs) (g := fun _ => (1 : ℝ))
    (f := fun D => if 1 ∈ D then 0 else 1) ⟨1, fun D => by show |(if 1 ∈ D then (0:ℝ) else 1)| ≤ 1; split_ifs <;> simp⟩
    ⟨1, fun _ => by simp⟩ (fun D _ => by split_ifs <;> norm_num)
  rwa [expect_const] at this

theorem expect_contDisc_two {Θ : Type*} (σs : SenderStrategy Θ) (x y : Experiment Θ × ℕ)
    {f : Hist Θ → ℝ} (hf : Bdd f) :
    expect (σs.contDisc 1 [x, y]) f = dz σs [x, y] * f [x] + (1 - dz σs [x, y]) * f [x, y] := by
  unfold SenderStrategy.contDisc
  rw [expect_map _ _ hf]
  have hpt : (f ∘ disclosed [x, y]) = fun D =>
      f [x, y] + (f [x] - f [x, y]) * (if 1 ∈ D then 0 else 1) := by
    funext D; simp only [Function.comp_apply, disclosed_two]; split_ifs <;> ring
  rw [hpt, expect_add _ ⟨|f [x, y]|, fun _ => le_rfl⟩
    ⟨|f [x] - f [x, y]|, fun D => by split_ifs <;> simp⟩, expect_const, expect_smul]
  unfold dz; ring

variable {σs : SenderStrategy (Fin 2)} {α : ReceiverStrategy (Fin 2) (Fin 4)}
  {ν : ConditionalLaw (Play (Fin 2))}

/-- the sender's value is at most `1 + 4 μ(θ₁|h)` -/
theorem e32_val_le (hpebe : IsPEBE env32 p32 σs α ν) {h : Hist (Fin 2)}
    (hR : (recvInfo p32 h).Nonempty) :
    recvValue env32 α h ≤ 1 + 4 * recvBelief ν p32 h 1 := by
  have hS := recvBelief_simplex hpebe.1 hR
  unfold recvValue
  calc ∑ a, (α h a).toReal * env32.us a ≤
        ∑ a, (α h a).toReal * (1 + 4 * recvBelief ν p32 h 1) := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : α h a = 0
        · simp [ha]
        · have hreg := (env32_br _ hS a).1 (hpebe.2.2.1 h hR a ha)
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [env32_us]
          fin_cases a <;> simp [region32] at hreg ⊢ <;> linarith [hreg.1]
    _ = 1 + 4 * recvBelief ν p32 h 1 := by
        rw [← Finset.sum_mul, pmf_fintype_sum_toReal (α h), one_mul]

/-- the sender's value when all best replies give the same payoff -/
theorem e32_val_const (hpebe : IsPEBE env32 p32 σs α ν) {h : Hist (Fin 2)}
    (hR : (recvInfo p32 h).Nonempty) (c : ℝ)
    (hc : ∀ a, recvBelief ν p32 h 1 ∈ region32 a → env32.us a = c) :
    recvValue env32 α h = c := by
  have hS := recvBelief_simplex hpebe.1 hR
  unfold recvValue
  calc ∑ a, (α h a).toReal * env32.us a = ∑ a, (α h a).toReal * c := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : α h a = 0
        · simp [ha]
        · rw [hc a ((env32_br _ hS a).1 (hpebe.2.2.1 h hR a ha))]
    _ = c := by rw [← Finset.sum_mul, pmf_fintype_sum_toReal (α h), one_mul]

theorem recvInfo_xA_two (σ : Experiment (Fin 2)) (s : ℕ) (θ : Fin 2) (hs : σ θ s ≠ 0) :
    (recvInfo p32 [xA, (σ, s)]).Nonempty := by
  refine ⟨⟨θ, 1, [xA, (σ, s)], {1}⟩, ⟨p32_one_ne, by simp, by simp, ?_, by simp⟩, ?_⟩
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact σA_ne_zero θ
    · exact hs
  · show disclosed _ _ = _
    rw [disclosed_two]; simp

theorem naive_xA_two (σ : Experiment (Fin 2)) (s : ℕ) :
    naiveBelief env32 [xA, (σ, s)] 1 * (7 / 10 * (σ 0 s).toReal + 3 / 10 * (σ 1 s).toReal) =
      3 / 10 * (σ 1 s).toReal := by
  unfold naiveBelief naiveLik
  simp only [xA, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Fin.sum_univ_two, σA_zero_zero, σA_one_zero, env32_π0_zero, env32_π0_one]
  have h0 : 0 ≤ (σ 0 s).toReal := ENNReal.toReal_nonneg
  have h1 : 0 ≤ (σ 1 s).toReal := ENNReal.toReal_nonneg
  by_cases hz : 5 / 8 * (7 / 10 * (σ 0 s).toReal) + 3 / 8 * (1 / 2 * (σ 1 s).toReal) = 0
  · have e1 : (σ 1 s).toReal = 0 := by linarith
    rw [e1]; simp
  · rw [div_mul_eq_mul_div, div_eq_iff hz]
    ring

end Infra

end SelectiveDisclosure


/-! Example of Section 3.2: no PEBE has the stated properties (type 1 deviates after `xA`). -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

/-- indicator of the history `[xA]` -/
noncomputable def indA (h : Hist (Fin 2)) : ℝ := by
  classical
  exact if h = [xA] then 1 else 0

theorem indA_self : indA [xA] = 1 := by simp [indA]

theorem indA_two (y : Experiment (Fin 2) × ℕ) : indA [xA, y] = 0 := by simp [indA]

theorem indA_abs (h : Hist (Fin 2)) : |indA h| ≤ 1 := by
  unfold indA; split_ifs <;> simp

theorem expect_indA (q : PMF (Hist (Fin 2))) : expect q indA = (q [xA]).toReal := by
  classical
  have : indA = fun h => if h = [xA] then (1 : ℝ) else 0 := by
    funext h; unfold indA; congr
  rw [this, expect_single, mul_one]

variable {σs : SenderStrategy (Fin 2)} {α : ReceiverStrategy (Fin 2) (Fin 4)}
  {ν : ConditionalLaw (Play (Fin 2))}

theorem e32_main (hpebe : IsPEBE env32 p32 σs α ν)
    (hinit : ∀ σ₀, σs.init σ₀ ≠ 0 → σ₀ 0 = σ₀ 1)
    (hoff : ∀ h : Hist (Fin 2), (recvInfo p32 h).Nonempty → ¬ OnPath p32 σs h →
        ∀ θ, recvBelief ν p32 h θ = naiveBelief env32 h θ) : False := by
  classical
  have hF := bdd_recvValue env32 α
  have hFa := abs_recvValue_le env32 α
  have hR1 : (recvInfo p32 [xA]).Nonempty :=
    (nodeA_nonempty 0 p32_zero_ne (by omega)).mono
      ((node0_sub_recvInfo p32 xA 0).trans Set.inter_subset_left)
  have hnaive := hoff [xA] hR1 (offpath_xA hinit [])
  obtain ⟨hc, hb0, hb1⟩ := beliefs_xA hpebe.1 hpebe.2.1 hnaive
  -- the receiver's value at `[xA]`
  have hv1 : recvValue env32 α [xA] = 2 := by
    refine e32_val_const hpebe hR1 2 fun a ha => ?_
    rw [hnaive 1, naive_xA_one] at ha
    fin_cases a <;> simp [region32] at ha ⊢ <;> norm_num at ha <;> rfl
  -- the receiver's value after the revealed `θ₁`
  have hv2 : recvValue env32 α [xA, (revE, 1)] = 7 / 2 := by
    have hR3 : (recvInfo p32 [xA, (revE, 1)]).Nonempty :=
      recvInfo_xA_two revE 1 1 (by simp [revE])
    have hsub : recvInfo p32 [xA, (revE, 1)] ⊆ {P : Play (Fin 2) | P.θ = 1} := by
      intro P hP
      have hmem : (revE, 1) ∈ P.hs :=
        mem_of_mem_disclosed (D := P.D) (by rw [hP.2]; simp)
      exact revE_apply_ne (hP.1.2.2.2.1 _ hmem)
    have hbel := belief_of_sure hpebe.1 hR3 hsub
    refine e32_val_const hpebe hR3 (7 / 2) fun a ha => ?_
    rw [hbel] at ha
    fin_cases a <;> simp [region32] at ha ⊢ <;> norm_num at ha <;> rfl
  -- the deviation's continuation value
  set σd := devS4 σs xA
  set b := senderBelief ν p32 1 [xA]
  have hdev : contValueExp env32 σd α 1 [xA] b = 49 / 20 := by
    unfold contValueExp
    rw [Fin.sum_univ_two, devS4_contExp_x, devS4_contExp_x, expect_pure, expect_pure]
    simp only [show (0 : Fin 2) ≠ 1 by decide, if_false, if_true]
    rw [hv1, hv2, hb0, hb1]; norm_num
  have hSI : (senderInfo p32 1 [xA]).Nonempty :=
    (nodeA_nonempty 0 p32_one_ne (by omega)).mono fun P hP => ⟨hP.1, hP.2.2.1, hP.2.2.2⟩
  have hseq := hpebe.2.2.2.2.1 1 [xA] (by simp) hSI σd
  -- the equilibrium continuation value
  have hb1' : Bdd fun h => indA h + 1 :=
    ⟨2, fun h => by have := indA_abs h; rw [abs_le] at this ⊢; constructor <;> linarith⟩
  have hb5 : Bdd fun h => 5 - 3 * indA h :=
    ⟨8, fun h => by have := indA_abs h; rw [abs_le] at this ⊢; constructor <;> linarith⟩
  have hb1a : ∀ h, |indA h + 1| ≤ 2 := fun h => by
    have := indA_abs h; rw [abs_le] at this ⊢; constructor <;> linarith
  have hb5a : ∀ h, |5 - 3 * indA h| ≤ 8 := fun h => by
    have := indA_abs h; rw [abs_le] at this ⊢; constructor <;> linarith
  set c : Fin 2 → ℝ := fun θ => (σs.contExp θ 1 [xA] [xA]).toReal
  have hL1 : ∀ θ, expect (σs.contExp θ 1 [xA]) (fun h => indA h + 1) = c θ + 1 := by
    intro θ
    rw [expect_add _ ⟨1, indA_abs⟩ ⟨1, fun _ => by simp⟩, expect_const]
    rw [expect_indA]
  have hL5 : ∀ θ, expect (σs.contExp θ 1 [xA]) (fun h => 5 - 3 * indA h) = 5 - 3 * c θ := by
    intro θ
    rw [expect_sub' _ ⟨5, fun _ => by norm_num⟩ ⟨3, fun h => by
      rw [abs_mul]; have := indA_abs h; norm_num; linarith⟩, expect_const, expect_smul,
      expect_indA]
  have hkey : 7 / 10 * expect (σs.contExp 0 1 [xA]) (recvValue env32 α) +
      3 / 10 * expect (σs.contExp 1 1 [xA]) (recvValue env32 α) ≤
      7 / 10 * expect (σs.contExp 0 1 [xA]) (fun h => indA h + 1) +
      3 / 10 * expect (σs.contExp 1 1 [xA]) (fun h => 5 - 3 * indA h) := by
    rw [expect_contExp_one _ _ _ hF, expect_contExp_one _ _ _ hF, expect_contExp_one _ _ _ hb1',
      expect_contExp_one _ _ _ hb5]
    refine weighted_le _ _ _ _ (bdd_Gx _ _ _ hFa) (bdd_Gx _ _ _ hFa) (bdd_Gx _ _ _ hb1a)
      (bdd_Gx _ _ _ hb5a) fun o => ?_
    have hn : 0 ≤ (σs.next 1 [xA] o).toReal := ENNReal.toReal_nonneg
    suffices hs : 7 / 10 * Gx σs 0 xA (recvValue env32 α) o +
        3 / 10 * Gx σs 1 xA (recvValue env32 α) o ≤
        7 / 10 * Gx σs 0 xA (fun h => indA h + 1) o +
        3 / 10 * Gx σs 1 xA (fun h => 5 - 3 * indA h) o by
      nlinarith [mul_le_mul_of_nonneg_left hs hn]
    cases o with
    | none =>
      simp only [Gx, indA_self, hv1]; norm_num
    | some σ =>
      simp only [Gx]
      refine weighted_le _ _ _ _ (bdd_expect _ hF) (bdd_expect _ hF) (bdd_expect _ hb1')
        (bdd_expect _ hb5) fun s => ?_
      rw [expect_contDisc_two _ _ _ hF, expect_contDisc_two _ _ _ hb1',
        expect_contDisc_two _ _ _ hb5]
      simp only [indA_self, indA_two, hv1]
      have hd1 := dz_le_one σs [xA, (σ, s)]
      have hu0 : 0 ≤ (σ 0 s).toReal := ENNReal.toReal_nonneg
      have hu1 : 0 ≤ (σ 1 s).toReal := ENNReal.toReal_nonneg
      have hmv : (7 / 10 * (σ 0 s).toReal + 3 / 10 * (σ 1 s).toReal) *
          recvValue env32 α [xA, (σ, s)] ≤
          (7 / 10 * (σ 0 s).toReal + 3 / 10 * (σ 1 s).toReal) + 6 / 5 * (σ 1 s).toReal := by
        by_cases hm : 7 / 10 * (σ 0 s).toReal + 3 / 10 * (σ 1 s).toReal = 0
        · have e1 : (σ 1 s).toReal = 0 := by linarith
          rw [hm, e1]; norm_num
        · have hθ : ∃ θ, σ θ s ≠ 0 := by
            by_contra hcon
            push_neg at hcon
            apply hm
            simp [hcon]
          obtain ⟨θ, hθ⟩ := hθ
          have hR := recvInfo_xA_two σ s θ hθ
          have hle := e32_val_le hpebe hR
          rw [hoff _ hR (offpath_xA hinit _) 1] at hle
          have hq := naive_xA_two σ s
          have hmpos : 0 < 7 / 10 * (σ 0 s).toReal + 3 / 10 * (σ 1 s).toReal :=
            lt_of_le_of_ne (by positivity) (Ne.symm hm)
          nlinarith [mul_le_mul_of_nonneg_left hle hmpos.le]
      nlinarith [mul_le_mul_of_nonneg_left hmv (sub_nonneg.2 hd1)]
  have hval : contValueExp env32 σs α 1 [xA] b ≤ 7 / 10 * (c 0 + 1) + 3 / 10 * (5 - 3 * c 1) := by
    unfold contValueExp
    rw [Fin.sum_univ_two, hb0, hb1, ← hL1 0, ← hL5 1]
    exact hkey
  have hc0 : 0 ≤ c 0 := ENNReal.toReal_nonneg
  have hceq : c 0 = c 1 := hc
  linarith

end Infra

end SelectiveDisclosure

open SelectiveDisclosure SelectiveDisclosure.Infra Play in
theorem solution : ¬ (∀ (E : Environment (Fin 2) (Fin 4)) (hus : E.us = ![0, 2, 3, 7 / 2])
    (hbr : ∀ π ∈ stdSimplex ℝ (Fin 2), ∀ a, a ∈ E.Astar π ↔ π 1 ∈ region32 a)
    (hprior : E.π0 1 = 3 / 8) (p : PMF ℕ) (hp0 : (p 0).toReal = 1 / 3)
    (hp1 : (p 1).toReal = 2 / 3),
    E.Vbar = 5 / 2 ∧
    ∃ (σs : SenderStrategy (Fin 2)) (α : ReceiverStrategy (Fin 2) (Fin 4))
      (ν : ConditionalLaw (Play (Fin 2))),
      IsPEBE E p σs α ν ∧ senderPayoff E p σs α = 5 / 2 ∧
      (∀ σ₀, σs.init σ₀ ≠ 0 → σ₀ 0 = σ₀ 1) ∧
      (∃ (σ : Experiment (Fin 2)) (s : ℕ), (σ 1 s).toReal = 1 ∧ (σ 0 s).toReal = 3 / 5 ∧
        ∀ σ₀ s₀, σs.init σ₀ ≠ 0 → σ₀ 0 s₀ ≠ 0 → σs.next 1 [(σ₀, s₀)] = PMF.pure (some σ) ∧
          σs.disclose 1 [(σ₀, s₀), (σ, s)] = PMF.pure {1} ∧
          ∀ s', s' ≠ s → σ 0 s' ≠ 0 → σs.disclose 1 [(σ₀, s₀), (σ, s')] = PMF.pure ∅) ∧
      (∀ h : Hist (Fin 2), OnPath p σs h → h.length = 2 → recvBelief ν p h 1 = 1 / 2) ∧
      (∀ h : Hist (Fin 2), OnPath p σs h → h.length = 1 → recvBelief ν p h 1 = 1 / 4) ∧
      (∀ h : Hist (Fin 2), (recvInfo p h).Nonempty → ¬ OnPath p σs h →
        ∀ θ, recvBelief ν p h θ = naiveBelief E h θ)) := by
  intro h
  obtain ⟨-, σs, α, ν, hpebe, -, hinit, -, -, -, hoff⟩ :=
    h env32 env32_us env32_br env32_π0_one p32 p32_zero p32_one
  exact e32_main hpebe hinit hoff
