-- Prove2me | solution 1 for SelectiveDisclosure.proposition_1_degenerate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:32:43.183631+00:00
-- url     : https://prove2.me/submissions/659304b1-40eb-43e8-99e5-8b2c2a0ceffa

import Mathlib
import Definitions.hex_40.hex_74.Def_SelectiveDisclosure_SenderStrategy
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief
import Definitions.hex_84.hex_84.Def_SelectiveDisclosure_IsProductOpen
import Theorems.hex_f6.hex_49.Thm_SelectiveDisclosure_lemma_2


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


/-! Perturbing beliefs toward strict receiver incentives (Assumption 1). -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- the convex combination `(1 - κ) π + κ π'` of two beliefs -/
noncomputable def mixB (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (π π' : Belief Θ) : Belief Θ :=
  ⟨fun θ => (1 - κ) * (π : Θ → ℝ) θ + κ * (π' : Θ → ℝ) θ,
   fun θ => add_nonneg (mul_nonneg (by linarith) (π.2.1 θ)) (mul_nonneg hκ0 (π'.2.1 θ)),
   by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    show (1 - κ) * ∑ i, π.1 i + κ * ∑ i, π'.1 i = 1
    rw [π.2.2, π'.2.2]; ring⟩

theorem mixB_apply (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (π π' : Belief Θ) (θ : Θ) :
    (mixB κ hκ0 hκ1 π π' : Θ → ℝ) θ = (1 - κ) * (π : Θ → ℝ) θ + κ * (π' : Θ → ℝ) θ := rfl

theorem recvPayoff_mixB (E : Environment Θ A) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (π π' : Belief Θ) (a : A) :
    E.recvPayoff (mixB κ hκ0 hκ1 π π' : Θ → ℝ) a =
      (1 - κ) * E.recvPayoff (π : Θ → ℝ) a + κ * E.recvPayoff (π' : Θ → ℝ) a := by
  unfold Environment.recvPayoff
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [mixB_apply]; ring

/-- mixing a belief where `a` is optimal with one where `a` is the unique best reply makes `a`
the unique best reply -/
theorem astar_mixB (E : Environment Θ A) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκ : 0 < κ)
    {π π' : Belief Θ} {a : A} (ha : a ∈ E.Astar (π : Θ → ℝ))
    (h' : E.Astar (π' : Θ → ℝ) = {a}) : E.Astar (mixB κ hκ0 hκ1 π π' : Θ → ℝ) = {a} := by
  have ha' : a ∈ E.Astar (π' : Θ → ℝ) := by rw [h']; rfl
  ext a'
  simp only [Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hne
    have hn : a' ∉ E.Astar (π' : Θ → ℝ) := by rw [h']; exact hne
    simp only [Environment.Astar, Set.mem_setOf_eq, not_forall, not_le] at hn
    obtain ⟨a'', h''⟩ := hn
    have h1 := ha' a''
    have h2 := ha a'
    have h3 := h a
    rw [recvPayoff_mixB, recvPayoff_mixB] at h3
    nlinarith
  · rintro rfl
    intro a''
    rw [recvPayoff_mixB, recvPayoff_mixB]
    have h1 := ha a''
    have h2 := ha' a''
    nlinarith

theorem dist_mixB_le (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (π π' : Belief Θ) :
    dist (mixB κ hκ0 hκ1 π π') π ≤ κ := by
  rw [Subtype.dist_eq]
  refine (dist_pi_le_iff hκ0).2 fun θ => ?_
  show dist ((1 - κ) * π.1 θ + κ * π'.1 θ) (π.1 θ) ≤ κ
  rw [Real.dist_eq]
  have e : (1 - κ) * π.1 θ + κ * π'.1 θ - π.1 θ = κ * (π'.1 θ - π.1 θ) := by ring
  rw [e, abs_mul, abs_of_nonneg hκ0]
  have h0 := π.2.1 θ
  have h0' := π'.2.1 θ
  have h1 : π.1 θ ≤ 1 := (Finset.single_le_sum (fun θ' _ => π.2.1 θ') (Finset.mem_univ θ)).trans_eq π.2.2
  have h1' : π'.1 θ ≤ 1 :=
    (Finset.single_le_sum (fun θ' _ => π'.2.1 θ') (Finset.mem_univ θ)).trans_eq π'.2.2
  have : |π'.1 θ - π.1 θ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith

theorem exists_prior_lb (E : Environment Θ A) : ∃ ℓ > 0, ℓ ≤ 1 ∧ ∀ θ, ℓ ≤ E.π0 θ := by
  obtain ⟨θ0, -⟩ := E.prior.support_nonempty
  obtain ⟨θm, -, hm⟩ := Finset.exists_min_image Finset.univ E.π0 ⟨θ0, Finset.mem_univ _⟩
  refine ⟨E.π0 θm, ENNReal.toReal_pos (E.prior_pos θm) (PMF.apply_ne_top _ _), ?_,
    fun θ => hm θ (Finset.mem_univ _)⟩
  have := (prior_simplex E)
  exact (Finset.single_le_sum (fun θ _ => this.1 θ) (Finset.mem_univ θm)).trans_eq this.2

theorem pmf_sum_fintype {Z : Type*} [Fintype Z] (q : PMF Z) : ∑ z, q z = 1 := by
  rw [← tsum_fintype (L := .unconditional _)]; exact q.tsum_coe

end Infra

end SelectiveDisclosure


/-! Lemma 3: perturbing the optimal experiment to make every receiver reply strict. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- weights `η` on the compensating belief and `(1-η) q_a` on the perturbed support points -/
noncomputable def optW (η : ℝ) (q : PMF A) : Option A → ENNReal
  | none => ENNReal.ofReal η
  | some a => ENNReal.ofReal ((1 - η) * (q a).toReal)

theorem sum_optW_some {η : ℝ} (h1 : η ≤ 1) (q : PMF A) :
    ∑ a, optW η q (some a) = ENNReal.ofReal (1 - η) := by
  simp only [optW]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (by linarith) ENNReal.toReal_nonneg),
    ← Finset.mul_sum, pmf_fintype_sum_toReal, mul_one]

theorem sum_optW {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (q : PMF A) : ∑ x, optW η q x = 1 := by
  rw [Fintype.sum_option, sum_optW_some h1]
  show ENNReal.ofReal η + _ = 1
  rw [← ENNReal.ofReal_add h0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

noncomputable def qOpt {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (q : PMF A) : PMF (Option A) :=
  PMF.ofFintype (optW η q) (sum_optW h0 h1 q)

theorem induces_ofPMF_iff (p : PMF (Belief Θ)) (π : Belief Θ) : Induces (ofPMF p) π ↔ p π ≠ 0 := by
  unfold Induces ofPMF
  simp only [ProbabilityMeasure.coe_mk]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton π)]

theorem lemma_3_main [Nonempty A]
    (E : Environment Θ A) (hA1 : E.Assumption1)
    (σstar : ProbabilityMeasure (Belief Θ)) (hA2 : E.IsUniqueOptimal σstar)
    (astar : Belief Θ → A) (hastar : ∀ π : Belief Θ, E.IsSenderPreferred (π : Θ → ℝ) (astar π))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ σε : ProbabilityMeasure (Belief Θ), E.BayesPlausible σε ∧
      ∃ πε : Belief Θ → Belief Θ,
        (∀ π : Belief Θ, Induces σstar π →
          dist (πε π) π < ε ∧ Induces σε (πε π) ∧ E.Astar (πε π : Θ → ℝ) = {astar π}) ∧
        1 - ε < ((σε : Measure (Belief Θ)) (πε '' {π | Induces σstar π})).toReal := by
  classical
  obtain ⟨q, b, hqb, hσ⟩ := unique_optimal_finite E hA2
  have hbp := hA2.1.1
  have hbpq : ∀ θ, ∑ a, (q a).toReal * (b a : Θ → ℝ) θ = E.π0 θ := by
    intro θ
    have h := hbp θ
    rw [hσ] at h
    unfold ofPMF at h
    simp only [ProbabilityMeasure.coe_mk] at h
    rw [integral_pmf _ ⟨1, fun π => coord_abs_le π θ⟩,
      expect_map _ _ ⟨1, fun π => coord_abs_le π θ⟩, expect_fintype] at h
    exact h
  have hsupp : ∀ a, q a ≠ 0 → Induces σstar (b a) := by
    intro a ha
    rw [hσ, induces_ofPMF_iff]
    exact (PMF.mem_support_iff _ _).1 ((PMF.mem_support_map_iff _ _ _).2 ⟨a, ha, rfl⟩)
  have hpB : ∀ π : Belief Θ, ∃ π' : Belief Θ, E.Astar (π' : Θ → ℝ) = {astar π} := fun π => by
    obtain ⟨π', hπ', -, h⟩ := hA1 (astar π) π π.2 (hastar π).1
    exact ⟨⟨π', hπ'⟩, h⟩
  choose pB hpB using hpB
  obtain ⟨ℓ, hℓ0, hℓ1, hℓ⟩ := exists_prior_lb E
  obtain ⟨η, hη0, hη1, hηε, hηeq⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ η < ε ∧ η = η :=
    ⟨min (ε / 2) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _,
      lt_of_le_of_lt (min_le_left _ _) (by linarith), rfl⟩
  obtain ⟨κ, hκ, hκ0⟩ : ∃ κ : ℝ, κ = ℓ * η ∧ 0 < κ := ⟨ℓ * η, rfl, mul_pos hℓ0 hη0⟩
  have hκ1 : κ ≤ 1 := by rw [hκ]; nlinarith
  have hκη : κ ≤ η := by rw [hκ]; nlinarith
  let πε : Belief Θ → Belief Θ := fun π => mixB κ hκ0.le hκ1 π (pB π)
  let ρ : Θ → ℝ := fun θ => ∑ a, (q a).toReal * (pB (b a) : Θ → ℝ) θ
  let S : Θ → ℝ := fun θ => ∑ a, (q a).toReal * (πε (b a) : Θ → ℝ) θ
  have hS : ∀ θ, S θ = (1 - κ) * E.π0 θ + κ * ρ θ := by
    intro θ
    simp only [S, ρ, πε, mixB_apply]
    rw [← hbpq θ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hρ0 : ∀ θ, 0 ≤ ρ θ := fun θ =>
    Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg ((pB (b a)).2.1 θ)
  have hρ1 : ∀ θ, ρ θ ≤ 1 := by
    intro θ
    calc ρ θ ≤ ∑ a, (q a).toReal * 1 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            ((Finset.single_le_sum (fun θ' _ => (pB (b a)).2.1 θ') (Finset.mem_univ θ)).trans_eq
              (pB (b a)).2.2) ENNReal.toReal_nonneg
      _ = 1 := by simp_rw [mul_one]; exact pmf_fintype_sum_toReal q
  have hρs : ∑ θ, ρ θ = 1 := by
    simp only [ρ]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ a, ∑ θ, (pB (b a) : Θ → ℝ) θ = 1 := fun a => (pB (b a)).2.2
    simp_rw [this, mul_one]
    exact pmf_fintype_sum_toReal q
  have hπ0s : ∑ θ, E.π0 θ = 1 := (prior_simplex E).2
  let νf : Θ → ℝ := fun θ => (E.π0 θ - (1 - η) * S θ) / η
  have hν0 : ∀ θ, 0 ≤ νf θ := by
    intro θ
    refine div_nonneg ?_ hη0.le
    rw [hS]
    have h1 : η * ℓ ≤ η * E.π0 θ := mul_le_mul_of_nonneg_left (hℓ θ) hη0.le
    have h2 : (1 - η) * κ * ρ θ ≤ κ := by
      have : (1 - η) * ρ θ ≤ 1 := by nlinarith [hρ0 θ, hρ1 θ]
      nlinarith
    have h3 : 0 ≤ κ * (1 - η) * E.π0 θ :=
      mul_nonneg (mul_nonneg hκ0.le (by linarith)) (le_trans hℓ0.le (hℓ θ))
    rw [hκ] at h2 h3 ⊢
    nlinarith
  have hνs : ∑ θ, νf θ = 1 := by
    simp only [νf]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hS]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hπ0s, hρs]
    field_simp
    ring
  let ν : Belief Θ := ⟨νf, hν0, hνs⟩
  let g : Option A → Belief Θ := fun x => x.elim ν (fun a => πε (b a))
  let qO := qOpt hη0.le (by linarith) q
  have hqO_some : ∀ a, qO (some a) = ENNReal.ofReal ((1 - η) * (q a).toReal) := fun a => rfl
  have hqO_none : qO none = ENNReal.ofReal η := rfl
  refine ⟨ofPMF (qO.map g), ?_, πε, fun π hπ => ?_, ?_⟩
  · refine bayesPlausible_ofPMF E _ fun θ => ?_
    rw [expect_map _ _ ⟨1, fun π => coord_abs_le π θ⟩, expect_fintype, Fintype.sum_option]
    simp only [Function.comp, hqO_none, hqO_some]
    rw [ENNReal.toReal_ofReal hη0.le]
    have hsum : ∑ a, (ENNReal.ofReal ((1 - η) * (q a).toReal)).toReal * (g (some a) : Θ → ℝ) θ =
        (1 - η) * S θ := by
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith) ENNReal.toReal_nonneg)]
      simp only [g, Option.elim]
      ring
    rw [hsum]
    show η * νf θ + (1 - η) * S θ = E.π0 θ
    simp only [νf]
    field_simp
    ring
  · obtain ⟨a, ha, rfl⟩ : ∃ a, q a ≠ 0 ∧ b a = π := by
      rw [hσ, induces_ofPMF_iff] at hπ
      obtain ⟨a, ha, h⟩ := (PMF.mem_support_map_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 hπ)
      exact ⟨a, (PMF.mem_support_iff _ _).1 ha, h⟩
    refine ⟨lt_of_le_of_lt ((dist_mixB_le _ _ _ _ _).trans hκη) hηε, ?_, ?_⟩
    · rw [induces_ofPMF_iff]
      refine (PMF.mem_support_iff _ _).1 ((PMF.mem_support_map_iff _ _ _).2 ⟨some a, ?_, rfl⟩)
      rw [PMF.mem_support_iff, hqO_some, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos (by linarith) (ENNReal.toReal_pos ha (PMF.apply_ne_top _ _))
    · exact astar_mixB E hκ0.le hκ1 hκ0 (hastar (b a)).1 (hpB (b a))
  · have hlow : ENNReal.ofReal (1 - η) ≤
        ((ofPMF (qO.map g) : ProbabilityMeasure (Belief Θ)) : Measure (Belief Θ))
          (πε '' {π | Induces σstar π}) := by
      unfold ofPMF
      simp only [ProbabilityMeasure.coe_mk]
      refine le_trans ?_ (PMF.toOuterMeasure_apply_le_toMeasure_apply _ _)
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype, Fintype.sum_option,
        ← sum_optW_some (η := η) (by linarith) q]
      refine le_add_left (Finset.sum_le_sum fun a _ => ?_)
      by_cases ha : q a = 0
      · show ENNReal.ofReal ((1 - η) * (q a).toReal) ≤ _
        rw [ha, ENNReal.toReal_zero, mul_zero, ENNReal.ofReal_zero]
        exact zero_le
      · rw [Set.indicator_of_mem]
        · rfl
        · exact ⟨b a, hsupp a ha, rfl⟩
    have hfin := measure_ne_top
      ((ofPMF (qO.map g) : ProbabilityMeasure (Belief Θ)) : Measure (Belief Θ))
      (πε '' {π | Induces σstar π})
    have := ENNReal.toReal_mono hfin hlow
    rw [ENNReal.toReal_ofReal (by linarith)] at this
    linarith

end Infra

end SelectiveDisclosure


/-! A finitely supported, Bayes-plausible approximation of `σ*` with strict receiver replies. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem approx_strict [Nonempty A]
    (E : Environment Θ A) (hA1 : E.Assumption1)
    (σstar : ProbabilityMeasure (Belief Θ)) (hA2 : E.IsUniqueOptimal σstar)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ (Q : PMF (Option A)) (g : Option A → Belief Θ) (w : Option A → ℝ),
      (∀ θ, ∑ x, (Q x).toReal * (g x : Θ → ℝ) θ = E.π0 θ) ∧
      (∀ x, Q x ≠ 0 → ∀ a ∈ E.Astar (g x : Θ → ℝ), w x ≤ E.us a) ∧
      (1 - η) * E.Vbar - η * ∑ a, |E.us a| ≤ ∑ x, (Q x).toReal * w x := by
  classical
  obtain ⟨q, b, hqb, hσ⟩ := unique_optimal_finite E hA2
  have hbp := hA2.1.1
  have hbpq : ∀ θ, ∑ a, (q a).toReal * (b a : Θ → ℝ) θ = E.π0 θ := by
    intro θ
    have h := hbp θ
    rw [hσ] at h
    unfold ofPMF at h
    simp only [ProbabilityMeasure.coe_mk] at h
    rw [integral_pmf _ ⟨1, fun π => coord_abs_le π θ⟩,
      expect_map _ _ ⟨1, fun π => coord_abs_le π θ⟩, expect_fintype] at h
    exact h
  have hval : ∑ a, (q a).toReal * E.uBar (b a : Θ → ℝ) = E.Vbar := by
    have h := hA2.1.2
    rw [hσ, expUBar_ofPMF, expect_map _ _ ⟨_, fun π => abs_uBar_le E _⟩, expect_fintype] at h
    exact h
  have hpref : ∀ π : Belief Θ, ∃ a ∈ E.Astar (π : Θ → ℝ), E.us a = E.uBar (π : Θ → ℝ) :=
    fun π => uBar_mem E _
  choose astar hastarA hastarU using hpref
  have hpB : ∀ π : Belief Θ, ∃ π' : Belief Θ, E.Astar (π' : Θ → ℝ) = {astar π} := fun π => by
    obtain ⟨π', hπ', -, h⟩ := hA1 (astar π) π π.2 (hastarA π)
    exact ⟨⟨π', hπ'⟩, h⟩
  choose pB hpB using hpB
  obtain ⟨ℓ, hℓ0, hℓ1, hℓ⟩ := exists_prior_lb E
  obtain ⟨κ, hκ, hκ0⟩ : ∃ κ : ℝ, κ = ℓ * η ∧ 0 < κ := ⟨ℓ * η, rfl, mul_pos hℓ0 hη0⟩
  have hκ1 : κ ≤ 1 := by rw [hκ]; nlinarith
  let πε : Belief Θ → Belief Θ := fun π => mixB κ hκ0.le hκ1 π (pB π)
  let ρ : Θ → ℝ := fun θ => ∑ a, (q a).toReal * (pB (b a) : Θ → ℝ) θ
  let S : Θ → ℝ := fun θ => ∑ a, (q a).toReal * (πε (b a) : Θ → ℝ) θ
  have hS : ∀ θ, S θ = (1 - κ) * E.π0 θ + κ * ρ θ := by
    intro θ
    simp only [S, ρ, πε, mixB_apply]
    rw [← hbpq θ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hρ0 : ∀ θ, 0 ≤ ρ θ := fun θ =>
    Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg ((pB (b a)).2.1 θ)
  have hρ1 : ∀ θ, ρ θ ≤ 1 := by
    intro θ
    calc ρ θ ≤ ∑ a, (q a).toReal * 1 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            ((Finset.single_le_sum (fun θ' _ => (pB (b a)).2.1 θ') (Finset.mem_univ θ)).trans_eq
              (pB (b a)).2.2) ENNReal.toReal_nonneg
      _ = 1 := by simp_rw [mul_one]; exact pmf_fintype_sum_toReal q
  have hρs : ∑ θ, ρ θ = 1 := by
    simp only [ρ]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ a, ∑ θ, (pB (b a) : Θ → ℝ) θ = 1 := fun a => (pB (b a)).2.2
    simp_rw [this, mul_one]
    exact pmf_fintype_sum_toReal q
  have hπ0s : ∑ θ, E.π0 θ = 1 := (prior_simplex E).2
  let νf : Θ → ℝ := fun θ => (E.π0 θ - (1 - η) * S θ) / η
  have hν0 : ∀ θ, 0 ≤ νf θ := by
    intro θ
    refine div_nonneg ?_ hη0.le
    rw [hS]
    have h1 : η * ℓ ≤ η * E.π0 θ := mul_le_mul_of_nonneg_left (hℓ θ) hη0.le
    have h2 : (1 - η) * κ * ρ θ ≤ κ := by
      have : (1 - η) * ρ θ ≤ 1 := by nlinarith [hρ0 θ, hρ1 θ]
      nlinarith
    have h3 : 0 ≤ κ * (1 - η) * E.π0 θ :=
      mul_nonneg (mul_nonneg hκ0.le (by linarith)) (le_trans hℓ0.le (hℓ θ))
    rw [hκ] at h2 h3 ⊢
    nlinarith
  have hνs : ∑ θ, νf θ = 1 := by
    simp only [νf]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hS]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hπ0s, hρs]
    field_simp
    ring
  let ν : Belief Θ := ⟨νf, hν0, hνs⟩
  let g : Option A → Belief Θ := fun x => x.elim ν (fun a => πε (b a))
  let qO := qOpt hη0.le (by linarith) q
  have hqO_some : ∀ a, qO (some a) = ENNReal.ofReal ((1 - η) * (q a).toReal) := fun a => rfl
  have hqO_none : qO none = ENNReal.ofReal η := rfl
  let w : Option A → ℝ := fun x => x.elim (-∑ a, |E.us a|) (fun a => E.uBar (b a : Θ → ℝ))
  refine ⟨qO, g, w, fun θ => ?_, fun x hx a ha => ?_, ?_⟩
  · rw [Fintype.sum_option, hqO_none, ENNReal.toReal_ofReal hη0.le]
    have hsum : ∑ a, (qO (some a)).toReal * (g (some a) : Θ → ℝ) θ = (1 - η) * S θ := by
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hqO_some, ENNReal.toReal_ofReal (mul_nonneg (by linarith) ENNReal.toReal_nonneg)]
      simp only [g, Option.elim]
      ring
    rw [hsum]
    show η * νf θ + (1 - η) * S θ = E.π0 θ
    simp only [νf]
    field_simp
    ring
  · cases x with
    | none =>
      show -∑ a, |E.us a| ≤ E.us a
      have := Finset.single_le_sum (fun a' _ => abs_nonneg (E.us a')) (Finset.mem_univ a)
      linarith [neg_abs_le (E.us a)]
    | some a0 =>
      have hA : E.Astar (g (some a0) : Θ → ℝ) = {astar (b a0)} :=
        astar_mixB E hκ0.le hκ1 hκ0 (hastarA (b a0)) (hpB (b a0))
      rw [hA] at ha
      rw [Set.mem_singleton_iff.1 ha, hastarU]
      exact le_refl _
  · rw [Fintype.sum_option, hqO_none, ENNReal.toReal_ofReal hη0.le]
    have hsum : ∑ a, (qO (some a)).toReal * w (some a) = (1 - η) * E.Vbar := by
      rw [← hval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hqO_some, ENNReal.toReal_ofReal (mul_nonneg (by linarith) ENNReal.toReal_nonneg)]
      simp only [w, Option.elim]
      ring
    rw [hsum]
    show _ ≤ η * (-∑ a, |E.us a|) + _
    linarith

end Infra

end SelectiveDisclosure


/-! Proposition 1, degenerate type distributions: every PEBE payoff is at least `V̄(π₀)`. -/

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- an injective coding of `Option A` into outcomes -/
noncomputable def encO : Option A → ℕ
  | none => 0
  | some a => (Fintype.equivFin A a : ℕ) + 1

theorem encO_inj : Function.Injective (encO (A := A)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [encO]
  exact (Fintype.equivFin A).injective (Fin.ext h)

theorem map_apply_inj {X Y : Type*} {f : X → Y} (hf : Function.Injective f) (q : PMF X) (x : X) :
    (q.map f) (f x) = q x := by
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro y hy
    rw [if_neg (hf.ne hy).symm]

theorem disclosed_all (hs : Hist Θ) (D : Finset ℕ) (hD : Finset.Icc 1 (hs.length - 1) ⊆ D) :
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

theorem sum_belief (π : Belief Θ) : ∑ θ, (π : Θ → ℝ) θ = 1 := π.2.2

/-- the uninformative experiment -/
noncomputable def dummyE : Experiment Θ := fun _ => PMF.pure 0

theorem π0_pos (E : Environment Θ A) (θ : Θ) : 0 < E.π0 θ :=
  ENNReal.toReal_pos (E.prior_pos θ) (PMF.apply_ne_top _ _)

/-- the likelihoods `σ(x | θ) = Q(x) g_x(θ) / π₀(θ)` -/
noncomputable def realW (E : Environment Θ A) (Q : PMF (Option A)) (g : Option A → Belief Θ)
    (θ : Θ) (x : Option A) : ENNReal :=
  ENNReal.ofReal ((Q x).toReal * (g x : Θ → ℝ) θ / E.π0 θ)

theorem realW_nonneg (E : Environment Θ A) (Q : PMF (Option A)) (g : Option A → Belief Θ)
    (θ : Θ) (x : Option A) : 0 ≤ (Q x).toReal * (g x : Θ → ℝ) θ / E.π0 θ :=
  div_nonneg (mul_nonneg ENNReal.toReal_nonneg ((g x).2.1 θ)) (π0_pos E θ).le

theorem sum_realW (E : Environment Θ A) (Q : PMF (Option A)) (g : Option A → Belief Θ)
    (hBP : ∀ θ, ∑ x, (Q x).toReal * (g x : Θ → ℝ) θ = E.π0 θ) (θ : Θ) :
    ∑ x, realW E Q g θ x = 1 := by
  simp only [realW]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => realW_nonneg E Q g θ x), ← Finset.sum_div,
    hBP θ, div_self (π0_pos E θ).ne', ENNReal.ofReal_one]

/-- the experiment realizing the distribution of posteriors `Σ_x Q(x) δ_{g_x}` -/
noncomputable def realE (E : Environment Θ A) (Q : PMF (Option A)) (g : Option A → Belief Θ)
    (hBP : ∀ θ, ∑ x, (Q x).toReal * (g x : Θ → ℝ) θ = E.π0 θ) : Experiment Θ :=
  fun θ => (PMF.ofFintype (realW E Q g θ) (sum_realW E Q g hBP θ)).map encO

theorem realE_apply (E : Environment Θ A) (Q : PMF (Option A)) (g : Option A → Belief Θ)
    (hBP : ∀ θ, ∑ x, (Q x).toReal * (g x : Θ → ℝ) θ = E.π0 θ) (θ : Θ) (x : Option A) :
    (realE E Q g hBP θ (encO x)).toReal = (Q x).toReal * (g x : Θ → ℝ) θ / E.π0 θ := by
  unfold realE
  rw [map_apply_inj encO_inj, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (realW_nonneg E Q g θ x)

/-- the deviation: run `σE`, then `n` uninformative experiments, then disclose everything -/
noncomputable def devS (σE : Experiment Θ) (n : ℕ) : SenderStrategy Θ where
  init := PMF.pure σE
  next := fun _ _ => PMF.pure (some dummyE)
  disclose := fun _ _ => PMF.pure (Finset.Icc 1 n)

theorem addRun_devS (σE : Experiment Θ) (n : ℕ) (θ : Θ) (t m : ℕ) (h : Hist Θ) :
    (devS σE n).addRun θ t m h = PMF.pure (h ++ List.replicate m (dummyE, 0)) := by
  induction m generalizing h with
  | zero => simp [SenderStrategy.addRun]
  | succ m ih =>
    rw [SenderStrategy.addRun, show (devS σE n).next t h = PMF.pure (some dummyE) from rfl,
      PMF.pure_bind]
    dsimp only
    rw [show (dummyE : Experiment Θ) θ = PMF.pure 0 from rfl, PMF.pure_bind, ih]
    congr 1
    rw [List.replicate_succ, List.append_assoc, List.singleton_append]

/-- the full history after outcome `s` of `σE` -/
noncomputable def histD (σE : Experiment Θ) (n : ℕ) (s : ℕ) : Hist Θ := (σE, s) :: List.replicate n (dummyE, 0)

theorem recvLaw_devS (σE : Experiment Θ) (n : ℕ) (θ : Θ) :
    (devS σE n).recvLaw θ n = (σE θ).map (histD σE n) := by
  unfold SenderStrategy.recvLaw SenderStrategy.contExp SenderStrategy.contDisc
  rw [show (devS σE n).init = PMF.pure σE from rfl, PMF.pure_bind, ← PMF.bind_pure_comp]
  congr 1
  funext s
  rw [addRun_devS, PMF.pure_bind, show (devS σE n).disclose n _ = PMF.pure (Finset.Icc 1 n) from rfl,
    PMF.pure_map]
  simp only [List.length_singleton, Function.comp]
  congr 1
  rw [disclosed_all]
  · rfl
  · simp

theorem senderPayoff_devS (E : Environment Θ A) (σE : Experiment Θ) (n : ℕ)
    (α : ReceiverStrategy Θ A) :
    senderPayoff E (PMF.pure n) (devS σE n) α =
      ∑ θ, E.π0 θ * expect (σE θ) (fun s => recvValue E α (histD σE n s)) := by
  unfold senderPayoff
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [tsum_eq_single n]
  · rw [PMF.pure_apply, if_pos rfl, ENNReal.toReal_one, one_mul, recvLaw_devS,
      expect_map _ _ (bdd_recvValue E α)]
    rfl
  · intro t ht
    rw [PMF.pure_apply, if_neg ht, ENNReal.toReal_zero, zero_mul]

theorem payoff_realE (E : Environment Θ A) (Q : PMF (Option A)) (g : Option A → Belief Θ)
    (hBP : ∀ θ, ∑ x, (Q x).toReal * (g x : Θ → ℝ) θ = E.π0 θ) (n : ℕ)
    (α : ReceiverStrategy Θ A) :
    senderPayoff E (PMF.pure n) (devS (realE E Q g hBP) n) α =
      ∑ x, (Q x).toReal * recvValue E α (histD (realE E Q g hBP) n (encO x)) := by
  rw [senderPayoff_devS]
  have h1 : ∀ θ, expect (realE E Q g hBP θ) (fun s => recvValue E α (histD (realE E Q g hBP) n s)) =
      ∑ x, ((Q x).toReal * (g x : Θ → ℝ) θ / E.π0 θ) *
        recvValue E α (histD (realE E Q g hBP) n (encO x)) := by
    intro θ
    unfold realE
    rw [expect_map _ _ ⟨_, fun s => abs_recvValue_le E α _⟩, expect_fintype]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [PMF.ofFintype_apply, realW, ENNReal.toReal_ofReal (realW_nonneg E Q g θ x)]
    rfl
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ∀ θ, E.π0 θ * ((Q x).toReal * (g x : Θ → ℝ) θ / E.π0 θ *
      recvValue E α (histD (realE E Q g hBP) n (encO x))) =
      (Q x).toReal * recvValue E α (histD (realE E Q g hBP) n (encO x)) * (g x : Θ → ℝ) θ := by
    intro θ
    field_simp [(π0_pos E θ).ne']
  rw [Finset.sum_congr rfl fun θ _ => this θ, ← Finset.mul_sum, sum_belief, mul_one]

theorem naiveBelief_histD (E : Environment Θ A) (Q : PMF (Option A)) (g : Option A → Belief Θ)
    (hBP : ∀ θ, ∑ x, (Q x).toReal * (g x : Θ → ℝ) θ = E.π0 θ) (n : ℕ) (x : Option A)
    (hx : Q x ≠ 0) (θ : Θ) :
    naiveBelief E (histD (realE E Q g hBP) n (encO x)) θ = (g x : Θ → ℝ) θ := by
  have hlik : ∀ θ, naiveLik E (histD (realE E Q g hBP) n (encO x)) θ =
      (Q x).toReal * (g x : Θ → ℝ) θ := by
    intro θ
    unfold naiveLik histD
    simp only [List.map_cons, List.map_replicate, List.prod_cons, List.prod_replicate, dummyE,
      PMF.pure_apply, if_true, ENNReal.toReal_one, one_pow, mul_one]
    rw [realE_apply]
    field_simp [(π0_pos E θ).ne']
  have hQ : 0 < (Q x).toReal := ENNReal.toReal_pos hx (PMF.apply_ne_top _ _)
  unfold naiveBelief
  rw [Finset.sum_congr rfl fun θ _ => hlik θ, hlik θ, ← Finset.mul_sum, sum_belief, mul_one]
  field_simp

theorem recvInfo_histD (E : Environment Θ A) (Q : PMF (Option A)) (g : Option A → Belief Θ)
    (hBP : ∀ θ, ∑ x, (Q x).toReal * (g x : Θ → ℝ) θ = E.π0 θ) (n : ℕ) (x : Option A)
    (hx : Q x ≠ 0) : (recvInfo (PMF.pure n) (histD (realE E Q g hBP) n (encO x))).Nonempty := by
  obtain ⟨θ, hθ⟩ : ∃ θ, 0 < (g x : Θ → ℝ) θ := by
    by_contra hc
    push_neg at hc
    have : ∑ θ, (g x : Θ → ℝ) θ ≤ 0 := Finset.sum_nonpos fun θ _ => hc θ
    rw [sum_belief] at this
    norm_num at this
  have hQ : 0 < (Q x).toReal := ENNReal.toReal_pos hx (PMF.apply_ne_top _ _)
  refine ⟨⟨θ, n, histD (realE E Q g hBP) n (encO x), Finset.Icc 1 n⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · simp [histD]
  · simp [histD]
  · intro y hy
    simp only [histD, List.mem_cons, List.mem_replicate] at hy
    rcases hy with rfl | ⟨-, rfl⟩
    · intro h0
      have := realE_apply E Q g hBP θ x
      rw [h0, ENNReal.toReal_zero] at this
      have : 0 < (Q x).toReal * (g x : Θ → ℝ) θ / E.π0 θ :=
        div_pos (mul_pos hQ hθ) (π0_pos E θ)
      linarith
    · simp [dummyE]
  · simp [histD]
  · show disclosed _ _ = _
    rw [disclosed_all]
    simp [histD]

theorem prop1_degenerate_main [Nonempty A] (E : Environment Θ A) (hA1 : E.Assumption1)
    (hA2 : E.Assumption2) :
    ∀ p : PMF ℕ, IsDegenerate p → ∀ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A)
      (ν : ConditionalLaw (Play Θ)), IsPEBE E p σs α ν → E.Vbar ≤ senderPayoff E p σs α := by
  classical
  intro p ⟨n, hn⟩ σs α ν hpebe
  subst hn
  obtain ⟨σstar, hopt, huniq⟩ := hA2
  have hU : E.IsUniqueOptimal σstar := ⟨hopt, fun σ' h' => huniq σ' h'⟩
  set M := ∑ a, |E.us a|
  have key : ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
      (1 - η) * E.Vbar - η * M ≤ senderPayoff E (PMF.pure n) σs α := by
    intro η hη0 hη1
    obtain ⟨Q, g, w, hBP, hw, hsum⟩ := approx_strict E hA1 σstar hU η hη0 hη1
    refine hsum.trans (le_trans ?_ (hpebe.2.2.2.1 (devS (realE E Q g hBP) n)))
    rw [payoff_realE]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : Q x = 0
    · simp [hx]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    set h := histD (realE E Q g hBP) n (encO x)
    have hh := recvInfo_histD E Q g hBP n x hx
    have hbel : ∀ θ, recvBelief ν (PMF.pure n) h θ = (g x : Θ → ℝ) θ := by
      intro θ
      rw [(lemma_2 E hA1 ⟨σstar, hopt, huniq⟩ (PMF.pure n) σs α ν hpebe h hh).2.2 n (by simp)
        (fun t ht => by
          by_contra hc
          exact ht (by rw [PMF.pure_apply, if_neg (by omega)]))
        (by simp [h, histD]) θ]
      exact naiveBelief_histD E Q g hBP n x hx θ
    have hbel' : recvBelief ν (PMF.pure n) h = (g x : Θ → ℝ) := funext hbel
    unfold recvValue
    calc w x = ∑ a, (α h a).toReal * w x := by rw [← Finset.sum_mul, pmf_fintype_sum_toReal, one_mul]
      _ ≤ ∑ a, (α h a).toReal * E.us a := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : α h a = 0
        · simp [ha]
        · have := hpebe.2.2.1 h hh a ha
          rw [hbel'] at this
          exact mul_le_mul_of_nonneg_left (hw x hx a this) ENNReal.toReal_nonneg
  by_contra hlt
  push_neg at hlt
  set P := senderPayoff E (PMF.pure n) σs α
  set C := |E.Vbar| + M
  have hC : 0 ≤ C := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun a _ => abs_nonneg _)
  set d := E.Vbar - P
  have hd : 0 < d := by simp only [d]; linarith
  set η := min (1 / 2) (d / (2 * (C + 1)))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hd (by linarith))
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η ≤ d / (2 * (C + 1)) := min_le_right _ _
  have h1 := key η hη0 hη1
  have h2 : η * (C + 1) ≤ d / 2 := by
    calc η * (C + 1) ≤ d / (2 * (C + 1)) * (C + 1) := mul_le_mul_of_nonneg_right hη2 (by linarith)
      _ = d / 2 := by field_simp
  have h3 : η * (E.Vbar + M) ≤ η * C := by
    refine mul_le_mul_of_nonneg_left ?_ hη0.le
    simp only [C]; linarith [le_abs_self E.Vbar]
  nlinarith

end Infra

end SelectiveDisclosure

open SelectiveDisclosure SelectiveDisclosure.Infra in
theorem solution {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    [Nonempty A] (E : Environment Θ A) (hA1 : E.Assumption1) (hA2 : E.Assumption2) :
    ∀ p : PMF ℕ, IsDegenerate p → ∀ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A)
      (ν : ConditionalLaw (Play Θ)), IsPEBE E p σs α ν → E.Vbar ≤ senderPayoff E p σs α :=
  prop1_degenerate_main E hA1 hA2
