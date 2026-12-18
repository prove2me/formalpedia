-- Prove2me | solution 1 for SelectiveDisclosure.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:30:47.502805+00:00
-- url     : https://prove2.me/submissions/a41ac6ca-457f-42be-8449-bce983ead150

import Mathlib
import Definitions.hex_40.hex_74.Def_SelectiveDisclosure_SenderStrategy
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief
import Definitions.hex_84.hex_84.Def_SelectiveDisclosure_IsProductOpen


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


/-! Lemma 1: assembling the imitation chain with Lemma 4. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false

open MeasureTheory

namespace SelectiveDisclosure

namespace Infra

open Play

attribute [local instance] measPlay

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

variable {E : Environment Θ A} {p : PMF ℕ} {σs : SenderStrategy Θ} {α : ReceiverStrategy Θ A}
  {ν : ConditionalLaw (Play Θ)}

/-- Bayes rule in expectation form -/
theorem expect_post_mul (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (θ : Θ) {f : Hist Θ → ℝ}
    (hf : Bdd f) :
    expect (recvMarg E p σs) (fun h => (post E hν h : Θ → ℝ) θ * f h) =
      E.π0 θ * expect p (fun t => expect (σs.recvLaw θ t) f) := by
  rw [← expect_bind _ _ hf]
  unfold expect
  rw [← tsum_mul_left]
  refine tsum_congr fun h => ?_
  rw [← mul_assoc, mul_comm ((recvMarg E p σs h).toReal), post_mul_marg hν hind h θ,
    PMF.bind_apply, ENNReal.toReal_mul]
  unfold Environment.π0
  ring

/-- the equilibrium distribution of posteriors -/
noncomputable def eqDist (E : Environment Θ A) (hν : IsCPS p ν) (σs : SenderStrategy Θ) :
    ProbabilityMeasure (Belief Θ) :=
  ofPMF ((recvMarg E p σs).map (post E hν))

theorem bayesPlausible_eqDist (hν : IsCPS p ν) (hind : IsInduced E p σs ν) :
    E.BayesPlausible (eqDist E hν σs) := by
  refine bayesPlausible_ofPMF E _ fun θ => ?_
  rw [expect_map _ _ ⟨1, fun π => belief_coord_le π θ⟩]
  exact bayesPlausible_post hν hind θ

theorem payoff_le_expUBar [Nonempty A] (hpebe : IsPEBE E p σs α ν) :
    senderPayoff E p σs α ≤ E.expUBar (eqDist E hpebe.1 σs) := by
  have hν := hpebe.1
  have hind := hpebe.2.1
  have hrecv := hpebe.2.2.1
  set M := recvMarg E p σs
  have hbu : Bdd fun π : Belief Θ => E.uBar (π : Θ → ℝ) := ⟨_, fun π => abs_uBar_le E _⟩
  calc senderPayoff E p σs α = expect M (recvValue E α) := senderPayoff_eq E p σs α
    _ ≤ expect M (fun h => E.uBar (post E hν h : Θ → ℝ)) := by
        refine expect_mono M (bdd_recvValue E α) ⟨_, fun h => abs_uBar_le E _⟩ fun h hh => ?_
        have hR := recvInfo_nonempty_of_marg hν hind hh
        rw [post_eq hν hR]
        exact recvValue_le_uBar E α h _ (hrecv h hR)
    _ = expect (M.map (post E hν)) (fun π => E.uBar (π : Θ → ℝ)) := (expect_map M _ hbu).symm
    _ = E.expUBar (eqDist E hν σs) := (expUBar_ofPMF E _).symm

/-- `σ̃^θ[B] = Σ_t p(t) Pr_t(posterior ∈ B | θ)` -/
theorem condOnState_eqDist (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (θ : Θ)
    {B : Set (Belief Θ)} (hB : MeasurableSet B) :
    E.condOnState (eqDist E hν σs) θ B = expect p (fun t => hitProb hν E σs B θ t) := by
  have hπ0 := pi0_pos E θ
  unfold Environment.condOnState eqDist ofPMF
  simp only [ProbabilityMeasure.coe_mk]
  rw [← integral_indicator hB]
  have hbd : Bdd (B.indicator fun π : Belief Θ => (π : Θ → ℝ) θ / E.π0 θ) :=
    ⟨1 / E.π0 θ, fun π => by
      by_cases hb : π ∈ B
      · rw [Set.indicator_of_mem hb, abs_div, abs_of_pos hπ0]
        exact div_le_div_of_nonneg_right (belief_coord_le π θ) hπ0.le
      · rw [Set.indicator_of_notMem hb, abs_zero]; positivity⟩
  rw [integral_pmf _ hbd, expect_map _ _ hbd]
  have : (B.indicator (fun π : Belief Θ => (π : Θ → ℝ) θ / E.π0 θ)) ∘ (post E hν) =
      fun h => (post E hν h : Θ → ℝ) θ *
        ((1 / E.π0 θ) * B.indicator (fun _ => (1 : ℝ)) (post E hν h)) := by
    funext h
    by_cases hb : post E hν h ∈ B
    · simp only [Function.comp, Set.indicator_of_mem hb]; field_simp
    · simp only [Function.comp, Set.indicator_of_notMem hb, mul_zero]
  rw [this, expect_post_mul hν hind θ (bdd_smul _ (bdd_ind _ B))]
  unfold hitProb
  simp only [expect_smul]
  field_simp

end Infra

end SelectiveDisclosure


/-! Lemma 1: the final assembly. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false

open MeasureTheory

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem uniformUpTo_apply (n t : ℕ) (ht : t < n + 1) :
    (uniformUpTo n t).toReal = 1 / ((n : ℝ) + 1) := by
  unfold uniformUpTo
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single ⟨t, ht⟩]
  · simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, if_true, ENNReal.toReal_inv]
    rw [ENNReal.toReal_natCast]
    push_cast
    ring
  · intro b _ hb
    simp only [ite_eq_right_iff]
    intro h; exact absurd (Fin.ext h.symm) hb
  · simp

/-- a uniform gap below `u(θ)` for the values of `ū` -/
theorem exists_gap [Nonempty A] (E : Environment Θ A) (u : ℝ) (π0 : Θ → ℝ)
    (h0 : E.uBar π0 < u) :
    ∃ g > 0, ∀ π : Θ → ℝ, E.uBar π < u → E.uBar π ≤ u - g := by
  classical
  set S := (Finset.univ.filter fun a => E.us a < u).image fun a => u - E.us a
  obtain ⟨a0, -, ha0⟩ := uBar_mem E π0
  have hne : S.Nonempty := ⟨u - E.us a0, Finset.mem_image.2 ⟨a0, by simp [ha0, h0], rfl⟩⟩
  refine ⟨S.min' hne, ?_, fun π hπ => ?_⟩
  · obtain ⟨a, ha, he⟩ := Finset.mem_image.1 (S.min'_mem hne)
    rw [← he]; simp only [Finset.mem_filter] at ha; linarith [ha.2]
  · obtain ⟨a, -, ha⟩ := uBar_mem E π
    have hmem : u - E.us a ∈ S := Finset.mem_image.2 ⟨a, by simp [ha, hπ], rfl⟩
    have := S.min'_le _ hmem
    rw [← ha]; linarith

theorem dist_coord_le (π π' : Belief Θ) (θ : Θ) :
    |(π : Θ → ℝ) θ - (π' : Θ → ℝ) θ| ≤ dist π π' := by
  rw [← Real.dist_eq]
  exact dist_le_pi_dist (π : Θ → ℝ) (π' : Θ → ℝ) θ

theorem lemma1_core [Nonempty A] (E : Environment Θ A) (hA1 : E.Assumption1)
    (σstar : ProbabilityMeasure (Belief Θ)) (hA2 : E.IsUniqueOptimal σstar)
    (hnc : ∃ π : Belief Θ, Induces σstar π ∧ ¬ E.Credible (π : Θ → ℝ)) :
    ∃ η > 0, ∃ n : ℕ, ∃ U : Set (PMF ℕ), IsProductOpen U ∧ uniformUpTo n ∈ U ∧
      ∀ p ∈ U, ∀ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A)
        (ν : ConditionalLaw (Play Θ)), IsPEBE E p σs α ν →
        senderPayoff E p σs α ≤ E.Vbar - η := by
  obtain ⟨πl, hind, hnc⟩ := hnc
  unfold Environment.Credible at hnc
  push_neg at hnc
  obtain ⟨θl, hθpos, hgapl⟩ := hnc
  obtain ⟨g, hg0, hg⟩ := exists_gap E (E.uState θl) _ hgapl
  -- the radius
  have hO : IsOpen {π : Belief Θ | E.uBar (π : Θ → ℝ) < E.uState θl} := by
    have := (isClosed_uBar_ge E (E.uState θl)).isOpen_compl
    convert this using 1
    ext π; simp
  obtain ⟨r1, hr1, hball1⟩ := Metric.isOpen_iff.1 hO πl hgapl
  set r := min r1 ((πl : Θ → ℝ) θl / 2)
  have hr : 0 < r := lt_min hr1 (by linarith)
  have hballθ : ∀ π : Belief Θ, dist π πl < r → (πl : Θ → ℝ) θl / 2 < (π : Θ → ℝ) θl := by
    intro π hπ
    have h1 := dist_coord_le π πl θl
    have h2 : dist π πl < (πl : Θ → ℝ) θl / 2 := lt_of_lt_of_le hπ (min_le_right _ _)
    linarith [(abs_lt.1 (lt_of_le_of_lt (dist_coord_le π πl θl) h2)).1]
  have hballu : ∀ π ∈ Metric.ball πl r, E.uBar (π : Θ → ℝ) ≤ E.uState θl - g := by
    intro π hπ
    have : π ∈ Metric.ball πl r1 := Metric.ball_subset_ball (min_le_left _ _) hπ
    exact hg _ (hball1 this)
  obtain ⟨η, hη, ε, hε, hL4⟩ := lemma4_core E σstar hA2 πl hind θl r hr hballθ
  -- constants
  set c0 := E.π0 θl * g
  have hc0 : 0 < c0 := mul_pos (pi0_pos E θl) hg0
  set K := usBound E
  have hK : 0 ≤ K := le_trans (abs_nonneg _) (abs_us_le E (Classical.arbitrary A))
  set N : ℕ := ⌈(3 * K / c0 + 2) / ε⌉₊ + 2 with hN
  have hN2 : 2 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNε : 3 * K / c0 + 2 + 2 * ε ≤ N * ε := by
    have h1 : (3 * K / c0 + 2) / ε ≤ ⌈(3 * K / c0 + 2) / ε⌉₊ := Nat.le_ceil _
    have h2 : (N : ℝ) = ⌈(3 * K / c0 + 2) / ε⌉₊ + 2 := by rw [hN]; push_cast; ring
    rw [div_le_iff₀ hε] at h1
    rw [h2]; nlinarith
  -- the open set of type distributions
  set O : Set (ℕ → ℝ) := {x | (∀ t ∈ Finset.range N, |x t - 1 / N| < 1 / (2 * N)) ∧
    1 - 1 / (2 * N) < ∑ t ∈ Finset.range N, x t}
  have hOopen : IsOpen O := by
    have : O = (⋂ t ∈ Finset.range N, {x : ℕ → ℝ | |x t - 1 / N| < 1 / (2 * N)}) ∩
        {x | 1 - 1 / (2 * N) < ∑ t ∈ Finset.range N, x t} := by
      ext x; simp [O]
    rw [this]
    refine IsOpen.inter (isOpen_biInter_finset fun t _ => ?_) ?_
    · exact isOpen_lt (((continuous_apply t).sub continuous_const).abs) continuous_const
    · exact isOpen_lt continuous_const (continuous_finset_sum _ fun t _ => continuous_apply t)
  refine ⟨η, hη, N - 1, {q | (fun n => (q n).toReal) ∈ O}, ⟨O, hOopen, fun q => Iff.rfl⟩, ?_, ?_⟩
  · -- the uniform distribution belongs to the set
    have hu : ∀ t < N, (uniformUpTo (N - 1) t).toReal = 1 / N := by
      intro t ht
      rw [uniformUpTo_apply _ _ (by omega)]
      congr 1
      have : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [this]; ring
    refine ⟨fun t ht => ?_, ?_⟩
    · show |(uniformUpTo (N - 1) t).toReal - 1 / N| < 1 / (2 * N)
      rw [hu t (Finset.mem_range.1 ht), sub_self, abs_zero]; positivity
    · rw [Finset.sum_congr rfl fun t ht => hu t (Finset.mem_range.1 ht), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      field_simp
      linarith
  · intro p hp σs α ν hpebe
    by_contra hcon
    push_neg at hcon
    obtain ⟨hp1, hp2⟩ := hp
    have hν := hpebe.1
    have hindc := hpebe.2.1
    set B := Metric.ball πl r
    set s : ℕ → ℝ := fun t => hitProb hν E σs B θl t
    have hs0 : ∀ t, 0 ≤ s t := fun t => hitProb_nonneg hν B θl t
    have hs1 : ∀ t, s t ≤ 1 := fun t => hitProb_le_one hν B θl t
    have hpt : ∀ t < N, 1 / (2 * N) < (p t).toReal ∧ (p t).toReal < 3 / (2 * N) := by
      intro t ht
      have := abs_lt.1 (hp1 t (Finset.mem_range.2 ht))
      constructor
      · have : 1 / (N : ℝ) - 1 / (2 * N) = 1 / (2 * N) := by field_simp; ring
        linarith
      · have : 1 / (N : ℝ) + 1 / (2 * N) = 3 / (2 * N) := by field_simp; ring
        linarith
    have hpne : ∀ t < N, p t ≠ 0 := by
      intro t ht h0
      have := (hpt t ht).1
      rw [h0, ENNReal.toReal_zero] at this
      have : (0 : ℝ) < 1 / (2 * N) := by positivity
      linarith
    -- Lemma 4 applied to the equilibrium distribution of posteriors
    have hval : E.Vbar - η < E.expUBar (eqDist E hν σs) := lt_of_lt_of_le hcon
      (payoff_le_expUBar hpebe)
    have hcond := hL4 _ (bayesPlausible_eqDist hν hindc) hval
    rw [condOnState_eqDist hν hindc θl Metric.isOpen_ball.measurableSet] at hcond
    -- the imitation chain
    have hchain : ∀ k, k ≤ N - 1 → typeVal E σs α 0 + c0 * ∑ t ∈ Finset.range k, s t ≤
        typeVal E σs α k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := typeVal_step hA1 hpebe (hpne k (by omega)) (hpne (k + 1) (by omega)) θl B g
          hballu
        rw [Finset.sum_range_succ]
        have : E.π0 θl * g * hitProb hν E σs B θl k = c0 * s k := rfl
        linarith
    have hch := hchain (N - 1) le_rfl
    have hbd0 := abs_typeVal_le E σs α 0
    have hbdN := abs_typeVal_le E σs α (N - 1)
    rw [abs_le] at hbd0 hbdN
    set S1 := ∑ t ∈ Finset.range (N - 1), s t
    set P1 := ∑ t ∈ Finset.range (N - 1), (p t).toReal * s t
    have hS1 : c0 * S1 ≤ 2 * K := by linarith
    have hP1S1 : P1 ≤ 3 / (2 * N) * S1 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t ht =>
        mul_le_mul_of_nonneg_right (hpt t (by simp at ht; omega)).2.le (hs0 t)
    -- tail estimate
    have hsum : Summable fun t => (p t).toReal * s t :=
      summable_mul p ⟨1, fun t => by rw [abs_of_nonneg (hs0 t)]; exact hs1 t⟩
    have hsplit := hsum.sum_add_tsum_nat_add N
    have hpsplit := (pmf_summable_toReal p).sum_add_tsum_nat_add N
    rw [pmf_tsum_toReal] at hpsplit
    have hsA : Summable ((fun t => (p t).toReal * s t) ∘ fun t => t + N) :=
      hsum.comp_injective (add_left_injective N)
    have hsB : Summable ((fun t => (p t).toReal) ∘ fun t => t + N) :=
      (pmf_summable_toReal p).comp_injective (add_left_injective N)
    have htail : ∑' t, (p (t + N)).toReal * s (t + N) ≤ ∑' t, (p (t + N)).toReal :=
      Summable.tsum_le_tsum (fun t => mul_le_of_le_one_right ENNReal.toReal_nonneg (hs1 _))
        hsA hsB
    have hlast : ∑ t ∈ Finset.range N, (p t).toReal * s t ≤ P1 + (p (N - 1)).toReal := by
      have : N = (N - 1) + 1 := by omega
      rw [this, Finset.sum_range_succ, ← this]
      have := mul_le_of_le_one_right ENNReal.toReal_nonneg (hs1 (N - 1)) (a := (p (N - 1)).toReal)
      linarith
    have hpN := (hpt (N - 1) (by omega)).2
    have hcondE : ε ≤ ∑' t, (p t).toReal * s t := hcond
    have hP1 : ε - 2 / N < P1 := by
      have : 3 / (2 * (N : ℝ)) + 1 / (2 * N) = 2 / N := by field_simp; ring
      linarith
    -- contradiction
    have h3 : c0 * (2 * N / 3 * (ε - 2 / N)) < 2 * K := by
      have : 2 * N / 3 * P1 ≤ S1 := by
        have := hP1S1
        rw [show 3 / (2 * (N : ℝ)) * S1 = S1 / (2 * N / 3) by field_simp] at this
        rw [le_div_iff₀ (by positivity)] at this
        linarith
      have h4 : 2 * N / 3 * (ε - 2 / N) < 2 * N / 3 * P1 :=
        mul_lt_mul_of_pos_left hP1 (by positivity)
      nlinarith
    have h5 : c0 * (2 * N / 3 * (ε - 2 / N)) = c0 * (2 / 3 * (N * ε) - 4 / 3) := by
      field_simp; ring
    rw [h5] at h3
    have h6 : 3 * K / c0 * c0 = 3 * K := div_mul_cancel₀ _ hc0.ne'
    nlinarith

end Infra

end SelectiveDisclosure


open MeasureTheory SelectiveDisclosure SelectiveDisclosure.Infra in
theorem solution {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (hA1 : E.Assumption1)
    (σstar : ProbabilityMeasure (Belief Θ)) (hA2 : E.IsUniqueOptimal σstar)
    (hnc : ∃ π : Belief Θ, Induces σstar π ∧ ¬ E.Credible (π : Θ → ℝ)) :
    ∃ η > 0, ∃ n : ℕ, ∃ U : Set (PMF ℕ), IsProductOpen U ∧ uniformUpTo n ∈ U ∧
      ∀ p ∈ U, ∀ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A)
        (ν : ConditionalLaw (Play Θ)), IsPEBE E p σs α ν →
        senderPayoff E p σs α ≤ E.Vbar - η :=
  lemma1_core E hA1 σstar hA2 hnc
