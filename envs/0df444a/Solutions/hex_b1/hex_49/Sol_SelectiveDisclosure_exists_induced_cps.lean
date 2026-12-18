-- Prove2me | solution 1 for SelectiveDisclosure.exists_induced_cps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:50:20.890774+00:00
-- url     : https://prove2.me/submissions/885a404a-0a37-4611-ac11-c4cbff203b47

import Mathlib
import Definitions.hex_40.hex_74.Def_SelectiveDisclosure_SenderStrategy
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE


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


/-! A lexicographic construction of all-set conditional probability systems: the feasible plays are
split into classes indexed by a well-ordered key; every class carries a finite, positive weight; and
`ν(· | B)` is the normalized weight on the first class that meets `B`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ : Type*} {K : Type*} [LinearOrder K] [WellFoundedLT K]

/-- the data of a lexicographic CPS -/
structure LexData (Θ : Type*) (K : Type*) (p : PMF ℕ) where
  /-- the class of a play -/
  κ : Play Θ → K
  /-- the weight of a play within its class -/
  w : Play Θ → ENNReal
  pos : ∀ P ∈ feasibleSet p, w P ≠ 0
  fin : ∀ k, ∑' P, ({P | P ∈ feasibleSet p ∧ κ P = k}).indicator w P ≠ ⊤

variable {p : PMF ℕ} (L : LexData Θ K p)

/-- total weight of a set -/
noncomputable def LexData.S (X : Set (Play Θ)) : ENNReal := ∑' P, X.indicator L.w P

/-- the first class meeting `B` -/
noncomputable def LexData.key (B : Set (Play Θ)) (hB : (B ∩ feasibleSet p).Nonempty) : K :=
  wellFounded_lt.min (L.κ '' (B ∩ feasibleSet p)) (hB.image _)

/-- the plays of class `k` -/
def LexData.cls (k : K) : Set (Play Θ) := {P | P ∈ feasibleSet p ∧ L.κ P = k}

open Classical in
/-- the lexicographic conditional law -/
noncomputable def LexData.nu : ConditionalLaw (Play Θ) := fun B C =>
  if hB : (B ∩ feasibleSet p).Nonempty then
    L.S (B ∩ C ∩ L.cls (L.key B hB)) / L.S (B ∩ L.cls (L.key B hB))
  else 0

theorem LexData.S_mono {X Y : Set (Play Θ)} (h : X ⊆ Y) : L.S X ≤ L.S Y :=
  ENNReal.tsum_le_tsum fun P => Set.indicator_le_indicator_of_subset h (fun _ => by simp) P

theorem LexData.S_empty_of {X : Set (Play Θ)} (h : X = ∅) : L.S X = 0 := by
  subst h; simp [LexData.S]

theorem LexData.key_mem (B : Set (Play Θ)) (hB : (B ∩ feasibleSet p).Nonempty) :
    ∃ P ∈ B ∩ feasibleSet p, L.κ P = L.key B hB :=
  wellFounded_lt.min_mem (L.κ '' (B ∩ feasibleSet p)) (hB.image _)

theorem LexData.key_le (B : Set (Play Θ)) (hB : (B ∩ feasibleSet p).Nonempty) {P : Play Θ}
    (hP : P ∈ B ∩ feasibleSet p) : L.key B hB ≤ L.κ P :=
  not_lt.1 (wellFounded_lt.not_lt_min (L.κ '' (B ∩ feasibleSet p)) (x := L.κ P) ⟨P, hP, rfl⟩)

theorem LexData.key_eq (B : Set (Play Θ)) (hB : (B ∩ feasibleSet p).Nonempty) (k : K)
    (hk : ∃ P ∈ B ∩ feasibleSet p, L.κ P = k) (hmin : ∀ P ∈ B ∩ feasibleSet p, k ≤ L.κ P) :
    L.key B hB = k := by
  obtain ⟨P, hP, rfl⟩ := hk
  obtain ⟨Q, hQ, hQk⟩ := L.key_mem B hB
  exact le_antisymm (L.key_le B hB hP) (hQk ▸ hmin Q hQ)

theorem LexData.S_cls_pos (B : Set (Play Θ)) (hB : (B ∩ feasibleSet p).Nonempty) :
    L.S (B ∩ L.cls (L.key B hB)) ≠ 0 := by
  obtain ⟨P, hP, hPk⟩ := L.key_mem B hB
  have hmem : P ∈ B ∩ L.cls (L.key B hB) := ⟨hP.1, hP.2, hPk⟩
  have := ENNReal.le_tsum (f := fun Q => (B ∩ L.cls (L.key B hB)).indicator L.w Q) P
  rw [Set.indicator_of_mem hmem] at this
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 (L.pos P hP.2)) this)

theorem LexData.S_cls_ne_top (X : Set (Play Θ)) (k : K) : L.S (X ∩ L.cls k) ≠ ⊤ :=
  ne_top_of_le_ne_top (L.fin k) (L.S_mono Set.inter_subset_right)

theorem LexData.nu_eq (B C : Set (Play Θ)) (hB : (B ∩ feasibleSet p).Nonempty) :
    L.nu B C = L.S (B ∩ C ∩ L.cls (L.key B hB)) / L.S (B ∩ L.cls (L.key B hB)) := by
  unfold LexData.nu; rw [dif_pos hB]

theorem LexData.isCPS : IsCPS p L.nu where
  empty := fun B hBF hB => by
    have hB' : (B ∩ feasibleSet p).Nonempty := by rwa [Set.inter_eq_left.2 hBF]
    rw [L.nu_eq B ∅ hB', L.S_empty_of (by simp), ENNReal.zero_div]
  univ := fun B hBF hB => by
    have hB' : (B ∩ feasibleSet p).Nonempty := by rwa [Set.inter_eq_left.2 hBF]
    rw [L.nu_eq B _ hB', Set.inter_univ]
    exact ENNReal.div_self (L.S_cls_pos B hB') (L.S_cls_ne_top B _)
  iUnion := fun B hBF hB C hC => by
    have hB' : (B ∩ feasibleSet p).Nonempty := by rwa [Set.inter_eq_left.2 hBF]
    simp only [L.nu_eq B _ hB']
    set G := L.cls (L.key B hB')
    have hpt : ∀ P, (B ∩ (⋃ i, C i) ∩ G).indicator L.w P =
        ∑' i, (B ∩ C i ∩ G).indicator L.w P := by
      intro P
      by_cases hP : P ∈ B ∩ (⋃ i, C i) ∩ G
      · obtain ⟨⟨hPB, hPC⟩, hPG⟩ := hP
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hPC
        rw [Set.indicator_of_mem (show P ∈ B ∩ (⋃ i, C i) ∩ G from ⟨⟨hPB, hPC⟩, hPG⟩), tsum_eq_single j]
        · rw [Set.indicator_of_mem (show P ∈ B ∩ C j ∩ G from ⟨⟨hPB, hj⟩, hPG⟩)]
        · intro i hi
          rw [Set.indicator_of_notMem]
          rintro ⟨⟨-, hi'⟩, -⟩
          exact Set.disjoint_left.1 (hC i j hi) hi' hj
      · rw [Set.indicator_of_notMem hP]
        symm
        refine ENNReal.tsum_eq_zero.2 fun i => Set.indicator_of_notMem ?_ _
        rintro ⟨⟨hPB, hPC⟩, hPG⟩
        exact hP ⟨⟨hPB, Set.mem_iUnion.2 ⟨i, hPC⟩⟩, hPG⟩
    unfold LexData.S
    simp only [hpt]
    rw [ENNReal.tsum_comm, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    simp only [div_eq_mul_inv]
  supported := fun B hBF hB => by
    have hB' : (B ∩ feasibleSet p).Nonempty := by rwa [Set.inter_eq_left.2 hBF]
    rw [L.nu_eq B _ hB', Set.inter_self]
    exact ENNReal.div_self (L.S_cls_pos B hB') (L.S_cls_ne_top B _)
  chain := fun C B A' hCB hBA hAF hB => by
    have hB' : (B ∩ feasibleSet p).Nonempty := by
      rwa [Set.inter_eq_left.2 (hBA.trans hAF)]
    have hA' : (A' ∩ feasibleSet p).Nonempty := hB'.mono (Set.inter_subset_inter_left _ hBA)
    rw [L.nu_eq B C hB', L.nu_eq A' B hA', L.nu_eq A' C hA']
    have hle : L.key A' hA' ≤ L.key B hB' := by
      obtain ⟨P, hP, hPk⟩ := L.key_mem B hB'
      rw [← hPk]
      exact L.key_le A' hA' ⟨hBA hP.1, hP.2⟩
    rcases hle.lt_or_eq with hlt | heq
    · have h0 : A' ∩ B ∩ L.cls (L.key A' hA') = ∅ := by
        ext P
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hAB hPc
        have := L.key_le B hB' ⟨hAB.2, hPc.1⟩
        rw [hPc.2] at this
        exact absurd hlt (not_lt.2 this)
      have h0' : A' ∩ C ∩ L.cls (L.key A' hA') = ∅ := by
        ext P
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hAC hPc
        have : P ∈ A' ∩ B ∩ L.cls (L.key A' hA') := ⟨⟨hAC.1, hCB hAC.2⟩, hPc⟩
        rw [h0] at this
        exact this
      rw [L.S_empty_of h0, L.S_empty_of h0']
      simp only [ENNReal.zero_div, mul_zero]
    · rw [← heq]
      have e1 : B ∩ C = C := Set.inter_eq_right.2 hCB
      have e2 : A' ∩ B = B := Set.inter_eq_right.2 hBA
      have e3 : A' ∩ C = C := Set.inter_eq_right.2 (hCB.trans hBA)
      rw [e1, e2, e3]
      have hpos : L.S (B ∩ L.cls (L.key A' hA')) ≠ 0 := heq ▸ L.S_cls_pos B hB'
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc _ (L.S _),
        ENNReal.inv_mul_cancel hpos (L.S_cls_ne_top _ _), one_mul]

end Infra

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 1: path factorization of the play law and deviation
signatures. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- a sender action at a position of the play -/
inductive SAct (Θ : Type*) where
  | exp (σ : Experiment Θ)
  | stop
  | disc (D : Finset ℕ)

/-- a deviation signature: positions and actions that have probability zero -/
abbrev Sig (Θ : Type*) := List (ℕ × SAct Θ)

/-- product of the step probabilities along `ys` after the history `pre` -/
noncomputable def stepProb (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) : Hist Θ → Hist Θ → ENNReal
  | _, [] => 1
  | pre, y :: ys => G.next t pre (some y.1) * y.1 θ y.2 * stepProb G θ t (pre ++ [y]) ys

/-- the probability of the sender history `h` (initial pair first) -/
noncomputable def pathProb (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) : Hist Θ → ENNReal
  | [] => 1
  | x0 :: r => G.init x0.1 * x0.1 θ x0.2 * stepProb G θ t [x0] r

theorem addRun_factor (G : SenderStrategy Θ) (θ : Θ) (t m : ℕ) :
    ∀ (ys pre hs : Hist Θ), pre ++ ys <+: hs →
      G.addRun θ t (m + ys.length) pre hs =
        stepProb G θ t pre ys * G.addRun θ t m (pre ++ ys) hs := by
  intro ys
  induction ys with
  | nil => intro pre hs _; simp [stepProb]
  | cons y ys ih =>
    intro pre hs hpre
    have hpre' : pre ++ [y] ++ ys <+: hs := by simpa using hpre
    have h1 : m + (y :: ys).length = (m + ys.length) + 1 := by simp; omega
    rw [h1, addRun_step G θ t (m + ys.length) pre hs y
      ((List.prefix_append (pre ++ [y]) ys).trans hpre'), ih (pre ++ [y]) hs hpre']
    simp only [stepProb, List.append_assoc, List.singleton_append]
    ring

theorem playLaw_node (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (θ : Θ) (t : ℕ)
    (h : Hist Θ) (hne : h ≠ []) (hlen : h.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ)
    (ht : P.t = t) (hpre : h <+: P.hs) :
    playLaw E p G P = E.prior θ * p t * pathProb G θ t h * nodeLaw G θ t h P := by
  obtain ⟨x0, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨zs, hz⟩ := hpre
  rw [playLaw_apply, nodeLaw_apply G θ t _ P hθ ht, ← hz, List.cons_append, fullHistLaw_cons, hθ, ht]
  have hl : t = (t + 1 - (x0 :: r).length) + r.length := by simp at hlen ⊢; omega
  rw [show (x0 :: (r ++ zs)) = [x0] ++ r ++ zs by simp]
  have hA := addRun_factor G θ t (t + 1 - (x0 :: r).length) r [x0] ([x0] ++ r ++ zs)
    (List.prefix_append _ _)
  rw [← hl] at hA
  rw [hA]
  simp only [pathProb, List.singleton_append]
  ring

theorem nodeLaw_child (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t)
    (x : Experiment Θ × ℕ) (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hpre : h ++ [x] <+: P.hs) :
    nodeLaw G θ t h P = G.next t h (some x.1) * x.1 θ x.2 * nodeLaw G θ t (h ++ [x]) P := by
  rw [nodeLaw_apply G θ t _ P hθ ht, nodeLaw_apply G θ t _ P hθ ht]
  have : t + 1 - h.length = (t + 1 - (h ++ [x]).length) + 1 := by simp; omega
  rw [this, addRun_step G θ t _ h P.hs x hpre]
  ring

theorem nodeLaw_stop (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t)
    (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hP : P.hs = h) :
    nodeLaw G θ t h P = G.next t h none * G.disclose t h P.D := by
  rw [nodeLaw_apply G θ t _ P hθ ht, hP]
  have : t + 1 - h.length = (t - h.length) + 1 := by omega
  rw [this, addRun_self]

theorem nodeLaw_full (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hlen : h.length = t + 1)
    (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hP : P.hs = h) :
    nodeLaw G θ t h P = G.disclose t h P.D := by
  rw [nodeLaw_apply G θ t _ P hθ ht, hP, hlen, Nat.sub_self]
  simp [SenderStrategy.addRun]

/-- two strategies agreeing on all histories extending `h` (from length `h.length` on) have the
same continuation law -/
theorem addRun_congr (G G' : SenderStrategy Θ) (θ : Θ) (t : ℕ) (n : ℕ)
    (hnext : ∀ h' : Hist Θ, n ≤ h'.length → G.next t h' = G'.next t h') :
    ∀ (m : ℕ) (h : Hist Θ), n ≤ h.length → G.addRun θ t m h = G'.addRun θ t m h := by
  intro m
  induction m with
  | zero => intro h _; rfl
  | succ m ih =>
    intro h hh
    simp only [SenderStrategy.addRun]
    rw [hnext h hh]
    congr 1
    funext o
    cases o with
    | none => rfl
    | some σ =>
      simp only
      congr 1
      funext s
      exact ih _ (by simp; omega)

theorem nodeLaw_congr (G G' : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ)
    (hnext : ∀ h' : Hist Θ, h.length ≤ h'.length → G.next t h' = G'.next t h')
    (hdisc : ∀ h' : Hist Θ, h.length ≤ h'.length → G.disclose t h' = G'.disclose t h') :
    nodeLaw G θ t h = nodeLaw G' θ t h := by
  unfold nodeLaw
  rw [addRun_congr G G' θ t h.length hnext _ h le_rfl]
  ext P
  simp only [PMF.bind_apply]
  refine tsum_congr fun hs => ?_
  by_cases hq : G'.addRun θ t (t + 1 - h.length) h hs = 0
  · simp [hq]
  · rw [hdisc hs (addRun_support G' θ t _ h hs hq).1.length_le]

/-! ### Deviation signatures -/

/-- deviations among the additional experiments `ys` run after `pre` -/
noncomputable def expDevs (G : SenderStrategy Θ) (t : ℕ) : Hist Θ → Hist Θ → Sig Θ
  | _, [] => []
  | pre, y :: ys => (if G.next t pre (some y.1) = 0 then [(pre.length, SAct.exp y.1)] else []) ++
      expDevs G t (pre ++ [y]) ys

/-- deviations among the experiments of the sender history `h` -/
noncomputable def prefDevs (G : SenderStrategy Θ) (t : ℕ) : Hist Θ → Sig Θ
  | [] => []
  | x0 :: r => (if G.init x0.1 = 0 then [(0, SAct.exp x0.1)] else []) ++ expDevs G t [x0] r

/-- a stopping deviation -/
noncomputable def stopDevs (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) : Sig Θ :=
  if hs.length ≤ t ∧ G.next t hs none = 0 then [(hs.length, SAct.stop)] else []

/-- a disclosure deviation -/
noncomputable def discDevs (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) : Sig Θ :=
  if G.disclose t hs D = 0 then [(hs.length, SAct.disc D)] else []

/-- the deviation signature of a play -/
noncomputable def devs (G : SenderStrategy Θ) (P : Play Θ) : Sig Θ :=
  prefDevs G P.t P.hs ++ stopDevs G P.t P.hs ++ discDevs G P.t P.hs P.D

theorem expDevs_append (G : SenderStrategy Θ) (t : ℕ) :
    ∀ (ys pre zs : Hist Θ),
      expDevs G t pre (ys ++ zs) = expDevs G t pre ys ++ expDevs G t (pre ++ ys) zs := by
  intro ys
  induction ys with
  | nil => intro pre zs; simp [expDevs]
  | cons y ys ih =>
    intro pre zs
    simp only [List.cons_append, expDevs, ih, List.append_assoc, List.singleton_append, List.nil_append]

theorem prefDevs_append (G : SenderStrategy Θ) (t : ℕ) (h zs : Hist Θ) (hne : h ≠ []) :
    prefDevs G t (h ++ zs) = prefDevs G t h ++ expDevs G t h zs := by
  obtain ⟨x0, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.cons_append, prefDevs, expDevs_append, List.append_assoc, List.singleton_append, List.nil_append]

theorem expDevs_nil_of_stepProb (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), stepProb G θ t pre ys ≠ 0 → expDevs G t pre ys = [] := by
  intro ys
  induction ys with
  | nil => intro pre _; rfl
  | cons y ys ih =>
    intro pre hne
    simp only [stepProb, ne_eq, mul_eq_zero, not_or] at hne
    simp only [expDevs, hne.1.1, if_false, List.nil_append]
    exact ih _ hne.2

end Infra

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 2: the forced strategy of a deviation signature. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

open Classical in
/-- the strategy that plays the deviations of `s` at their positions and follows `G` elsewhere -/
noncomputable def forced (G : SenderStrategy Θ) (s : Sig Θ) : SenderStrategy Θ where
  init := if hx : ∃ σ, (0, SAct.exp σ) ∈ s then PMF.pure hx.choose else G.init
  next t h := if hx : ∃ σ, (h.length, SAct.exp σ) ∈ s then PMF.pure (some hx.choose)
    else if (h.length, SAct.stop) ∈ s then PMF.pure none else G.next t h
  disclose t hs := if hx : ∃ D, (hs.length, SAct.disc D) ∈ s then PMF.pure hx.choose
    else G.disclose t hs

theorem forced_init_of (G : SenderStrategy Θ) (s : Sig Θ) (hs : ∀ e ∈ s, e.1 ≠ 0) :
    (forced G s).init = G.init := by
  simp only [forced]
  rw [dif_neg]
  rintro ⟨σ, hσ⟩
  exact hs _ hσ rfl

theorem forced_init_exp (G : SenderStrategy Θ) (s : Sig Θ) (σ : Experiment Θ)
    (hmem : (0, SAct.exp σ) ∈ s) (huniq : ∀ e ∈ s, e.1 = 0 → e = (0, SAct.exp σ)) :
    (forced G s).init = PMF.pure σ := by
  simp only [forced]
  have hx : ∃ σ', (0, SAct.exp σ') ∈ s := ⟨σ, hmem⟩
  rw [dif_pos hx]
  have := huniq _ hx.choose_spec rfl
  simp only [Prod.mk.injEq, true_and, SAct.exp.injEq] at this
  rw [this]

theorem forced_next_of (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (hs : ∀ e ∈ s, e.1 ≠ h.length) : (forced G s).next t h = G.next t h := by
  simp only [forced]
  rw [dif_neg, if_neg]
  · intro hm; exact hs _ hm rfl
  · rintro ⟨σ, hσ⟩; exact hs _ hσ rfl

theorem forced_next_exp (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (σ : Experiment Θ) (hmem : (h.length, SAct.exp σ) ∈ s)
    (huniq : ∀ e ∈ s, e.1 = h.length → e = (h.length, SAct.exp σ)) :
    (forced G s).next t h = PMF.pure (some σ) := by
  simp only [forced]
  have hx : ∃ σ', (h.length, SAct.exp σ') ∈ s := ⟨σ, hmem⟩
  rw [dif_pos hx]
  have := huniq _ hx.choose_spec rfl
  simp only [Prod.mk.injEq, true_and, SAct.exp.injEq] at this
  rw [this]

theorem forced_next_stop (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (hmem : (h.length, SAct.stop) ∈ s) (hnoexp : ∀ σ, (h.length, SAct.exp σ) ∉ s) :
    (forced G s).next t h = PMF.pure none := by
  simp only [forced]
  rw [dif_neg, if_pos hmem]
  rintro ⟨σ, hσ⟩; exact hnoexp σ hσ

theorem forced_next_nostop (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (h : Hist Θ)
    (hstop : (h.length, SAct.stop) ∉ s) (hnoexp : ∀ σ, (h.length, SAct.exp σ) ∉ s) :
    (forced G s).next t h = G.next t h := by
  simp only [forced]
  rw [dif_neg, if_neg hstop]
  rintro ⟨σ, hσ⟩; exact hnoexp σ hσ

theorem forced_disc_of (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (hs : Hist Θ)
    (hno : ∀ D, (hs.length, SAct.disc D) ∉ s) : (forced G s).disclose t hs = G.disclose t hs := by
  simp only [forced]
  rw [dif_neg]
  rintro ⟨D, hD⟩; exact hno D hD

theorem forced_disc_dev (G : SenderStrategy Θ) (s : Sig Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ)
    (hmem : (hs.length, SAct.disc D) ∈ s)
    (huniq : ∀ D', (hs.length, SAct.disc D') ∈ s → D' = D) :
    (forced G s).disclose t hs = PMF.pure D := by
  simp only [forced]
  have hx : ∃ D', (hs.length, SAct.disc D') ∈ s := ⟨D, hmem⟩
  rw [dif_pos hx, huniq _ hx.choose_spec]

/-! ### Positions -/

theorem expDevs_pos (G : SenderStrategy Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), ∀ e ∈ expDevs G t pre ys,
      pre.length ≤ e.1 ∧ e.1 < pre.length + ys.length := by
  intro ys
  induction ys with
  | nil => intro pre e he; simp [expDevs] at he
  | cons y ys ih =>
    intro pre e he
    simp only [expDevs, List.mem_append] at he
    rcases he with he | he
    · split_ifs at he with h0
      · simp only [List.mem_singleton] at he; subst he; simp
      · simp at he
    · have := ih _ e he
      simp at this ⊢; omega

theorem prefDevs_pos (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) :
    ∀ e ∈ prefDevs G t h, e.1 < h.length := by
  intro e he
  cases h with
  | nil => simp [prefDevs] at he
  | cons x0 r =>
    simp only [prefDevs, List.mem_append] at he
    rcases he with he | he
    · split_ifs at he
      · simp only [List.mem_singleton] at he; subst he; simp
      · simp at he
    · have := expDevs_pos G t r [x0] e he
      simp at this ⊢; omega

theorem prefDevs_snoc (G : SenderStrategy Θ) (t : ℕ) (h : Hist Θ) (hne : h ≠ [])
    (y : Experiment Θ × ℕ) :
    prefDevs G t (h ++ [y]) = prefDevs G t h ++
      (if G.next t h (some y.1) = 0 then [(h.length, SAct.exp y.1)] else []) := by
  rw [prefDevs_append G t h [y] hne]
  simp [expDevs]

/-! ### Path probabilities -/

theorem stepProb_append (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ) (y : Experiment Θ × ℕ),
      stepProb G θ t pre (ys ++ [y]) =
        stepProb G θ t pre ys * G.next t (pre ++ ys) (some y.1) * y.1 θ y.2 := by
  intro ys
  induction ys with
  | nil => intro pre y; simp [stepProb]
  | cons z ys ih =>
    intro pre y
    simp only [List.cons_append, stepProb, ih, List.append_assoc, List.singleton_append,
      List.nil_append]
    ring

theorem pathProb_append (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) (hne : h ≠ [])
    (y : Experiment Θ × ℕ) :
    pathProb G θ t (h ++ [y]) = pathProb G θ t h * G.next t h (some y.1) * y.1 θ y.2 := by
  obtain ⟨x0, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.cons_append, pathProb, stepProb_append, List.singleton_append, List.nil_append]
  ring

theorem stepProb_congr (G G' : SenderStrategy Θ) (θ : Θ) (t n : ℕ) :
    ∀ (ys pre : Hist Θ), pre.length + ys.length ≤ n →
      (∀ h' : Hist Θ, h'.length < n → G.next t h' = G'.next t h') →
      stepProb G θ t pre ys = stepProb G' θ t pre ys := by
  intro ys
  induction ys with
  | nil => intro pre _ _; rfl
  | cons y ys ih =>
    intro pre hl hnext
    simp only [stepProb]
    rw [hnext pre (by simp at hl; omega), ih _ (by simp at hl ⊢; omega) hnext]

theorem pathProb_congr (G G' : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ)
    (hinit : G.init = G'.init)
    (hnext : ∀ h' : Hist Θ, h'.length < h.length → G.next t h' = G'.next t h') :
    pathProb G θ t h = pathProb G' θ t h := by
  cases h with
  | nil => rfl
  | cons x0 r =>
    simp only [pathProb, hinit]
    rw [stepProb_congr G G' θ t (x0 :: r).length r [x0] (by simp; omega) hnext]

end Infra

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 3: positivity and support of the forced play laws. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem pathProb_forced_ne_zero (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ h : Hist Θ, h ≠ [] → (∀ x ∈ h, x.1 θ x.2 ≠ 0) → ∀ l : Sig Θ, (∀ e ∈ l, h.length ≤ e.1) →
      pathProb (forced G (prefDevs G t h ++ l)) θ t h ≠ 0 := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro hne; exact absurd rfl hne
  | append_singleton h y ih =>
    intro _ hpos l hl
    by_cases hh : h = []
    · subst hh
      simp only [List.nil_append, pathProb, stepProb, mul_one]
      have hy : y.1 θ y.2 ≠ 0 := hpos y (by simp)
      refine mul_ne_zero ?_ hy
      simp only [List.nil_append, List.length_singleton] at hl
      by_cases h0 : G.init y.1 = 0
      · have hpd : prefDevs G t [y] = [(0, SAct.exp y.1)] := by simp [prefDevs, expDevs, h0]
        rw [hpd, forced_init_exp G _ y.1 (by simp)]
        · simp
        · intro e he he0
          simp only [List.singleton_append, List.mem_cons] at he
          rcases he with he | he
          · exact he
          · have := hl e he; omega
      · have hpd : prefDevs G t [y] = [] := by simp [prefDevs, expDevs, h0]
        rw [hpd, List.nil_append, forced_init_of G l (fun e he => by have := hl e he; omega)]
        exact h0
    · rw [pathProb_append _ θ t h hh y]
      have hpd := prefDevs_snoc G t h hh y
      set B : Sig Θ := if G.next t h (some y.1) = 0 then [(h.length, SAct.exp y.1)] else [] with hB
      rw [hpd, List.append_assoc]
      have hBl : ∀ e ∈ B ++ l, h.length ≤ e.1 := by
        intro e he
        rcases List.mem_append.1 he with he | he
        · rw [hB] at he; split_ifs at he
          · simp only [List.mem_singleton] at he; subst he; exact le_rfl
          · simp at he
        · have := hl e he; simp at this; omega
      refine mul_ne_zero (mul_ne_zero (ih hh (fun x hx => hpos x (by simp [hx])) _ hBl) ?_)
        (hpos y (by simp))
      have hpre := prefDevs_pos G t h
      by_cases hg : G.next t h (some y.1) = 0
      · have hBe : B = [(h.length, SAct.exp y.1)] := by rw [hB, if_pos hg]
        rw [forced_next_exp G _ t h y.1 (by rw [hBe]; simp)]
        · simp
        · intro e he he0
          rcases List.mem_append.1 he with he | he
          · have := hpre e he; omega
          · rw [hBe] at he
            rcases List.mem_append.1 he with he | he
            · simpa using he
            · have := hl e he; simp at this; omega
      · have hBe : B = [] := by rw [hB, if_neg hg]
        rw [forced_next_of G _ t h]
        · exact hg
        · intro e he he0
          rcases List.mem_append.1 he with he | he
          · have := hpre e he; omega
          · rw [hBe, List.nil_append] at he
            have := hl e he; simp at this; omega

theorem devs_pos_ge (G : SenderStrategy Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) :
    ∀ e ∈ stopDevs G t hs ++ discDevs G t hs D, e.1 = hs.length := by
  intro e he
  simp only [stopDevs, discDevs, List.mem_append] at he
  rcases he with he | he <;> split_ifs at he <;> simp_all

/-- the forced law of a feasible play's own signature charges it -/
theorem playLaw_forced_ne_zero (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (P : Play Θ) (hP : Feasible p P) : playLaw E p (forced G (devs G P)) P ≠ 0 := by
  obtain ⟨hpt, hne, hlen, hpos, hD⟩ := hP
  set s := devs G P with hs
  have hs' : s = prefDevs G P.t P.hs ++ (stopDevs G P.t P.hs ++ discDevs G P.t P.hs P.D) := by
    rw [hs, devs, List.append_assoc]
  rw [playLaw_node E p _ P.θ P.t P.hs hne hlen P rfl rfl (List.prefix_refl _)]
  have hpre := prefDevs_pos G P.t P.hs
  have hl := devs_pos_ge G P.t P.hs P.D
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (E.prior_pos _) hpt) ?_) ?_
  · rw [hs']
    exact pathProb_forced_ne_zero G P.θ P.t P.hs hne hpos _ (fun e he => (hl e he).ge)
  · -- disclosure factor
    have hdisc : (forced G s).disclose P.t P.hs P.D ≠ 0 := by
      by_cases hd : G.disclose P.t P.hs P.D = 0
      · rw [forced_disc_dev G s P.t P.hs P.D]
        · simp
        · rw [hs']; simp [discDevs, hd]
        · intro D' hD'
          rw [hs'] at hD'
          simp only [List.mem_append] at hD'
          rcases hD' with h1 | h1 | h1
          · have := hpre _ h1; simp at this
          · simp [stopDevs] at h1
          · simp [discDevs] at h1; exact h1.2
      · rw [forced_disc_of]
        · exact hd
        · intro D' hD'
          rw [hs'] at hD'
          simp only [List.mem_append] at hD'
          rcases hD' with h1 | h1 | h1
          · have := hpre _ h1; simp at this
          · simp [stopDevs] at h1
          · simp [discDevs, hd] at h1
    rcases Nat.lt_or_ge P.hs.length (P.t + 1) with hlt | hge
    · rw [nodeLaw_stop _ P.θ P.t P.hs (by omega) P rfl rfl rfl]
      refine mul_ne_zero ?_ hdisc
      have hnoexp : ∀ σ, (P.hs.length, SAct.exp σ) ∉ s := by
        intro σ hσ
        rw [hs'] at hσ
        simp only [List.mem_append] at hσ
        rcases hσ with h1 | h1 | h1
        · have := hpre _ h1; simp at this
        · simp [stopDevs] at h1
        · simp [discDevs] at h1
      by_cases hn : G.next P.t P.hs none = 0
      · rw [forced_next_stop G s P.t P.hs ?_ hnoexp]
        · simp
        · rw [hs']; simp [stopDevs, hn]; omega
      · rw [forced_next_nostop G s P.t P.hs ?_ hnoexp]
        · exact hn
        · intro h1
          rw [hs'] at h1
          simp only [List.mem_append] at h1
          rcases h1 with h1 | h1 | h1
          · have := hpre _ h1; simp at this
          · simp [stopDevs, hn] at h1
          · simp [discDevs] at h1
    · rw [nodeLaw_full _ P.θ P.t P.hs (by omega) P rfl rfl rfl]
      exact hdisc

/-- the forced law of a node's prefix signature agrees with `G` after the node -/
theorem nodeLaw_forced_prefix (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    nodeLaw (forced G (prefDevs G t h)) θ t h = nodeLaw G θ t h := by
  have hpre := prefDevs_pos G t h
  apply nodeLaw_congr
  · intro h' hh'
    exact forced_next_of G _ t h' (fun e he he' => by have := hpre e he; omega)
  · intro h' hh'
    exact forced_disc_of G _ t h' (fun D hD => by have := hpre _ hD; simp at this; omega)

/-- support: a play through the node `(θ, t, h)` charged by the forced law of `h`'s prefix
signature follows `G` after `h` -/
theorem devs_of_support (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (θ : Θ) (t : ℕ)
    (h : Hist Θ) (hne : h ≠ []) (hlen : h.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ)
    (ht : P.t = t) (hpre : h <+: P.hs)
    (hPL : playLaw E p (forced G (prefDevs G t h)) P ≠ 0) : devs G P = prefDevs G t h := by
  rw [playLaw_node E p _ θ t h hne hlen P hθ ht hpre, nodeLaw_forced_prefix] at hPL
  have hN : nodeLaw G θ t h P ≠ 0 := fun h0 => hPL (by rw [h0, mul_zero])
  rw [nodeLaw_apply G θ t h P hθ ht] at hN
  have hA : G.addRun θ t (t + 1 - h.length) h P.hs ≠ 0 := fun h0 => hN (by rw [h0, zero_mul])
  have hDd : G.disclose t P.hs P.D ≠ 0 := fun h0 => hN (by rw [h0, mul_zero])
  obtain ⟨ys, hys⟩ := hpre
  have hsupp := addRun_support G θ t _ h P.hs hA
  rw [← hys] at hsupp hA
  simp only [List.length_append] at hsupp
  have hm : t + 1 - h.length = (t + 1 - h.length - ys.length) + ys.length := by omega
  rw [hm, addRun_factor G θ t _ ys h _ (List.prefix_refl _)] at hA
  have hstep : stepProb G θ t h ys ≠ 0 := fun h0 => hA (by rw [h0, zero_mul])
  have hrest : G.addRun θ t (t + 1 - h.length - ys.length) (h ++ ys) (h ++ ys) ≠ 0 :=
    fun h0 => hA (by rw [h0, mul_zero])
  unfold devs
  rw [ht, ← hys, prefDevs_append G t h ys hne, expDevs_nil_of_stepProb G θ t ys h hstep]
  have hstop : stopDevs G t (h ++ ys) = [] := by
    unfold stopDevs
    rw [if_neg]
    rintro ⟨hl, hz⟩
    have : t + 1 - h.length - ys.length = (t - h.length - ys.length) + 1 := by
      simp at hl; omega
    rw [this, addRun_self] at hrest
    exact hrest hz
  have hdisc : discDevs G t (h ++ ys) P.D = [] := by
    unfold discDevs; rw [if_neg]; rw [hys]; exact hDd
  rw [hstop, hdisc]
  simp

/-- support for disclosure nodes -/
theorem devs_of_support_disc (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (θ : Θ)
    (t : ℕ) (hs : Hist Θ) (hne : hs ≠ []) (hlen : hs.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ)
    (ht : P.t = t) (hP : P.hs = hs)
    (hPL : playLaw E p (forced G (prefDevs G t hs ++ stopDevs G t hs)) P ≠ 0) :
    devs G P = prefDevs G t hs ++ stopDevs G t hs := by
  have hpre := prefDevs_pos G t hs
  rw [playLaw_node E p _ θ t hs hne hlen P hθ ht (by rw [hP])] at hPL
  have hN : nodeLaw (forced G (prefDevs G t hs ++ stopDevs G t hs)) θ t hs P ≠ 0 :=
    fun h0 => hPL (by rw [h0, mul_zero])
  have hfd : (forced G (prefDevs G t hs ++ stopDevs G t hs)).disclose t hs =
      G.disclose t hs := by
    apply forced_disc_of
    intro D hD
    simp only [List.mem_append] at hD
    rcases hD with h1 | h1
    · have := hpre _ h1; simp at this
    · simp [stopDevs] at h1
  have hDd : G.disclose t hs P.D ≠ 0 := by
    rcases Nat.lt_or_ge hs.length (t + 1) with hlt | hge
    · rw [nodeLaw_stop _ θ t hs (by omega) P hθ ht hP, hfd] at hN
      exact fun h0 => hN (by rw [h0, mul_zero])
    · rw [nodeLaw_full _ θ t hs (by omega) P hθ ht hP, hfd] at hN
      exact hN
  unfold devs
  rw [ht, hP]
  have : discDevs G t hs P.D = [] := by unfold discDevs; rw [if_neg hDd]
  rw [this, List.append_nil]

end Infra

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 4: the lexicographic data of a ranked signature system and the
weights of node sets. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

/-- a ranking of deviation signatures (with the sender's type) into a well-order -/
structure GenRank (Θ : Type*) (K : Type*) [LinearOrder K] where
  κ' : ℕ → Sig Θ → K
  inj : ∀ t t' s s', κ' t s = κ' t' s' → s = s'
  mono : ∀ t s l, l ≠ [] → κ' t s < κ' t (s ++ l)
  share : ∀ t t' s, (∀ e ∈ s, e.1 = 0) → κ' t s = κ' t' s

/-- disclosure choices lie in `{1, …, k − 1}` -/
def WellFormed (G : SenderStrategy Θ) : Prop :=
  ∀ t hs D, G.disclose t hs D ≠ 0 → D ⊆ Finset.Icc 1 (hs.length - 1)

variable {K : Type*} [LinearOrder K] [WellFoundedLT K]

/-- the lexicographic data of a ranked signature system -/
noncomputable def genLex (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (R : GenRank Θ K) : LexData Θ K p where
  κ P := R.κ' P.t (devs G P)
  w P := playLaw E p (forced G (devs G P)) P
  pos P hP := playLaw_forced_ne_zero E p G P hP
  fin k := by
    by_cases hk : ∃ P0, P0 ∈ feasibleSet p ∧ R.κ' P0.t (devs G P0) = k
    · obtain ⟨P0, -, hP0⟩ := hk
      refine ne_top_of_le_ne_top (b := ∑' P, playLaw E p (forced G (devs G P0)) P) ?_ ?_
      · rw [PMF.tsum_coe]; exact ENNReal.one_ne_top
      · refine ENNReal.tsum_le_tsum fun P => ?_
        by_cases hP : P ∈ {P | P ∈ feasibleSet p ∧ R.κ' P.t (devs G P) = k}
        · rw [Set.indicator_of_mem hP]
          have := R.inj _ _ _ _ (hP.2.trans hP0.symm)
          rw [this]
        · rw [Set.indicator_of_notMem hP]; exact bot_le
    · have : ∀ P, ({P | P ∈ feasibleSet p ∧ R.κ' P.t (devs G P) = k}).indicator
          (fun P => playLaw E p (forced G (devs G P)) P) P = 0 := by
        intro P
        exact Set.indicator_of_notMem (s := {P | P ∈ feasibleSet p ∧ R.κ' P.t (devs G P) = k})
          (fun hP => hk ⟨P, hP⟩) _
      simp only [this, tsum_zero]; exact ENNReal.zero_ne_top

variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)

theorem genLex_S_cls (X : Set (Play Θ)) (t : ℕ) (s : Sig Θ) :
    (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) =
      ∑' P, (X ∩ (genLex E p G R).cls (R.κ' t s)).indicator
        (fun P => playLaw E p (forced G s) P) P := by
  unfold LexData.S
  refine tsum_congr fun P => ?_
  by_cases hP : P ∈ X ∩ (genLex E p G R).cls (R.κ' t s)
  · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP]
    have := R.inj _ _ _ _ hP.2.2
    simp only [genLex, this]
  · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP]

theorem mem_cls_iff (k : K) (P : Play Θ) :
    P ∈ (genLex E p G R).cls k ↔ P ∈ feasibleSet p ∧ R.κ' P.t (devs G P) = k := Iff.rfl

theorem pathProb_eq_zero_of (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ h : Hist Θ, h ≠ [] → (∃ x ∈ h, x.1 θ x.2 = 0) → pathProb G θ t h = 0 := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro hne; exact absurd rfl hne
  | append_singleton h y ih =>
    intro _ ⟨x, hx, hx0⟩
    by_cases hh : h = []
    · subst hh
      simp only [List.nil_append, List.mem_singleton] at hx
      subst hx
      simp [pathProb, stepProb, hx0]
    · rw [pathProb_append _ θ t h hh y]
      rcases List.mem_append.1 hx with hx | hx
      · rw [ih hh ⟨x, hx, hx0⟩]; simp
      · simp only [List.mem_singleton] at hx; subst hx; rw [hx0, mul_zero]

/-- the continuation law from a node with positive outcomes lives on the node -/
theorem nodeLaw_mem' (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) (hpt : p t ≠ 0) (hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0) {P : Play Θ}
    (hP : nodeLaw G θ t h P ≠ 0) : P ∈ nodeSet p θ t h := by
  obtain ⟨hθ, ht, hadd, hdisc⟩ := nodeLaw_support G θ t h hP
  obtain ⟨hpre, hl, hpos'⟩ := addRun_support G θ t _ h P.hs hadd
  refine ⟨⟨by rw [ht]; exact hpt, fun h0 => hne (List.prefix_nil.1 (h0 ▸ hpre)),
    by rw [ht]; omega, fun x hx => hθ ▸ hpos' hpos x hx, hwf _ _ _ hdisc⟩, hθ, ht, hpre⟩

theorem sum_node_nodeLaw (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) (hpt : p t ≠ 0) (hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0) :
    ∑' P, (nodeSet p θ t h).indicator (nodeLaw G θ t h) P = 1 := by
  rw [← PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply_eq_one_iff]
  intro P hP
  exact nodeLaw_mem' p G hwf hne hlen hpt hpos ((PMF.mem_support_iff _ _).1 hP)

/-- weight of a subset of a node in the node's first class -/
theorem genLex_S_sub_node {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ []) (hlen : h.length ≤ t + 1)
    (X : Set (Play Θ)) (hX : X ⊆ nodeSet p θ t h) :
    (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))) =
      ∑' P, X.indicator (fun P => playLaw E p (forced G (prefDevs G t h)) P) P := by
  rw [genLex_S_cls]
  refine tsum_congr fun P => ?_
  by_cases hPX : P ∈ X
  · rw [Set.indicator_of_mem hPX]
    by_cases hPc : P ∈ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
    · rw [Set.indicator_of_mem (show P ∈ X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
        from ⟨hPX, hPc⟩)]
    · rw [Set.indicator_of_notMem (show P ∉ X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
        from fun h' => hPc h'.2)]
      by_contra hc
      obtain ⟨hF, hθ, ht, hpre⟩ := hX hPX
      have hd := devs_of_support E p G θ t h hne hlen P hθ ht hpre (Ne.symm hc)
      exact hPc ⟨hF, by show R.κ' P.t (devs G P) = _; rw [hd, ht]⟩
  · rw [Set.indicator_of_notMem (show P ∉ X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))
      from fun h' => hPX h'.1), Set.indicator_of_notMem hPX]

theorem sum_node_playLaw (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) :
    ∑' P, (nodeSet p θ t h).indicator (fun P => playLaw E p (forced G (prefDevs G t h)) P) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h := by
  have hpt : ∀ P ∈ nodeSet p θ t h, playLaw E p (forced G (prefDevs G t h)) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h * nodeLaw G θ t h P := by
    intro P hP
    rw [playLaw_node E p _ θ t h hne hlen P hP.2.1 hP.2.2.1 hP.2.2.2, nodeLaw_forced_prefix]
  have : ∀ P, (nodeSet p θ t h).indicator (fun P => playLaw E p (forced G (prefDevs G t h)) P) P
      = E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (nodeSet p θ t h).indicator (nodeLaw G θ t h) P := by
    intro P
    by_cases hP : P ∈ nodeSet p θ t h
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP, hpt P hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  simp only [this]
  rw [ENNReal.tsum_mul_left]
  by_cases hpt0 : p t = 0
  · simp [hpt0]
  by_cases hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0
  · rw [sum_node_nodeLaw p G hwf hne hlen hpt0 hpos, mul_one]
  · push_neg at hpos
    rw [pathProb_eq_zero_of _ θ t h hne hpos]
    simp

/-- the weight of a node in its first class -/
theorem genLex_S_node (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t + 1) :
    (genLex E p G R).S (nodeSet p θ t h ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t h))) =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h := by
  rw [genLex_S_sub_node E p G R hne hlen _ subset_rfl, sum_node_playLaw E p G hwf hne hlen]

/-- the weight of a child node in the parent's first class -/
theorem genLex_S_child (hwf : WellFormed G) {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hlen : h.length ≤ t) (x : Experiment Θ × ℕ) :
    (genLex E p G R).S (nodeSet p θ t (h ++ [x]) ∩
        (genLex E p G R).cls (R.κ' t (prefDevs G t h))) =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (G.next t h (some x.1) * x.1 θ x.2) := by
  have hsub : nodeSet p θ t (h ++ [x]) ⊆ nodeSet p θ t h :=
    fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, (List.prefix_append h [x]).trans hQ.2.2.2⟩
  rw [genLex_S_sub_node E p G R hne (by omega) _ hsub]
  have hpt : ∀ P ∈ nodeSet p θ t (h ++ [x]), playLaw E p (forced G (prefDevs G t h)) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (G.next t h (some x.1) * x.1 θ x.2) * nodeLaw G θ t (h ++ [x]) P := by
    intro P hP
    rw [playLaw_node E p _ θ t h hne (by omega) P hP.2.1 hP.2.2.1
      ((List.prefix_append h [x]).trans hP.2.2.2), nodeLaw_forced_prefix,
      nodeLaw_child G θ t h hlen x P hP.2.1 hP.2.2.1 hP.2.2.2]
    ring
  have : ∀ P, (nodeSet p θ t (h ++ [x])).indicator
      (fun P => playLaw E p (forced G (prefDevs G t h)) P) P
      = E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h *
        (G.next t h (some x.1) * x.1 θ x.2) *
        (nodeSet p θ t (h ++ [x])).indicator (nodeLaw G θ t (h ++ [x])) P := by
    intro P
    by_cases hP : P ∈ nodeSet p θ t (h ++ [x])
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP, hpt P hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  simp only [this]
  rw [ENNReal.tsum_mul_left]
  by_cases hpt0 : p t = 0
  · simp [hpt0]
  by_cases hpos : ∀ y ∈ h ++ [x], y.1 θ y.2 ≠ 0
  · rw [sum_node_nodeLaw p G hwf (by simp) (by simp; omega) hpt0 hpos, mul_one]
  · push_neg at hpos
    obtain ⟨y, hy, hy0⟩ := hpos
    rcases List.mem_append.1 hy with hy | hy
    · rw [pathProb_eq_zero_of _ θ t h hne ⟨y, hy, hy0⟩]; simp
    · simp only [List.mem_singleton] at hy; subst hy; rw [hy0]; simp

end Infra

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 5: first classes and the transition conditions. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem ennreal_mul_div_self {a b : ENNReal} (h0 : a ≠ 0) (h1 : a ≠ ⊤) : a * b / a = b :=
  ((ENNReal.eq_div_iff h0 h1).2 rfl).symm

theorem forced_nil (G : SenderStrategy Θ) : forced G [] = G := by
  cases G
  simp [forced]

theorem stepProb_le_one (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) :
    ∀ (ys pre : Hist Θ), stepProb G θ t pre ys ≤ 1 := by
  intro ys
  induction ys with
  | nil => intro pre; simp [stepProb]
  | cons y ys ih =>
    intro pre
    simp only [stepProb]
    calc G.next t pre (some y.1) * y.1 θ y.2 * stepProb G θ t (pre ++ [y]) ys
        ≤ 1 * 1 * 1 := by
          gcongr
          · exact PMF.coe_le_one _ _
          · exact PMF.coe_le_one _ _
          · exact ih _
      _ = 1 := by simp

theorem pathProb_le_one (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    pathProb G θ t h ≤ 1 := by
  cases h with
  | nil => simp [pathProb]
  | cons x0 r =>
    simp only [pathProb]
    calc G.init x0.1 * x0.1 θ x0.2 * stepProb G θ t [x0] r ≤ 1 * 1 * 1 := by
          gcongr
          · exact PMF.coe_le_one _ _
          · exact PMF.coe_le_one _ _
          · exact stepProb_le_one _ _ _ _ _
      _ = 1 := by simp

theorem pathProb_ne_top (G : SenderStrategy Θ) (θ : Θ) (t : ℕ) (h : Hist Θ) :
    pathProb G θ t h ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pathProb_le_one G θ t h)

variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)

/-- the conditional law is a ratio of class weights once the first class is identified -/
theorem genLex_nu_eq (B C : Set (Play Θ)) (t : ℕ) (s : Sig Θ)
    (hmin : ∀ P ∈ B ∩ feasibleSet p, ∃ l, devs G P = s ++ l ∧ R.κ' P.t s = R.κ' t s)
    (hS : (genLex E p G R).S (B ∩ (genLex E p G R).cls (R.κ' t s)) ≠ 0) :
    (genLex E p G R).nu B C =
      (genLex E p G R).S (B ∩ C ∩ (genLex E p G R).cls (R.κ' t s)) /
        (genLex E p G R).S (B ∩ (genLex E p G R).cls (R.κ' t s)) := by
  have hex : ∃ P, P ∈ B ∩ (genLex E p G R).cls (R.κ' t s) := by
    by_contra hc
    push_neg at hc
    apply hS
    unfold LexData.S
    exact ENNReal.tsum_eq_zero.2 fun P => Set.indicator_of_notMem (hc P) _
  obtain ⟨P, hPB, hPc⟩ := hex
  have hB : (B ∩ feasibleSet p).Nonempty := ⟨P, hPB, hPc.1⟩
  have hkey : (genLex E p G R).key B hB = R.κ' t s := by
    apply LexData.key_eq
    · exact ⟨P, ⟨hPB, hPc.1⟩, hPc.2⟩
    · intro Q hQ
      obtain ⟨l, hl, hk⟩ := hmin Q hQ
      show R.κ' t s ≤ R.κ' Q.t (devs G Q)
      rw [hl, ← hk]
      rcases eq_or_ne l [] with h0 | h0
      · rw [h0, List.append_nil]
      · exact (R.mono _ _ _ h0).le
  rw [LexData.nu_eq _ B C hB, hkey]

theorem node_hmin {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ []) :
    ∀ P ∈ nodeSet p θ t h ∩ feasibleSet p,
      ∃ l, devs G P = prefDevs G t h ++ l ∧ R.κ' P.t (prefDevs G t h) = R.κ' t (prefDevs G t h) := by
  intro P hP
  obtain ⟨⟨hF, hθ, ht, ys, hys⟩, -⟩ := hP
  refine ⟨expDevs G t h ys ++ stopDevs G P.t P.hs ++ discDevs G P.t P.hs P.D, ?_, by rw [ht]⟩
  unfold devs
  rw [ht, ← hys, prefDevs_append G t h ys hne]
  simp only [List.append_assoc]

theorem node_W_ne_zero {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ [])
    (hN : (nodeSet p θ t h).Nonempty) :
    E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h ≠ 0 := by
  obtain ⟨Q, hQF, hQθ, hQt, hQpre⟩ := hN
  refine mul_ne_zero (mul_ne_zero (E.prior_pos θ) (hQt ▸ hQF.1)) ?_
  have := pathProb_forced_ne_zero G θ t h hne
    (fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQpre.subset hx)) [] (by simp)
  rwa [List.append_nil] at this

theorem node_W_ne_top {θ : Θ} {t : ℕ} {h : Hist Θ} :
    E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
    (pathProb_ne_top _ _ _ _)

theorem node_len {θ : Θ} {t : ℕ} {h : Hist Θ} (hN : (nodeSet p θ t h).Nonempty) :
    h.length ≤ t + 1 := by
  obtain ⟨Q, hQF, hQθ, hQt, hQpre⟩ := hN
  have := hQpre.length_le
  have := hQF.2.2.1
  omega

/-- `IsInduced.exp` for the generic lexicographic CPS -/
theorem genLex_exp (hwf : WellFormed G) (θ : Θ) (t : ℕ) (h : Hist Θ) (σ : Experiment Θ) (s : ℕ)
    (hne : h ≠ []) (hlen : h.length ≤ t) (hN : (nodeSet p θ t h).Nonempty) :
    (genLex E p G R).nu (nodeSet p θ t h) (nodeSet p θ t (h ++ [(σ, s)])) =
      G.next t h (some σ) * σ θ s := by
  have hS := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := h) hne (by omega)
  have hW0 := node_W_ne_zero E p G hne hN
  rw [genLex_nu_eq E p G R _ _ t (prefDevs G t h) (node_hmin p G R hne) (by rw [hS]; exact hW0)]
  have hsub : nodeSet p θ t h ∩ nodeSet p θ t (h ++ [(σ, s)]) = nodeSet p θ t (h ++ [(σ, s)]) :=
    Set.inter_eq_right.2
      (fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, (List.prefix_append h _).trans hQ.2.2.2⟩)
  rw [hsub, genLex_S_child E p G R hwf hne hlen, hS]
  exact ennreal_mul_div_self hW0 (node_W_ne_top E p G)

/-- the sum over a disclosure node of a function of the disclosed set -/
theorem tsum_discSet {θ : Θ} {t : ℕ} {hs : Hist Θ} (hpt : p t ≠ 0) (hne : hs ≠ [])
    (hlen : hs.length ≤ t + 1) (hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0) (f : Finset ℕ → ENNReal)
    (hf : ∀ D, f D ≠ 0 → D ⊆ Finset.Icc 1 (hs.length - 1)) :
    ∑' P, (discSet p θ t hs).indicator (fun P => f P.D) P = ∑' D, f D := by
  let g : Finset ℕ → Play Θ := fun D => ⟨θ, t, hs, D⟩
  have hg : Function.Injective g := fun D D' h => by simp only [g, Play.mk.injEq] at h; exact h.2.2.2
  rw [← hg.tsum_eq]
  · refine tsum_congr fun D => ?_
    by_cases hD : D ⊆ Finset.Icc 1 (hs.length - 1)
    · rw [Set.indicator_of_mem (show g D ∈ discSet p θ t hs from
        ⟨⟨hpt, hne, hlen, hpos, hD⟩, rfl, rfl, rfl⟩)]
    · rw [Set.indicator_of_notMem (show g D ∉ discSet p θ t hs from fun h' => hD h'.1.2.2.2.2)]
      by_contra hc
      exact hD (hf D (Ne.symm hc))
  · intro P hP
    have hPm : P ∈ discSet p θ t hs := by
      by_contra hc; exact hP (Set.indicator_of_notMem hc _)
    obtain ⟨-, hθ, ht, hhs⟩ := hPm
    refine ⟨P.D, ?_⟩
    obtain ⟨θ', t', hs', D'⟩ := P
    simp only at hθ ht hhs
    simp [g, hθ, ht, hhs]

/-- `IsInduced.stop` for the generic lexicographic CPS -/
theorem genLex_stop (hwf : WellFormed G) (θ : Θ) (t : ℕ) (h : Hist Θ)
    (hne : h ≠ []) (hlen : h.length ≤ t) (hN : (nodeSet p θ t h).Nonempty) :
    (genLex E p G R).nu (nodeSet p θ t h) (discSet p θ t h) = G.next t h none := by
  have hS := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := h) hne (by omega)
  have hW0 := node_W_ne_zero E p G hne hN
  rw [genLex_nu_eq E p G R _ _ t (prefDevs G t h) (node_hmin p G R hne) (by rw [hS]; exact hW0)]
  have hdsub : discSet p θ t h ⊆ nodeSet p θ t h :=
    fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1, by rw [hQ.2.2.2]⟩
  rw [Set.inter_eq_right.2 hdsub, genLex_S_sub_node E p G R hne (by omega) _ hdsub, hS]
  obtain ⟨Q, hQF, hQθ, hQt, hQpre⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hpos : ∀ x ∈ h, x.1 θ x.2 ≠ 0 := fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQpre.subset hx)
  have heq : ∀ P, (discSet p θ t h).indicator
      (fun P => playLaw E p (forced G (prefDevs G t h)) P) P =
      E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h * G.next t h none *
        (discSet p θ t h).indicator (fun P => G.disclose t h P.D) P := by
    intro P
    by_cases hP : P ∈ discSet p θ t h
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP,
        playLaw_node E p _ θ t h hne (by omega) P hP.2.1 hP.2.2.1 (by rw [hP.2.2.2]),
        nodeLaw_forced_prefix, nodeLaw_stop G θ t h hlen P hP.2.1 hP.2.2.1 hP.2.2.2]
      ring
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  simp only [heq]
  rw [ENNReal.tsum_mul_left, tsum_discSet p hpt hne (by omega) hpos _ (fun D hD => hwf _ _ _ hD),
    PMF.tsum_coe, mul_one]
  exact ennreal_mul_div_self hW0 (node_W_ne_top E p G)

end Infra

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 6: the root, initial and disclosure conditions. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)

theorem prefDevs_single (t : ℕ) (x0 : Experiment Θ × ℕ) :
    prefDevs G t [x0] = if G.init x0.1 = 0 then [(0, SAct.exp x0.1)] else [] := by
  simp [prefDevs, expDevs]

theorem pathProb_single (θ : Θ) (t : ℕ) (x0 : Experiment Θ × ℕ) :
    pathProb G θ t [x0] = G.init x0.1 * x0.1 θ x0.2 := by
  simp [pathProb, stepProb]

/-- support of the play law of `G` -/
theorem playLaw_support (hwf : WellFormed G) (P : Play Θ) (hP : playLaw E p G P ≠ 0) :
    P ∈ feasibleSet p ∧ devs G P = [] := by
  have hP' := hP
  rw [playLaw_apply] at hP'
  have hpt : p P.t ≠ 0 := fun h0 => hP' (by rw [h0]; simp)
  have hfh : G.fullHistLaw P.θ P.t P.hs ≠ 0 := fun h0 => hP' (by rw [h0]; simp)
  cases hhs : P.hs with
  | nil => rw [hhs, fullHistLaw_nil] at hfh; exact absurd rfl hfh
  | cons x0 r =>
    rw [hhs, fullHistLaw_cons] at hfh
    have hinit : G.init x0.1 ≠ 0 := fun h0 => hfh (by rw [h0]; simp)
    have hnat : x0.1 P.θ x0.2 ≠ 0 := fun h0 => hfh (by rw [h0]; simp)
    have hpre : [x0] <+: P.hs := by rw [hhs]; exact List.prefix_cons_inj x0 |>.2 (List.nil_prefix)
    have hlen : [x0].length ≤ P.t + 1 := by simp
    have hpd : prefDevs G P.t [x0] = [] := by rw [prefDevs_single]; simp [hinit]
    have hPL : playLaw E p (forced G (prefDevs G P.t [x0])) P ≠ 0 := by rw [hpd, forced_nil]; exact hP
    have hdev := devs_of_support E p G P.θ P.t [x0] (by simp) hlen P rfl rfl hpre hPL
    rw [playLaw_node E p G P.θ P.t [x0] (by simp) hlen P rfl rfl hpre] at hP
    have hN : nodeLaw G P.θ P.t [x0] P ≠ 0 := fun h0 => hP (by rw [h0, mul_zero])
    have hmem := nodeLaw_mem' p G hwf (by simp) hlen hpt
      (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hnat) hN
    exact ⟨hmem.1, hdev.trans hpd⟩

/-- the play law of `G` lives on the feasible plays -/
theorem sum_feasible_playLaw (hwf : WellFormed G) :
    ∑' P, (feasibleSet p).indicator (playLaw E p G) P = 1 := by
  rw [← PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply_eq_one_iff]
  intro P hP
  exact (playLaw_support E p G hwf P ((PMF.mem_support_iff _ _).1 hP)).1

/-- the marginal of the play law on `(θ, t)` -/
theorem sum_theta_t_playLaw (θ : Θ) (t : ℕ) :
    ∑' P, {P : Play Θ | P.θ = θ ∧ P.t = t}.indicator (playLaw E p G) P = E.prior θ * p t := by
  rw [← PMF.toOuterMeasure_apply]
  unfold playLaw
  rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single θ]
  · rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single t]
    · congr 1
      rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 ?_, mul_one]
      intro P hP
      simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hP
      obtain ⟨hs, -, D, -, rfl⟩ := hP
      exact ⟨rfl, rfl⟩
    · intro t' ht'
      rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2, mul_zero]
      rw [Set.disjoint_left]
      intro P hP hPS
      simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hP
      obtain ⟨hs, -, D, -, rfl⟩ := hP
      exact ht' hPS.2
  · intro θ' hθ'
    rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2, mul_zero]
    rw [Set.disjoint_left]
    intro P hP hPS
    simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hP
    obtain ⟨t', -, hs, -, D, -, rfl⟩ := hP
    exact hθ' hPS.1

theorem sum_root_node (hwf : WellFormed G) (θ : Θ) (t : ℕ) :
    ∑' P, (nodeSet p θ t []).indicator (playLaw E p G) P = E.prior θ * p t := by
  rw [← sum_theta_t_playLaw E p G θ t]
  refine tsum_congr fun P => ?_
  by_cases hP : P ∈ nodeSet p θ t []
  · rw [Set.indicator_of_mem hP, Set.indicator_of_mem (show P ∈ {P : Play Θ | P.θ = θ ∧ P.t = t}
      from ⟨hP.2.1, hP.2.2.1⟩)]
  · rw [Set.indicator_of_notMem hP]
    by_cases hS : P ∈ {P : Play Θ | P.θ = θ ∧ P.t = t}
    · rw [Set.indicator_of_mem hS]
      by_contra hc
      exact hP ⟨(playLaw_support E p G hwf P (Ne.symm hc)).1, hS.1, hS.2, List.nil_prefix⟩
    · rw [Set.indicator_of_notMem hS]

/-- weight of a set of feasible plays in the root class -/
theorem genLex_S_root (hwf : WellFormed G) (t : ℕ) (B : Set (Play Θ)) (hB : B ⊆ feasibleSet p) :
    (genLex E p G R).S (B ∩ (genLex E p G R).cls (R.κ' t [])) =
      ∑' P, B.indicator (playLaw E p G) P := by
  rw [genLex_S_cls, forced_nil]
  refine tsum_congr fun P => ?_
  by_cases hPB : P ∈ B
  · rw [Set.indicator_of_mem hPB]
    by_cases hPc : P ∈ (genLex E p G R).cls (R.κ' t [])
    · rw [Set.indicator_of_mem (show P ∈ B ∩ (genLex E p G R).cls (R.κ' t []) from ⟨hPB, hPc⟩)]
    · rw [Set.indicator_of_notMem (show P ∉ B ∩ (genLex E p G R).cls (R.κ' t []) from
        fun h' => hPc h'.2)]
      by_contra hc
      have hs := (playLaw_support E p G hwf P (Ne.symm hc)).2
      exact hPc ⟨hB hPB, by
        show R.κ' P.t (devs G P) = _
        rw [hs]; exact R.share _ _ _ (by simp)⟩
  · rw [Set.indicator_of_notMem (show P ∉ B ∩ (genLex E p G R).cls (R.κ' t []) from
      fun h' => hPB h'.1), Set.indicator_of_notMem hPB]

theorem root_hmin (B : Set (Play Θ)) (t : ℕ) :
    ∀ P ∈ B ∩ feasibleSet p, ∃ l, devs G P = [] ++ l ∧ R.κ' P.t [] = R.κ' t [] :=
  fun P _ => ⟨devs G P, rfl, R.share _ _ _ (by simp)⟩

/-- `IsInduced.root` -/
theorem genLex_root (hwf : WellFormed G) (θ : Θ) (t : ℕ) :
    (genLex E p G R).nu (feasibleSet p) (nodeSet p θ t []) = E.prior θ * p t := by
  have hS1 := genLex_S_root E p G R hwf t (feasibleSet p) subset_rfl
  rw [sum_feasible_playLaw E p G hwf] at hS1
  rw [genLex_nu_eq E p G R _ _ t [] (root_hmin p G R _ t) (by rw [hS1]; exact one_ne_zero), hS1,
    div_one, show feasibleSet p ∩ nodeSet p θ t [] = nodeSet p θ t [] from
      Set.inter_eq_right.2 (fun P hP => hP.1),
    genLex_S_root E p G R hwf t _ (fun P hP => hP.1), sum_root_node E p G hwf]

/-- `IsInduced.init` -/
theorem genLex_init (hwf : WellFormed G) (θ : Θ) (t : ℕ) (σ₀ : Experiment Θ) (s₀ : ℕ)
    (hN : (nodeSet p θ t []).Nonempty) :
    (genLex E p G R).nu (nodeSet p θ t []) (nodeSet p θ t [(σ₀, s₀)]) = G.init σ₀ * σ₀ θ s₀ := by
  obtain ⟨Q, hQF, hQθ, hQt, -⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hS1 := genLex_S_root E p G R hwf t (nodeSet p θ t []) (fun P hP => hP.1)
  rw [sum_root_node E p G hwf] at hS1
  have hW : E.prior θ * p t ≠ 0 := mul_ne_zero (E.prior_pos θ) hpt
  have hWt : E.prior θ * p t ≠ ⊤ := ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [genLex_nu_eq E p G R _ _ t [] (root_hmin p G R _ t) (by rw [hS1]; exact hW), hS1]
  have hsub : nodeSet p θ t [] ∩ nodeSet p θ t [(σ₀, s₀)] = nodeSet p θ t [(σ₀, s₀)] :=
    Set.inter_eq_right.2 (fun P hP => ⟨hP.1, hP.2.1, hP.2.2.1, List.nil_prefix⟩)
  rw [hsub]
  by_cases hinit : G.init σ₀ = 0
  · have h0 : nodeSet p θ t [(σ₀, s₀)] ∩ (genLex E p G R).cls (R.κ' t []) = ∅ := by
      ext P
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hP hPc
      have hd := R.inj _ _ _ _ hPc.2
      obtain ⟨-, -, ht, ys, hys⟩ := hP
      unfold devs at hd
      rw [← hys, List.singleton_append, ← List.singleton_append,
        prefDevs_append G _ [(σ₀, s₀)] ys (by simp), prefDevs_single] at hd
      simp [hinit] at hd
    rw [LexData.S_empty_of _ h0, hinit, zero_mul, ENNReal.zero_div]
  · have hpd : prefDevs G t [(σ₀, s₀)] = [] := by rw [prefDevs_single]; simp [hinit]
    have hS2 := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := [(σ₀, s₀)]) (by simp) (by simp)
    rw [hpd, forced_nil, pathProb_single] at hS2
    rw [hS2]
    exact ennreal_mul_div_self hW hWt

/-- the forced law at a disclosure node -/
theorem playLaw_at_disc (s : Sig Θ) (θ : Θ) (t : ℕ) (hs : Hist Θ) (hne : hs ≠ [])
    (hlen : hs.length ≤ t + 1) (P : Play Θ) (hθ : P.θ = θ) (ht : P.t = t) (hP : P.hs = hs) :
    playLaw E p (forced G s) P = E.prior θ * p t * pathProb (forced G s) θ t hs *
      (if hs.length ≤ t then (forced G s).next t hs none else 1) *
      (forced G s).disclose t hs P.D := by
  rw [playLaw_node E p _ θ t hs hne hlen P hθ ht (by rw [hP])]
  split_ifs with hl
  · rw [nodeLaw_stop _ θ t hs hl P hθ ht hP]; ring
  · rw [nodeLaw_full _ θ t hs (by omega) P hθ ht hP]; ring

/-- the stop factor of the disclosure class is positive -/
theorem stopF_ne_zero (t : ℕ) (hs : Hist Θ) (l : Sig Θ) (hl : ∀ e ∈ l, ∀ σ, e ≠ (hs.length, SAct.exp σ))
    (hl' : ∀ e ∈ l, e ≠ (hs.length, SAct.stop)) :
    (if hs.length ≤ t then (forced G (prefDevs G t hs ++ stopDevs G t hs ++ l)).next t hs none
      else 1) ≠ 0 := by
  split_ifs with hlen
  · have hpre := prefDevs_pos G t hs
    have hnoexp : ∀ σ, (hs.length, SAct.exp σ) ∉ prefDevs G t hs ++ stopDevs G t hs ++ l := by
      intro σ hσ
      simp only [List.mem_append] at hσ
      rcases hσ with (h1 | h1) | h1
      · have := hpre _ h1; simp at this
      · simp [stopDevs] at h1
      · exact hl _ h1 σ rfl
    by_cases hn : G.next t hs none = 0
    · rw [forced_next_stop G _ t hs ?_ hnoexp]
      · simp
      · simp [stopDevs, hn, hlen]
    · rw [forced_next_nostop G _ t hs ?_ hnoexp]
      · exact hn
      · intro h1
        simp only [List.mem_append] at h1
        rcases h1 with (h1 | h1) | h1
        · have := hpre _ h1; simp at this
        · simp [stopDevs, hn] at h1
        · exact hl' _ h1 rfl
  · exact one_ne_zero

theorem disc_hmin (θ : Θ) (t : ℕ) (hs : Hist Θ) :
    ∀ P ∈ discSet p θ t hs ∩ feasibleSet p, ∃ l,
      devs G P = (prefDevs G t hs ++ stopDevs G t hs) ++ l ∧
        R.κ' P.t (prefDevs G t hs ++ stopDevs G t hs) =
          R.κ' t (prefDevs G t hs ++ stopDevs G t hs) := by
  intro P hP
  obtain ⟨⟨-, -, ht, hhs⟩, -⟩ := hP
  exact ⟨discDevs G t hs P.D, by unfold devs; rw [ht, hhs], by rw [ht]⟩

/-- the weight of (part of) a disclosure node in its first class -/
theorem genLex_S_disc (θ : Θ) (t : ℕ) (hs : Hist Θ) (hne : hs ≠ []) (hlen : hs.length ≤ t + 1)
    (X : Set (Play Θ)) (hX : X ⊆ discSet p θ t hs) :
    (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t (prefDevs G t hs ++ stopDevs G t hs))) =
      ∑' P, X.indicator (fun P => E.prior θ * p t *
        pathProb (forced G (prefDevs G t hs ++ stopDevs G t hs)) θ t hs *
        (if hs.length ≤ t then (forced G (prefDevs G t hs ++ stopDevs G t hs)).next t hs none
          else 1) * G.disclose t hs P.D) P := by
  rw [genLex_S_cls]
  have hfd : (forced G (prefDevs G t hs ++ stopDevs G t hs)).disclose t hs = G.disclose t hs := by
    apply forced_disc_of
    intro D hD
    have hpre := prefDevs_pos G t hs
    simp only [List.mem_append] at hD
    rcases hD with h1 | h1
    · have := hpre _ h1; simp at this
    · simp [stopDevs] at h1
  refine tsum_congr fun P => ?_
  by_cases hPX : P ∈ X
  · obtain ⟨hF, hθ, ht, hP⟩ := hX hPX
    rw [Set.indicator_of_mem hPX]
    rw [← hfd, ← playLaw_at_disc E p G _ θ t hs hne hlen P hθ ht hP]
    by_cases hPc : P ∈ (genLex E p G R).cls (R.κ' t (prefDevs G t hs ++ stopDevs G t hs))
    · rw [Set.indicator_of_mem (show P ∈ X ∩ _ from ⟨hPX, hPc⟩)]
    · rw [Set.indicator_of_notMem (show P ∉ X ∩ _ from fun h' => hPc h'.2)]
      by_contra hc
      have hd := devs_of_support_disc E p G θ t hs hne hlen P hθ ht hP (Ne.symm hc)
      exact hPc ⟨hF, by show R.κ' P.t (devs G P) = _; rw [hd, ht]⟩
  · rw [Set.indicator_of_notMem (show P ∉ X ∩ _ from fun h' => hPX h'.1),
      Set.indicator_of_notMem hPX]

/-- `IsInduced.disc` -/
theorem genLex_disc (hwf : WellFormed G) (θ : Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ)
    (hN : (discSet p θ t hs).Nonempty) :
    (genLex E p G R).nu (discSet p θ t hs) (leafSet p θ t hs D) = G.disclose t hs D := by
  obtain ⟨Q, hQF, hQθ, hQt, hQhs⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hne : hs ≠ [] := hQhs ▸ hQF.2.1
  have hlen : hs.length ≤ t + 1 := hQhs ▸ hQt ▸ hQF.2.2.1
  have hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0 := fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQhs ▸ hx)
  set s1 := prefDevs G t hs ++ stopDevs G t hs
  set W := E.prior θ * p t * pathProb (forced G s1) θ t hs *
    (if hs.length ≤ t then (forced G s1).next t hs none else 1) with hWdef
  have hW0 : W ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (E.prior_pos θ) hpt) ?_) ?_
    · have := pathProb_forced_ne_zero G θ t hs hne hpos (stopDevs G t hs) (by
        intro e he; simp [stopDevs] at he; rw [he.2])
      exact this
    · have := stopF_ne_zero G t hs [] (by simp) (by simp)
      simpa using this
  have hWt : W ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)) (pathProb_ne_top _ _ _ _)) ?_
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.one_ne_top
  have hS1 := genLex_S_disc E p G R θ t hs hne hlen _ subset_rfl
  have hsum : ∀ X : Set (Play Θ), X ⊆ discSet p θ t hs →
      ∑' P, X.indicator (fun P => W * G.disclose t hs P.D) P =
        W * ∑' P, X.indicator (fun P => G.disclose t hs P.D) P := by
    intro X _
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ X
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  rw [hsum _ subset_rfl, tsum_discSet p hpt hne hlen hpos _ (fun D hD => hwf _ _ _ hD),
    PMF.tsum_coe, mul_one] at hS1
  rw [genLex_nu_eq E p G R _ _ t s1 (disc_hmin p G R θ t hs) (by rw [hS1]; exact hW0), hS1]
  have hleaf : discSet p θ t hs ∩ leafSet p θ t hs D ⊆ discSet p θ t hs := Set.inter_subset_left
  rw [genLex_S_disc E p G R θ t hs hne hlen _ hleaf, hsum _ hleaf]
  have : ∑' P, (discSet p θ t hs ∩ leafSet p θ t hs D).indicator
      (fun P => G.disclose t hs P.D) P =
      ∑' P, (discSet p θ t hs).indicator
        (fun P => if P.D = D then G.disclose t hs P.D else 0) P := by
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ discSet p θ t hs
    · rw [Set.indicator_of_mem hP]
      by_cases hD : P.D = D
      · rw [if_pos hD, Set.indicator_of_mem (show P ∈ discSet p θ t hs ∩ leafSet p θ t hs D from
          ⟨hP, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, hD⟩)]
      · rw [if_neg hD, Set.indicator_of_notMem (show P ∉ discSet p θ t hs ∩ leafSet p θ t hs D
          from fun h' => hD h'.2.2.2.2.2)]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem (show P ∉ discSet p θ t hs ∩ _
        from fun h' => hP h'.1)]
  rw [this, tsum_discSet p hpt hne hlen hpos (fun D' => if D' = D then G.disclose t hs D' else 0) (by
    intro D' hD'
    split_ifs at hD' with h1
    · exact hwf _ _ _ hD'
    · exact absurd rfl hD')]
  rw [tsum_ite_eq]
  exact ennreal_mul_div_self hW0 hWt

end Infra

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 7: the odds conditions and the induced CPS. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

theorem oddsCond_of {ν : ConditionalLaw (Play Θ)} {X Y X' Y' : Set (Play Θ)}
    {qx qy a b a' b' : ENNReal} (h1 : ν (X ∪ Y) X = a / (a + b)) (h2 : ν (X ∪ Y) Y = b / (a + b))
    (h3 : ν (X' ∪ Y') X' = a' / (a' + b')) (h4 : ν (X' ∪ Y') Y' = b' / (a' + b'))
    (hc : a' * qy * b = b' * qx * a) : OddsCond ν X Y X' Y' qx qy := by
  unfold OddsCond
  rw [h1, h2, h3, h4]
  simp only [div_eq_mul_inv]
  calc a' * (a' + b')⁻¹ * qy * (b * (a + b)⁻¹)
      = (a' * qy * b) * ((a' + b')⁻¹ * (a + b)⁻¹) := by ring
    _ = (b' * qx * a) * ((a' + b')⁻¹ * (a + b)⁻¹) := by rw [hc]
    _ = b' * (a' + b')⁻¹ * qx * (a * (a + b)⁻¹) := by ring

theorem oddsCond_self (ν : ConditionalLaw (Play Θ)) (X X' : Set (Play Θ)) (q : ENNReal) :
    OddsCond ν X X X' X' q q := rfl

theorem pathProb_cross (G G' : SenderStrategy Θ) (θ θ' : Θ) (t : ℕ) :
    ∀ h : Hist Θ, pathProb G θ t h * pathProb G' θ' t h =
      pathProb G θ' t h * pathProb G' θ t h := by
  intro h
  induction h using List.reverseRecOn with
  | nil => simp [pathProb]
  | append_singleton h y ih =>
    by_cases hh : h = []
    · subst hh
      simp only [List.nil_append, pathProb_single]
      ring
    · rw [pathProb_append _ θ t h hh, pathProb_append _ θ' t h hh, pathProb_append _ θ' t h hh,
        pathProb_append _ θ t h hh]
      calc pathProb G θ t h * G.next t h (some y.1) * y.1 θ y.2 *
            (pathProb G' θ' t h * G'.next t h (some y.1) * y.1 θ' y.2)
          = (pathProb G θ t h * pathProb G' θ' t h) *
              (G.next t h (some y.1) * G'.next t h (some y.1) * y.1 θ y.2 * y.1 θ' y.2) := by ring
        _ = (pathProb G θ' t h * pathProb G' θ t h) *
              (G.next t h (some y.1) * G'.next t h (some y.1) * y.1 θ y.2 * y.1 θ' y.2) := by
            rw [ih]
        _ = _ := by ring

variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)

theorem genLex_S_union (X Y C : Set (Play Θ)) (hXY : Disjoint X Y) :
    (genLex E p G R).S ((X ∪ Y) ∩ C) = (genLex E p G R).S (X ∩ C) + (genLex E p G R).S (Y ∩ C) := by
  unfold LexData.S
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun P => ?_
  rw [Set.union_inter_distrib_right, Set.indicator_union_of_disjoint]
  exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left hXY

theorem nu_of_empty (B C : Set (Play Θ)) (hB : ¬ (B ∩ feasibleSet p).Nonempty) :
    (genLex E p G R).nu B C = 0 := by
  unfold LexData.nu; rw [dif_neg hB]

theorem genLex_pair (X Y : Set (Play Θ)) (hXY : Disjoint X Y) (t : ℕ) (s : Sig Θ)
    (hmin : ∀ P ∈ (X ∪ Y) ∩ feasibleSet p, ∃ l, devs G P = s ++ l ∧ R.κ' P.t s = R.κ' t s)
    (hS : (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) +
      (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s)) ≠ 0) :
    (genLex E p G R).nu (X ∪ Y) X = (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) /
        ((genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) +
          (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s))) ∧
    (genLex E p G R).nu (X ∪ Y) Y = (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s)) /
        ((genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) +
          (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s))) := by
  have hU := genLex_S_union E p G R X Y ((genLex E p G R).cls (R.κ' t s)) hXY
  rw [← hU] at hS
  rw [genLex_nu_eq E p G R _ _ t s hmin hS, genLex_nu_eq E p G R _ _ t s hmin hS, hU,
    Set.inter_eq_right.2 Set.subset_union_left, Set.inter_eq_right.2 Set.subset_union_right]
  exact ⟨rfl, rfl⟩

/-- the odds condition from the weights of two pairs of sets -/
theorem genLex_odds (X Y X' Y' : Set (Play Θ)) (qx qy : ENNReal) (hXY : Disjoint X Y)
    (hXY' : Disjoint X' Y') (t t' : ℕ) (s s' : Sig Θ)
    (hmin : ∀ P ∈ (X ∪ Y) ∩ feasibleSet p, ∃ l, devs G P = s ++ l ∧ R.κ' P.t s = R.κ' t s)
    (hmin' : ∀ P ∈ (X' ∪ Y') ∩ feasibleSet p, ∃ l, devs G P = s' ++ l ∧ R.κ' P.t s' = R.κ' t' s')
    (a b a' b' : ENNReal)
    (ha : (genLex E p G R).S (X ∩ (genLex E p G R).cls (R.κ' t s)) = a)
    (hb : (genLex E p G R).S (Y ∩ (genLex E p G R).cls (R.κ' t s)) = b)
    (ha' : (genLex E p G R).S (X' ∩ (genLex E p G R).cls (R.κ' t' s')) = a')
    (hb' : (genLex E p G R).S (Y' ∩ (genLex E p G R).cls (R.κ' t' s')) = b')
    (hne : ((X ∪ Y) ∩ feasibleSet p).Nonempty → a + b ≠ 0)
    (hne' : ((X' ∪ Y') ∩ feasibleSet p).Nonempty → a' + b' ≠ 0)
    (hc : a' * qy * b = b' * qx * a) : OddsCond (genLex E p G R).nu X Y X' Y' qx qy := by
  by_cases h1 : ((X ∪ Y) ∩ feasibleSet p).Nonempty
  · by_cases h2 : ((X' ∪ Y') ∩ feasibleSet p).Nonempty
    · obtain ⟨e1, e2⟩ := genLex_pair E p G R X Y hXY t s hmin (by rw [ha, hb]; exact hne h1)
      have hS' := hne' h2
      rw [← ha', ← hb'] at hS'
      obtain ⟨e3, e4⟩ := genLex_pair E p G R X' Y' hXY' t' s' hmin' hS'
      rw [ha, hb] at e1 e2
      rw [ha', hb'] at e3 e4
      exact oddsCond_of e1 e2 e3 e4 hc
    · unfold OddsCond
      rw [nu_of_empty E p G R _ _ h2, nu_of_empty E p G R _ _ h2]
      simp
  · unfold OddsCond
    rw [nu_of_empty E p G R _ _ h1, nu_of_empty E p G R _ _ h1]
    simp

theorem node_disjoint {θ θ' : Θ} (hθ : θ ≠ θ') (t : ℕ) (h h' : Hist Θ) :
    Disjoint (nodeSet p θ t h) (nodeSet p θ' t h') :=
  Set.disjoint_left.2 fun P hP hP' => hθ (hP.2.1.symm.trans hP'.2.1)

theorem nodeW_of_mem {θ : Θ} {t : ℕ} {h : Hist Θ} (hne : h ≠ []) {P : Play Θ}
    (hP : P ∈ nodeSet p θ t h) :
    E.prior θ * p t * pathProb (forced G (prefDevs G t h)) θ t h ≠ 0 :=
  node_W_ne_zero E p G hne ⟨P, hP⟩

/-- `IsInduced.odds_exp` -/
theorem genLex_odds_exp (hwf : WellFormed G) (θ θ' : Θ) (t : ℕ) (h : Hist Θ) (σ : Experiment Θ)
    (s : ℕ) (hne : h ≠ []) (hlen : h.length ≤ t) :
    OddsCond (genLex E p G R).nu (nodeSet p θ t h) (nodeSet p θ' t h)
      (nodeSet p θ t (h ++ [(σ, s)])) (nodeSet p θ' t (h ++ [(σ, s)])) (σ θ s) (σ θ' s) := by
  by_cases hθ : θ = θ'
  · subst hθ; exact oddsCond_self _ _ _ _
  have hne' : h ++ [(σ, s)] ≠ [] := by simp
  have hmin : ∀ P ∈ (nodeSet p θ t h ∪ nodeSet p θ' t h) ∩ feasibleSet p,
      ∃ l, devs G P = prefDevs G t h ++ l ∧ R.κ' P.t (prefDevs G t h) = R.κ' t (prefDevs G t h) := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
  have hmin' : ∀ P ∈ (nodeSet p θ t (h ++ [(σ, s)]) ∪ nodeSet p θ' t (h ++ [(σ, s)])) ∩
      feasibleSet p, ∃ l, devs G P = prefDevs G t (h ++ [(σ, s)]) ++ l ∧
        R.κ' P.t (prefDevs G t (h ++ [(σ, s)])) = R.κ' t (prefDevs G t (h ++ [(σ, s)])) := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R hne' P ⟨hP, hF⟩
    · exact node_hmin p G R hne' P ⟨hP, hF⟩
  refine genLex_odds E p G R _ _ _ _ _ _ (node_disjoint p hθ t h h)
    (node_disjoint p hθ t _ _) t t _ _ hmin hmin' _ _ _ _
    (genLex_S_node E p G R hwf hne (by omega)) (genLex_S_node E p G R hwf hne (by omega))
    (genLex_S_node E p G R hwf hne' (by simp; omega))
    (genLex_S_node E p G R hwf hne' (by simp; omega)) ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).1
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => nodeW_of_mem E p G hne' hP (add_eq_zero.1 h0).1
    · exact fun h0 => nodeW_of_mem E p G hne' hP (add_eq_zero.1 h0).2
  · rw [pathProb_append _ θ t h hne, pathProb_append _ θ' t h hne]
    dsimp only
    have hc := pathProb_cross (forced G (prefDevs G t (h ++ [(σ, s)])))
      (forced G (prefDevs G t h)) θ θ' t h
    set n := (forced G (prefDevs G t (h ++ [(σ, s)]))).next t h (some σ)
    calc E.prior θ * p t * (pathProb (forced G (prefDevs G t (h ++ [(σ, s)]))) θ t h * n * σ θ s) *
          σ θ' s * (E.prior θ' * p t * pathProb (forced G (prefDevs G t h)) θ' t h)
        = (E.prior θ * E.prior θ' * p t * p t * n * σ θ s * σ θ' s) *
            (pathProb (forced G (prefDevs G t (h ++ [(σ, s)]))) θ t h *
              pathProb (forced G (prefDevs G t h)) θ' t h) := by ring
      _ = (E.prior θ * E.prior θ' * p t * p t * n * σ θ s * σ θ' s) *
            (pathProb (forced G (prefDevs G t (h ++ [(σ, s)]))) θ' t h *
              pathProb (forced G (prefDevs G t h)) θ t h) := by rw [hc]
      _ = _ := by ring

end Infra

end SelectiveDisclosure


/-! Generic lexicographic CPS, part 8: the remaining odds conditions, and every well-formed sender
strategy induces a CPS. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace Infra

open Play

universe u

variable {Θ : Type u} {A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]

variable {K : Type*} [LinearOrder K] [WellFoundedLT K]
variable (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ) (R : GenRank Θ K)

/-- the weight of a disclosure node in its first class -/
noncomputable def discW (θ : Θ) (t : ℕ) (hs : Hist Θ) : ENNReal :=
  E.prior θ * p t * pathProb (forced G (prefDevs G t hs ++ stopDevs G t hs)) θ t hs *
    (if hs.length ≤ t then (forced G (prefDevs G t hs ++ stopDevs G t hs)).next t hs none else 1)

theorem genLex_S_disc_full (hwf : WellFormed G) (θ : Θ) (t : ℕ) (hs : Hist Θ) (hne : hs ≠ [])
    (hlen : hs.length ≤ t + 1) :
    (genLex E p G R).S (discSet p θ t hs ∩
        (genLex E p G R).cls (R.κ' t (prefDevs G t hs ++ stopDevs G t hs))) =
      discW E p G θ t hs := by
  rw [genLex_S_disc E p G R θ t hs hne hlen _ subset_rfl]
  have hsum : ∑' P, (discSet p θ t hs).indicator (fun P => discW E p G θ t hs *
      G.disclose t hs P.D) P = discW E p G θ t hs *
        ∑' P, (discSet p θ t hs).indicator (fun P => G.disclose t hs P.D) P := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ discSet p θ t hs
    · rw [Set.indicator_of_mem hP, Set.indicator_of_mem hP]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem hP, mul_zero]
  unfold discW at hsum ⊢
  rw [hsum]
  by_cases hpt : p t = 0
  · simp [hpt]
  by_cases hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0
  · rw [tsum_discSet p hpt hne hlen hpos _ (fun D hD => hwf _ _ _ hD), PMF.tsum_coe, mul_one]
  · push_neg at hpos
    rw [pathProb_eq_zero_of _ θ t hs hne hpos]
    simp

theorem discW_ne_zero (θ : Θ) (t : ℕ) (hs : Hist Θ) (hN : (discSet p θ t hs).Nonempty) :
    discW E p G θ t hs ≠ 0 := by
  obtain ⟨Q, hQF, hQθ, hQt, hQhs⟩ := hN
  have hpt : p t ≠ 0 := hQt ▸ hQF.1
  have hne : hs ≠ [] := hQhs ▸ hQF.2.1
  have hpos : ∀ x ∈ hs, x.1 θ x.2 ≠ 0 := fun x hx => hQθ ▸ hQF.2.2.2.1 x (hQhs ▸ hx)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (E.prior_pos θ) hpt) ?_) ?_
  · exact pathProb_forced_ne_zero G θ t hs hne hpos (stopDevs G t hs) (by
      intro e he; simp [stopDevs] at he; rw [he.2])
  · have := stopF_ne_zero G t hs [] (by simp) (by simp)
    simpa using this

theorem disc_disjoint {θ θ' : Θ} (hθ : θ ≠ θ') (t : ℕ) (hs : Hist Θ) :
    Disjoint (discSet p θ t hs) (discSet p θ' t hs) :=
  Set.disjoint_left.2 fun P hP hP' => hθ (hP.2.1.symm.trans hP'.2.1)

/-- `IsInduced.odds_stop` -/
theorem genLex_odds_stop (hwf : WellFormed G) (θ θ' : Θ) (t : ℕ) (h : Hist Θ) (hne : h ≠ [])
    (hlen : h.length ≤ t) :
    OddsCond (genLex E p G R).nu (nodeSet p θ t h) (nodeSet p θ' t h) (discSet p θ t h)
      (discSet p θ' t h) 1 1 := by
  by_cases hθ : θ = θ'
  · subst hθ; exact oddsCond_self _ _ _ _
  have hmin : ∀ P ∈ (nodeSet p θ t h ∪ nodeSet p θ' t h) ∩ feasibleSet p,
      ∃ l, devs G P = prefDevs G t h ++ l ∧ R.κ' P.t (prefDevs G t h) = R.κ' t (prefDevs G t h) := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
    · exact node_hmin p G R hne P ⟨hP, hF⟩
  have hmin' : ∀ P ∈ (discSet p θ t h ∪ discSet p θ' t h) ∩ feasibleSet p, ∃ l,
      devs G P = (prefDevs G t h ++ stopDevs G t h) ++ l ∧
        R.κ' P.t (prefDevs G t h ++ stopDevs G t h) = R.κ' t (prefDevs G t h ++ stopDevs G t h) := by
    rintro P ⟨hP | hP, hF⟩
    · exact disc_hmin p G R θ t h P ⟨hP, hF⟩
    · exact disc_hmin p G R θ' t h P ⟨hP, hF⟩
  refine genLex_odds E p G R _ _ _ _ _ _ (node_disjoint p hθ t h h)
    (disc_disjoint p hθ t h) t t _ _ hmin hmin' _ _ _ _
    (genLex_S_node E p G R hwf hne (by omega)) (genLex_S_node E p G R hwf hne (by omega))
    (genLex_S_disc_full E p G R hwf θ t h hne (by omega))
    (genLex_S_disc_full E p G R hwf θ' t h hne (by omega)) ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).1
    · exact fun h0 => nodeW_of_mem E p G hne hP (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => discW_ne_zero E p G θ t h ⟨P, hP⟩ (add_eq_zero.1 h0).1
    · exact fun h0 => discW_ne_zero E p G θ' t h ⟨P, hP⟩ (add_eq_zero.1 h0).2
  · unfold discW
    have hc := pathProb_cross (forced G (prefDevs G t h ++ stopDevs G t h))
      (forced G (prefDevs G t h)) θ θ' t h
    set F := (if h.length ≤ t then (forced G (prefDevs G t h ++ stopDevs G t h)).next t h none
      else 1)
    calc E.prior θ * p t * pathProb (forced G (prefDevs G t h ++ stopDevs G t h)) θ t h * F * 1 *
          (E.prior θ' * p t * pathProb (forced G (prefDevs G t h)) θ' t h)
        = (E.prior θ * E.prior θ' * p t * p t * F) *
            (pathProb (forced G (prefDevs G t h ++ stopDevs G t h)) θ t h *
              pathProb (forced G (prefDevs G t h)) θ' t h) := by ring
      _ = (E.prior θ * E.prior θ' * p t * p t * F) *
            (pathProb (forced G (prefDevs G t h ++ stopDevs G t h)) θ' t h *
              pathProb (forced G (prefDevs G t h)) θ t h) := by rw [hc]
      _ = _ := by ring

/-- `IsInduced.odds_disc` -/
theorem genLex_odds_disc (hwf : WellFormed G) (θ θ' : Θ) (t : ℕ) (hs : Hist Θ) (D : Finset ℕ) :
    OddsCond (genLex E p G R).nu (discSet p θ t hs) (discSet p θ' t hs) (leafSet p θ t hs D)
      (leafSet p θ' t hs D) 1 1 := by
  by_cases hθ : θ = θ'
  · subst hθ; exact oddsCond_self _ _ _ _
  by_cases hok : hs ≠ [] ∧ hs.length ≤ t + 1
  swap
  · have h0 : ¬ ((discSet p θ t hs ∪ discSet p θ' t hs) ∩ feasibleSet p).Nonempty := by
      rintro ⟨P, hP | hP, hF⟩
      · exact hok ⟨hP.2.2.2 ▸ hF.2.1, hP.2.2.2 ▸ hP.2.2.1 ▸ hF.2.2.1⟩
      · exact hok ⟨hP.2.2.2 ▸ hF.2.1, hP.2.2.2 ▸ hP.2.2.1 ▸ hF.2.2.1⟩
    unfold OddsCond
    rw [nu_of_empty E p G R _ _ h0, nu_of_empty E p G R _ _ h0]
    simp
  obtain ⟨hne, hlen⟩ := hok
  set s1 := prefDevs G t hs ++ stopDevs G t hs
  set s2 := s1 ++ discDevs G t hs D
  have hmin : ∀ P ∈ (discSet p θ t hs ∪ discSet p θ' t hs) ∩ feasibleSet p, ∃ l,
      devs G P = s1 ++ l ∧ R.κ' P.t s1 = R.κ' t s1 := by
    rintro P ⟨hP | hP, hF⟩
    · exact disc_hmin p G R θ t hs P ⟨hP, hF⟩
    · exact disc_hmin p G R θ' t hs P ⟨hP, hF⟩
  have hdevs : ∀ θ'' P, P ∈ leafSet p θ'' t hs D → devs G P = s2 := by
    intro θ'' P hP
    obtain ⟨-, -, ht, hhs, hD⟩ := hP
    unfold devs; rw [ht, hhs, hD]
  have hmin' : ∀ P ∈ (leafSet p θ t hs D ∪ leafSet p θ' t hs D) ∩ feasibleSet p, ∃ l,
      devs G P = s2 ++ l ∧ R.κ' P.t s2 = R.κ' t s2 := by
    rintro P ⟨hP | hP, hF⟩
    · exact ⟨[], by rw [hdevs θ P hP, List.append_nil], by rw [hP.2.2.1]⟩
    · exact ⟨[], by rw [hdevs θ' P hP, List.append_nil], by rw [hP.2.2.1]⟩
  have hleafS : ∀ θ'', (genLex E p G R).S (leafSet p θ'' t hs D ∩
      (genLex E p G R).cls (R.κ' t s2)) =
      ∑' P, (leafSet p θ'' t hs D).indicator (fun P => playLaw E p (forced G s2) P) P := by
    intro θ''
    rw [genLex_S_cls]
    refine tsum_congr fun P => ?_
    by_cases hP : P ∈ leafSet p θ'' t hs D
    · have hc : P ∈ (genLex E p G R).cls (R.κ' t s2) :=
        ⟨hP.1, by show R.κ' P.t (devs G P) = _; rw [hdevs θ'' P hP, hP.2.2.1]⟩
      rw [Set.indicator_of_mem hP, Set.indicator_of_mem (show P ∈ leafSet p θ'' t hs D ∩
        (genLex E p G R).cls (R.κ' t s2) from ⟨hP, hc⟩)]
    · rw [Set.indicator_of_notMem hP, Set.indicator_of_notMem (show P ∉ leafSet p θ'' t hs D ∩
        (genLex E p G R).cls (R.κ' t s2) from fun h' => hP h'.1)]
  have hleafV : ∀ θ'' P, P ∈ leafSet p θ'' t hs D →
      ∑' Q, (leafSet p θ'' t hs D).indicator (fun Q => playLaw E p (forced G s2) Q) Q =
        playLaw E p (forced G s2) P := by
    intro θ'' P hP
    have hsing : leafSet p θ'' t hs D = {P} := by
      have := leafSet_eq_singleton hP.1
      rw [hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2] at this
      exact this
    rw [hsing, tsum_eq_single P]
    · rw [Set.indicator_of_mem (Set.mem_singleton P)]
    · intro Q hQ
      rw [Set.indicator_of_notMem (by simpa using hQ)]
  have hleaf0 : ∀ θ'', (leafSet p θ'' t hs D) = ∅ →
      ∑' Q, (leafSet p θ'' t hs D).indicator (fun Q => playLaw E p (forced G s2) Q) Q = 0 := by
    intro θ'' h0; rw [h0]; simp
  refine genLex_odds E p G R _ _ _ _ _ _ (disc_disjoint p hθ t hs)
    (Set.disjoint_left.2 fun P hP hP' => hθ (hP.2.1.symm.trans hP'.2.1)) t t _ _ hmin hmin'
    _ _ _ _ (genLex_S_disc_full E p G R hwf θ t hs hne hlen)
    (genLex_S_disc_full E p G R hwf θ' t hs hne hlen) (hleafS θ) (hleafS θ') ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => discW_ne_zero E p G θ t hs ⟨P, hP⟩ (add_eq_zero.1 h0).1
    · exact fun h0 => discW_ne_zero E p G θ' t hs ⟨P, hP⟩ (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, hF⟩
    · intro h0
      have := (add_eq_zero.1 h0).1
      rw [hleafV θ P hP] at this
      exact playLaw_forced_ne_zero E p G P hF (by rw [hdevs θ P hP]; exact this)
    · intro h0
      have := (add_eq_zero.1 h0).2
      rw [hleafV θ' P hP] at this
      exact playLaw_forced_ne_zero E p G P hF (by rw [hdevs θ' P hP]; exact this)
  · -- cross identity
    have hzero : ∀ θ₁ θ₂, (∃ P, P ∈ leafSet p θ₁ t hs D) → leafSet p θ₂ t hs D = ∅ →
        discW E p G θ₂ t hs = 0 := by
      intro θ₁ θ₂ ⟨P, hP⟩ h0
      unfold discW
      have : ∃ x ∈ hs, x.1 θ₂ x.2 = 0 := by
        by_contra hc
        push_neg at hc
        have hm : (⟨θ₂, t, hs, D⟩ : Play Θ) ∈ leafSet p θ₂ t hs D := by
          obtain ⟨hF, -, ht, hhs, hD⟩ := hP
          refine ⟨⟨ht ▸ hF.1, hne, by omega, hc, hhs ▸ hD ▸ hF.2.2.2.2⟩, rfl, rfl, rfl, rfl⟩
        rw [h0] at hm; exact hm
      rw [pathProb_eq_zero_of _ θ₂ t hs hne this]
      simp
    by_cases h1 : ∃ P, P ∈ leafSet p θ t hs D
    · by_cases h2 : ∃ P, P ∈ leafSet p θ' t hs D
      · obtain ⟨P, hP⟩ := h1
        obtain ⟨P', hP'⟩ := h2
        rw [hleafV θ P hP, hleafV θ' P' hP',
          playLaw_at_disc E p G s2 θ t hs hne hlen P hP.2.1 hP.2.2.1 hP.2.2.2.1,
          playLaw_at_disc E p G s2 θ' t hs hne hlen P' hP'.2.1 hP'.2.2.1 hP'.2.2.2.1,
          hP.2.2.2.2, hP'.2.2.2.2]
        unfold discW
        have hc := pathProb_cross (forced G s2) (forced G s1) θ θ' t hs
        set F2 := (if hs.length ≤ t then (forced G s2).next t hs none else 1)
        set F1 := (if hs.length ≤ t then (forced G s1).next t hs none else 1)
        set d := (forced G s2).disclose t hs D
        calc E.prior θ * p t * pathProb (forced G s2) θ t hs * F2 * d * 1 *
              (E.prior θ' * p t * pathProb (forced G s1) θ' t hs * F1)
            = (E.prior θ * E.prior θ' * p t * p t * F2 * F1 * d) *
                (pathProb (forced G s2) θ t hs * pathProb (forced G s1) θ' t hs) := by ring
          _ = (E.prior θ * E.prior θ' * p t * p t * F2 * F1 * d) *
                (pathProb (forced G s2) θ' t hs * pathProb (forced G s1) θ t hs) := by rw [hc]
          _ = _ := by ring
      · push_neg at h2
        have he : leafSet p θ' t hs D = ∅ := Set.eq_empty_iff_forall_notMem.2 h2
        rw [hleaf0 θ' he, hzero θ θ' h1 he]
        simp
    · push_neg at h1
      have he : leafSet p θ t hs D = ∅ := Set.eq_empty_iff_forall_notMem.2 h1
      rw [hleaf0 θ he]
      by_cases h2 : ∃ P, P ∈ leafSet p θ' t hs D
      · rw [hzero θ' θ h2 he]; simp
      · push_neg at h2
        rw [hleaf0 θ' (Set.eq_empty_iff_forall_notMem.2 h2)]
        simp

/-- `IsInduced.odds_init` -/
theorem genLex_odds_init (hwf : WellFormed G) (θ θ' : Θ) (t t' : ℕ) (σ₀ : Experiment Θ)
    (s₀ : ℕ) :
    OddsCond (genLex E p G R).nu (nodeSet p θ t []) (nodeSet p θ' t' [])
      (nodeSet p θ t [(σ₀, s₀)]) (nodeSet p θ' t' [(σ₀, s₀)]) (σ₀ θ s₀) (σ₀ θ' s₀) := by
  by_cases hθt : θ = θ' ∧ t = t'
  · obtain ⟨rfl, rfl⟩ := hθt; exact oddsCond_self _ _ _ _
  have hdis : ∀ h h' : Hist Θ, Disjoint (nodeSet p θ t h) (nodeSet p θ' t' h') :=
    fun h h' => Set.disjoint_left.2 fun P hP hP' =>
      hθt ⟨hP.2.1.symm.trans hP'.2.1, hP.2.2.1.symm.trans hP'.2.2.1⟩
  set s1 := prefDevs G t [(σ₀, s₀)]
  have hs1 : prefDevs G t' [(σ₀, s₀)] = s1 := by simp only [s1, prefDevs_single]
  have hpos0 : ∀ e ∈ s1, e.1 = 0 := by
    intro e he; simp only [s1, prefDevs_single] at he; split_ifs at he <;> simp_all
  have hk1 : R.κ' t' s1 = R.κ' t s1 := R.share _ _ _ hpos0
  have hk0 : R.κ' t' [] = R.κ' t [] := R.share _ _ _ (by simp)
  have hmin' : ∀ P ∈ (nodeSet p θ t [(σ₀, s₀)] ∪ nodeSet p θ' t' [(σ₀, s₀)]) ∩ feasibleSet p,
      ∃ l, devs G P = s1 ++ l ∧ R.κ' P.t s1 = R.κ' t s1 := by
    rintro P ⟨hP | hP, hF⟩
    · exact node_hmin p G R (by simp) P ⟨hP, hF⟩
    · obtain ⟨l, hl, hk⟩ := node_hmin p G R (by simp) P ⟨hP, hF⟩
      rw [hs1] at hl hk
      exact ⟨l, hl, hk.trans hk1⟩
  have ha := genLex_S_root E p G R hwf t (nodeSet p θ t []) (fun P hP => hP.1)
  rw [sum_root_node E p G hwf] at ha
  have hb := genLex_S_root E p G R hwf t' (nodeSet p θ' t' []) (fun P hP => hP.1)
  rw [sum_root_node E p G hwf, hk0] at hb
  have ha' := genLex_S_node E p G R hwf (θ := θ) (t := t) (h := [(σ₀, s₀)]) (by simp) (by simp)
  rw [pathProb_single] at ha'
  have hb' := genLex_S_node E p G R hwf (θ := θ') (t := t') (h := [(σ₀, s₀)]) (by simp) (by simp)
  rw [pathProb_single, hs1, hk1] at hb'
  refine genLex_odds E p G R _ _ _ _ _ _ (hdis _ _) (hdis _ _) t t _ _
    (root_hmin p G R _ t) hmin' _ _ _ _ ha hb ha' hb' ?_ ?_ ?_
  · rintro ⟨P, hP | hP, -⟩
    · exact fun h0 => mul_ne_zero (E.prior_pos θ) (hP.2.2.1 ▸ hP.1.1) (add_eq_zero.1 h0).1
    · exact fun h0 => mul_ne_zero (E.prior_pos θ') (hP.2.2.1 ▸ hP.1.1) (add_eq_zero.1 h0).2
  · rintro ⟨P, hP | hP, -⟩
    · intro h0
      have := nodeW_of_mem E p G (h := [(σ₀, s₀)]) (by simp) hP
      rw [pathProb_single] at this
      exact this (add_eq_zero.1 h0).1
    · intro h0
      have := nodeW_of_mem E p G (h := [(σ₀, s₀)]) (by simp) hP
      rw [pathProb_single, hs1] at this
      exact this (add_eq_zero.1 h0).2
  · dsimp only
    ring

/-- the generic lexicographic CPS is induced by `G` -/
theorem genLex_isInduced (hwf : WellFormed G) : IsInduced E p G (genLex E p G R).nu where
  root := genLex_root E p G R hwf
  init := genLex_init E p G R hwf
  exp := fun θ t h σ s hne hlen hN => genLex_exp E p G R hwf θ t h σ s hne hlen hN
  stop := fun θ t h hne hlen hN => genLex_stop E p G R hwf θ t h hne hlen hN
  disc := genLex_disc E p G R hwf
  odds_init := genLex_odds_init E p G R hwf
  odds_exp := fun θ θ' t h σ s hne hlen => genLex_odds_exp E p G R hwf θ θ' t h σ s hne hlen
  odds_stop := fun θ θ' t h hne hlen => genLex_odds_stop E p G R hwf θ θ' t h hne hlen
  odds_disc := genLex_odds_disc E p G R hwf

/-- the default ranking: by the number of deviations, then by a well-order of signatures -/
noncomputable def defaultRank (Θ : Type u) : GenRank Θ (Lex (ℕ × Ordinal.{u})) where
  κ' _ s := toLex (s.length, Ordinal.typein (@WellOrderingRel (Sig Θ)) s)
  inj t t' s s' h := by
    have h2 := congrArg (fun x => (ofLex x).2) h
    simp only [ofLex_toLex] at h2
    exact (Function.Embedding.apply_eq_iff_eq
      (Ordinal.typein (@WellOrderingRel (Sig Θ))).toEmbedding s s').mp h2
  mono t s l hl := by
    rw [Prod.Lex.toLex_lt_toLex]
    left
    simp only [List.length_append]
    have : 0 < l.length := List.length_pos_iff.2 hl
    omega
  share _ _ _ _ := rfl

/-- every well-formed sender strategy induces an all-set CPS -/
theorem exists_induced (E : Environment Θ A) (p : PMF ℕ) (G : SenderStrategy Θ)
    (hwf : WellFormed G) : ∃ ν : ConditionalLaw (Play Θ), IsCPS p ν ∧ IsInduced E p G ν :=
  ⟨(genLex E p G (defaultRank Θ)).nu, (genLex E p G (defaultRank Θ)).isCPS,
    genLex_isInduced E p G (defaultRank Θ) hwf⟩

end Infra

end SelectiveDisclosure

open SelectiveDisclosure SelectiveDisclosure.Infra in
theorem solution {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    (E : Environment Θ A) (p : PMF ℕ) (σs : SenderStrategy Θ)
    (hwf : ∀ t hs D, σs.disclose t hs D ≠ 0 → D ⊆ Finset.Icc 1 (hs.length - 1)) :
    ∃ ν : ConditionalLaw (Play Θ), IsCPS p ν ∧ IsInduced E p σs ν :=
  Infra.exists_induced E p σs hwf
