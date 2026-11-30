-- Prove2me | solution 1 for EthierKurtz.sde_strong_existence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:52:00.34112+00:00
-- url     : https://prove2.me/submissions/199ad8b5-18f7-469a-b399-23ffd6539bba

import Definitions.hex_66.hex_44.Def_EthierKurtz_SolvesBrownianSDE
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_98.hex_a1.Def_EthierKurtz_HasBrownianItoIntegral

-- ===== A =====

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false

namespace SXI
open EthierKurtz

variable {Ω : Type*} {d : ℕ}

section BM
variable [MeasurableSpace Ω]

theorem stdBrownian_isGaussianProcess {P : Measure Ω} {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) :
    IsGaussianProcess (fun (p : ℝ≥0 × Fin d) ω => W p.1 ω p.2) P := by
  obtain ⟨_, _, hBM, hind⟩ := hW
  refine ⟨fun I => ?_⟩
  classical
  let I' : Finset ℝ≥0 := I.image Prod.fst
  let V : Fin d → Ω → (I' → ℝ) := fun i ω => fun t => W t ω i
  have hV : ∀ i, HasGaussianLaw (V i) P := fun i =>
    (hBM i).isGaussianProcess.hasGaussianLaw I'
  have hVind : iIndepFun V P :=
    hind.comp (fun _ (f : ℝ≥0 → ℝ) => fun t : I' => f t) (fun _ => by fun_prop)
  have hjoint := hVind.hasGaussianLaw hV
  let L0 : (Fin d → (I' → ℝ)) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun x p => x p.1.2 ⟨p.1.1, Finset.mem_image_of_mem _ p.2⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have := hjoint.map (LinearMap.toContinuousLinearMap L0)
  have heq : (fun ω => I.restrict (fun p : ℝ≥0 × Fin d => W p.1 ω p.2)) =
      (LinearMap.toContinuousLinearMap L0) ∘ (fun ω x => V x ω) := by
    funext ω p; rfl
  rw [heq]; exact this

theorem stdBrownian_cov {P : Measure Ω} {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (s t : ℝ≥0) (i j : Fin d) :
    cov[fun ω => W s ω i, fun ω => W t ω j; P] = if i = j then ((min s t : ℝ≥0) : ℝ) else 0 := by
  obtain ⟨hm, _, hBM, hind⟩ := hW
  split_ifs with hij
  · subst hij
    exact (hBM i).covariance_fun_eval s t
  · have h2 : IndepFun (fun ω => W s ω i) (fun ω => W t ω j) P := by
      have := hind.indepFun hij
      exact this.comp (φ := fun f : ℝ≥0 → ℝ => f s) (ψ := fun f : ℝ≥0 → ℝ => f t)
        (by fun_prop) (by fun_prop)
    have hP : IsProbabilityMeasure P := (hBM i).isGaussianProcess.isProbabilityMeasure
    exact h2.covariance_eq_zero ((hBM i).isGaussianProcess.hasGaussianLaw_eval s).memLp_two
      ((hBM j).isGaussianProcess.hasGaussianLaw_eval t).memLp_two

theorem stdBrownian_coord_measurable {P : Measure Ω} {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (t : ℝ≥0) (i : Fin d) : Measurable (fun ω => W t ω i) := by
  have := hW.1 t
  fun_prop

theorem stdBrownian_memLp_two {P : Measure Ω} {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (t : ℝ≥0) (i : Fin d) : MemLp (fun ω => W t ω i) 2 P :=
  ((hW.2.2.1 i).isGaussianProcess.hasGaussianLaw_eval t).memLp_two

theorem stdBrownian_indep_shift {P : Measure Ω} {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (t₀ : ℝ≥0) :
    IndepFun (fun ω (p : ℝ≥0 × Fin d) => W (t₀ + p.1) ω p.2 - W t₀ ω p.2)
      (fun ω (q : Set.Iic t₀ × Fin d) => W q.1 ω q.2) P := by
  have hG := stdBrownian_isGaussianProcess hW
  have hP : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hm := stdBrownian_coord_measurable hW
  apply IsGaussianProcess.indepFun_of_covariance_eq_zero
    (X := fun (p : ℝ≥0 × Fin d) ω => W (t₀ + p.1) ω p.2 - W t₀ ω p.2)
    (Y := fun (q : Set.Iic t₀ × Fin d) ω => W q.1 ω q.2)
  · apply hG.of_isGaussianProcess
    rintro (⟨t, i⟩ | ⟨⟨t, ht⟩, i⟩)
    · exact ⟨{(t₀ + t, i), (t₀, i)},
        { toFun x := x ⟨(t₀ + t, i), by simp⟩ - x ⟨(t₀, i), by simp⟩
          map_add' x y := by simp; abel
          map_smul' c x := by simp; ring }, by simp⟩
    · exact ⟨{(t, i)},
        { toFun x := x ⟨(t, i), by simp⟩
          map_add' x y := by simp
          map_smul' c x := by simp }, by simp⟩
  · intro p; exact ((hm (t₀ + p.1) p.2).sub (hm t₀ p.2)).aemeasurable
  · intro q; exact (hm _ _).aemeasurable
  · rintro ⟨s, i⟩ ⟨⟨t, ht⟩, j⟩
    have ht' : t ≤ t₀ := ht
    simp only
    rw [covariance_fun_sub_left (stdBrownian_memLp_two hW _ _) (stdBrownian_memLp_two hW _ _)
      (stdBrownian_memLp_two hW _ _), stdBrownian_cov hW, stdBrownian_cov hW]
    split_ifs
    · rw [min_eq_right (ht'.trans (le_add_right le_rfl)), min_eq_right ht', sub_self]
    · simp

end BM

section AEC
variable {mΩ : MeasurableSpace Ω}

/-- The `P`-a.e. closure of a σ-algebra `G`. -/
@[instance_reducible]
def aeClosure (P : Measure Ω) (G : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' A := ∃ B, MeasurableSet[G] B ∧ A =ᵐ[P] B
  measurableSet_empty := ⟨∅, @MeasurableSet.empty _ G, EventuallyEq.rfl⟩
  measurableSet_compl A := fun ⟨B, hB, h⟩ => ⟨Bᶜ, hB.compl, h.compl⟩
  measurableSet_iUnion f hf := by
    choose B hB h using hf
    exact ⟨⋃ i, B i, MeasurableSet.iUnion hB, Filter.EventuallyEq.countable_iUnion h⟩

theorem le_aeClosure (P : Measure Ω) (G : MeasurableSpace Ω) : G ≤ aeClosure P G :=
  fun A hA => ⟨A, hA, EventuallyEq.rfl⟩

theorem indep_aeClosure {P : Measure Ω} {G H : MeasurableSpace Ω} (h : Indep G H P) :
    Indep (aeClosure P G) H P := by
  rw [Indep_iff] at h ⊢
  rintro A C ⟨B, hB, hAB⟩ hC
  rw [measure_congr (hAB.inter (EventuallyEq.refl _ C)), measure_congr hAB]
  exact h B C hB hC

/-- If `A ⊥ (B ⊔ C)` and `B ⊥ C` then `(A ⊔ B) ⊥ C`. -/
theorem indep_sup_of_indep {P : Measure Ω} [IsProbabilityMeasure P]
    {A B C : MeasurableSpace Ω} (hA : A ≤ mΩ) (hB : B ≤ mΩ) (hC : C ≤ mΩ)
    (h1 : Indep A (B ⊔ C) P) (h2 : Indep B C P) : Indep (A ⊔ B) C P := by
  let p1 : Set (Set Ω) := {s | ∃ a b, MeasurableSet[A] a ∧ MeasurableSet[B] b ∧ s = a ∩ b}
  have hp1 : IsPiSystem p1 := by
    rintro _ ⟨a, b, ha, hb, rfl⟩ _ ⟨a', b', ha', hb', rfl⟩ -
    exact ⟨a ∩ a', b ∩ b', ha.inter ha', hb.inter hb', by ext; simp; tauto⟩
  have hgen : A ⊔ B = MeasurableSpace.generateFrom p1 := by
    apply le_antisymm
    · refine sup_le (fun a ha => ?_) (fun b hb => ?_)
      · exact MeasurableSpace.measurableSet_generateFrom ⟨a, Set.univ, ha, MeasurableSet.univ,
          by simp⟩
      · exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, b, MeasurableSet.univ, hb,
          by simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨a, b, ha, hb, rfl⟩
      exact ((le_sup_left : A ≤ A ⊔ B) _ ha).inter ((le_sup_right : B ≤ A ⊔ B) _ hb)
  have hCgen : C = MeasurableSpace.generateFrom {s | MeasurableSet[C] s} :=
    (@MeasurableSpace.generateFrom_measurableSet Ω C).symm
  refine IndepSets.indep (sup_le hA hB) hC hp1 (@MeasurableSpace.isPiSystem_measurableSet Ω C) hgen hCgen ?_
  rw [IndepSets_iff]
  rintro _ c ⟨a, b, ha, hb, rfl⟩ hc
  rw [Indep_iff] at h1 h2
  have e1 : P (a ∩ b ∩ c) = P a * P (b ∩ c) := by
    rw [Set.inter_assoc]
    exact h1 a (b ∩ c) ha (((le_sup_left : B ≤ B ⊔ C) _ hb).inter
      ((le_sup_right : C ≤ B ⊔ C) _ hc))
  have e2 : P (a ∩ b) = P a * P b := h1 a b ha ((le_sup_left : B ≤ B ⊔ C) _ hb)
  rw [e1, e2, h2 b c hb hc, mul_assoc]

end AEC

section Filt
variable [mΩ : MeasurableSpace Ω]

/-- The (ambient-measurable) filtration generated by the Brownian past, the initial value and
the measurable null sets. -/
@[instance_reducible]
def gSig (P : Measure Ω) (W : ℝ≥0 → Ω → SDEState d) (ξ : Ω → SDEState d) (t : ℝ≥0) :
    MeasurableSpace Ω :=
  (⨆ s : Set.Iic t, MeasurableSpace.comap (W s.val) inferInstance) ⊔
    MeasurableSpace.comap ξ inferInstance ⊔
    MeasurableSpace.generateFrom {N | MeasurableSet N ∧ P N = 0}

theorem gSig_mono (P : Measure Ω) (W : ℝ≥0 → Ω → SDEState d) (ξ : Ω → SDEState d)
    {s t : ℝ≥0} (hst : s ≤ t) : gSig P W ξ s ≤ gSig P W ξ t := by
  unfold gSig
  refine sup_le_sup_right (sup_le_sup_right ?_ _) _
  refine iSup_le fun r => ?_
  exact le_iSup (fun q : Set.Iic t => MeasurableSpace.comap (W q.val) inferInstance)
    ⟨r.val, r.2.trans hst⟩

theorem gSig_le (P : Measure Ω) {W : ℝ≥0 → Ω → SDEState d} {ξ : Ω → SDEState d}
    (hWm : ∀ t, Measurable (W t)) (hξ : Measurable ξ) (t : ℝ≥0) : gSig P W ξ t ≤ mΩ := by
  refine sup_le (sup_le (iSup_le fun r => (hWm r.val).comap_le) hξ.comap_le) ?_
  refine MeasurableSpace.generateFrom_le ?_
  rintro N ⟨hN, -⟩; exact hN

/-- The filtration `gSig` as a Mathlib filtration. -/
def gF (P : Measure Ω) {W : ℝ≥0 → Ω → SDEState d} {ξ : Ω → SDEState d}
    (hWm : ∀ t, Measurable (W t)) (hξ : Measurable ξ) : Filtration ℝ≥0 mΩ where
  seq := gSig P W ξ
  mono' _ _ h := gSig_mono P W ξ h
  le' := gSig_le P hWm hξ

theorem gSig_le_completed (P : Measure Ω) (W : ℝ≥0 → Ω → SDEState d) (ξ : Ω → SDEState d)
    (t : ℝ≥0) : gSig P W ξ t ≤ completedBrownianPast P W ξ t := by
  refine sup_le_sup_left ?_ _
  refine MeasurableSpace.generateFrom_mono ?_
  rintro N ⟨hN, h0⟩; exact ⟨N, hN, h0, subset_rfl⟩

theorem null_measurable_gSig (P : Measure Ω) (W : ℝ≥0 → Ω → SDEState d) (ξ : Ω → SDEState d)
    (t : ℝ≥0) {N : Set Ω} (hN : MeasurableSet N) (h0 : P N = 0) :
    MeasurableSet[gSig P W ξ t] N :=
  (le_sup_right : _ ≤ gSig P W ξ t) _ (MeasurableSpace.measurableSet_generateFrom ⟨hN, h0⟩)

theorem W_measurable_gSig (P : Measure Ω) (W : ℝ≥0 → Ω → SDEState d) (ξ : Ω → SDEState d)
    {r t : ℝ≥0} (hrt : r ≤ t) : Measurable[gSig P W ξ t] (W r) := by
  have h1 : Measurable[MeasurableSpace.comap (W r) inferInstance] (W r) := comap_measurable _
  have h0 : MeasurableSpace.comap (W r) inferInstance ≤
      ⨆ q : Set.Iic t, MeasurableSpace.comap (W q.val) inferInstance :=
    le_iSup (fun q : Set.Iic t => MeasurableSpace.comap (W q.val) inferInstance) ⟨r, hrt⟩
  exact h1.mono (le_sup_of_le_left (le_sup_of_le_left h0)) le_rfl

theorem Wcoord_measurable_gSig (P : Measure Ω) (W : ℝ≥0 → Ω → SDEState d)
    (ξ : Ω → SDEState d) {r t : ℝ≥0} (hrt : r ≤ t) (j : Fin d) :
    Measurable[gSig P W ξ t] (fun ω => W r ω j) := by
  have h4 : Measurable fun x : SDEState d => x j := by fun_prop
  exact h4.comp (W_measurable_gSig P W ξ hrt)

theorem xi_measurable_gSig (P : Measure Ω) (W : ℝ≥0 → Ω → SDEState d) (ξ : Ω → SDEState d)
    (t : ℝ≥0) : Measurable[gSig P W ξ t] ξ := by
  have h1 : Measurable[MeasurableSpace.comap ξ inferInstance] ξ := comap_measurable _
  exact h1.mono (le_sup_of_le_left le_sup_right) le_rfl

/-- The future increments after `s`, as a measurable space. -/
@[instance_reducible]
def futSig (W : ℝ≥0 → Ω → SDEState d) (s : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (p : ℝ≥0 × Fin d) => W (s + p.1) ω p.2 - W s ω p.2) inferInstance

/-- **Key independence**: the future Brownian increments after `s` are independent of `gSig s`. -/
theorem indep_gSig_fut {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    {ξ : Ω → SDEState d} (hW : IsStandardBrownian P W) (hξ : Measurable ξ)
    (hind : IndepFun ξ (fun ω t => W t ω) P) (s : ℝ≥0) :
    Indep (gSig P W ξ s) (futSig W s) P := by
  have hm := stdBrownian_coord_measurable hW
  have hWpm : Measurable (fun ω (t : ℝ≥0) => W t ω) := measurable_pi_lambda _ hW.1
  have hBpWp : MeasurableSpace.comap (fun ω (q : Set.Iic s × Fin d) => W q.1 ω q.2) inferInstance
      ≤ MeasurableSpace.comap (fun ω (t : ℝ≥0) => W t ω) inferInstance := by
    have h : Measurable (fun (f : ℝ≥0 → SDEState d) (q : Set.Iic s × Fin d) => f q.1 q.2) := by
      fun_prop
    exact (h.comp (comap_measurable (fun ω (t : ℝ≥0) => W t ω))).comap_le
  have hCWp : futSig W s ≤ MeasurableSpace.comap (fun ω (t : ℝ≥0) => W t ω) inferInstance := by
    have h : Measurable (fun (f : ℝ≥0 → SDEState d) (p : ℝ≥0 × Fin d) =>
        f (s + p.1) p.2 - f s p.2) := by fun_prop
    exact (h.comp (comap_measurable (fun ω (t : ℝ≥0) => W t ω))).comap_le
  have hAm : MeasurableSpace.comap ξ inferInstance ≤ mΩ := hξ.comap_le
  have hBm : MeasurableSpace.comap (fun ω (q : Set.Iic s × Fin d) => W q.1 ω q.2) inferInstance
      ≤ mΩ := (measurable_pi_lambda _ fun (q : Set.Iic s × Fin d) => hm q.1 q.2).comap_le
  have hCm : futSig W s ≤ mΩ :=
    (measurable_pi_lambda _ fun (p : ℝ≥0 × Fin d) => (hm _ p.2).sub (hm _ p.2)).comap_le
  have h1 : Indep (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap (fun ω (q : Set.Iic s × Fin d) => W q.1 ω q.2) inferInstance ⊔
        futSig W s) P := by
    have := (IndepFun_iff_Indep _ _ _).1 hind
    exact indep_of_indep_of_le_right this (sup_le hBpWp hCWp)
  have h2 : Indep (MeasurableSpace.comap (fun ω (q : Set.Iic s × Fin d) => W q.1 ω q.2)
      inferInstance) (futSig W s) P :=
    ((IndepFun_iff_Indep _ _ _).1 (stdBrownian_indep_shift hW s)).symm
  have h3 := indep_sup_of_indep hAm hBm hCm h1 h2
  rw [sup_comm] at h3
  have h4 := indep_aeClosure h3
  refine indep_of_indep_of_le_left h4 ?_
  refine sup_le (sup_le ?_ ?_) ?_
  · refine (iSup_le fun r => ?_).trans (le_sup_left.trans (le_aeClosure _ _))
    have hg : Measurable (fun f : Set.Iic s × Fin d → ℝ =>
        (WithLp.toLp 2 (fun i => f (r, i)) : SDEState d)) := by
      refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp ?_
      exact measurable_pi_lambda _ (fun i => measurable_pi_apply (r, i))
    have hc : Measurable[MeasurableSpace.comap (fun ω (q : Set.Iic s × Fin d) => W q.1 ω q.2)
      inferInstance] (W r.val) := hg.comp (comap_measurable _)
    exact hc.comap_le
  · exact le_sup_right.trans (le_aeClosure _ _)
  · refine MeasurableSpace.generateFrom_le ?_
    rintro N ⟨-, hN⟩
    refine ⟨∅, @MeasurableSet.empty Ω (MeasurableSpace.comap (fun ω (q : Set.Iic s × Fin d) => W q.1 ω q.2) inferInstance ⊔ MeasurableSpace.comap ξ inferInstance), ?_⟩
    rw [ae_eq_empty]; exact hN

end Filt

section FBM
variable [mΩ : MeasurableSpace Ω]

/-- A real process `B` that is a Brownian motion with respect to the family of σ-algebras `F`
(only the properties used for stochastic integration are recorded). -/
structure IsFBM (P : Measure Ω) (F : ℝ≥0 → MeasurableSpace Ω) (B : ℝ≥0 → Ω → ℝ) : Prop where
  mono : Monotone F
  le : ∀ t, F t ≤ mΩ
  adapted : ∀ t, Measurable[F t] (B t)
  cont : ∀ ω, Continuous fun t => B t ω
  memLp : ∀ t, MemLp (B t) 2 P
  incr_mean : ∀ u v : ℝ≥0, u ≤ v → ∀ Y : Ω → ℝ, Measurable[F u] Y →
    ∫ ω, Y ω * (B v ω - B u ω) ∂P = 0
  incr_cov : ∀ c b e : ℝ≥0, c ≤ b → c ≤ e → ∀ Y : Ω → ℝ, Measurable[F c] Y →
    ∫ ω, Y ω * ((B b ω - B c ω) * (B e ω - B c ω)) ∂P =
      (∫ ω, Y ω ∂P) * (((min b e : ℝ≥0) : ℝ) - (c : ℝ))

theorem integral_mul_eval {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (j : Fin d) (x y : ℝ≥0) :
    ∫ ω, W x ω j * W y ω j ∂P = ((min x y : ℝ≥0) : ℝ) := by
  have hB := (hW.2.2.1 j).toIsPreBrownianReal
  have h := hB.covariance_fun_eval x y
  rw [covariance_eq_sub (stdBrownian_memLp_two hW x j) (stdBrownian_memLp_two hW y j)] at h
  have e1 : P[fun ω => W x ω j] = 0 := hB.integral_eval x
  have e2 : P[fun ω => W y ω j] = 0 := hB.integral_eval y
  rw [e1, e2, mul_zero, sub_zero] at h
  exact h

theorem isFBM_gSig {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    {ξ : Ω → SDEState d} (hW : IsStandardBrownian P W) (hξ : Measurable ξ)
    (hind : IndepFun ξ (fun ω t => W t ω) P) (j : Fin d) :
    IsFBM P (gSig P W ξ) (fun t ω => W t ω j) := by
  have hm := stdBrownian_coord_measurable hW
  have hfut : ∀ (c : ℝ≥0) (b : ℝ≥0), c ≤ b →
      Measurable[futSig W c] (fun ω => W b ω j - W c ω j) := by
    intro c b hcb
    have h1 : Measurable (fun f : ℝ≥0 × Fin d → ℝ => f (b - c, j)) := measurable_pi_apply _
    have h2 := h1.comp (comap_measurable
      (fun ω (p : ℝ≥0 × Fin d) => W (c + p.1) ω p.2 - W c ω p.2))
    have e : c + (b - c) = b := add_tsub_cancel_of_le hcb
    simpa [Function.comp_def, e] using h2
  have hindY : ∀ (c : ℝ≥0) (Y Z : Ω → ℝ), Measurable[gSig P W ξ c] Y →
      Measurable[futSig W c] Z → IndepFun Y Z P := by
    intro c Y Z hY hZ
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left
      (indep_gSig_fut hW hξ hind c) hY.comap_le) hZ.comap_le
  have hle := gSig_le P hW.1 hξ
  refine ⟨fun s t h => gSig_mono P W ξ h, hle, fun t => Wcoord_measurable_gSig P W ξ le_rfl j,
    fun ω => ?_, fun t => stdBrownian_memLp_two hW t j, ?_, ?_⟩
  · exact (EuclideanSpace.proj j : SDEState d →L[ℝ] ℝ).continuous.comp (hW.2.1 ω)
  · intro u v huv Y hY
    rw [(hindY u Y _ hY (hfut u v huv)).integral_fun_mul_eq_mul_integral
      ((hY.mono (hle u) le_rfl).aestronglyMeasurable)
      ((hm v j).sub (hm u j)).aestronglyMeasurable]
    have hB := (hW.2.2.1 j).toIsPreBrownianReal
    rw [integral_sub (hB.integrable_eval v) (hB.integrable_eval u)]
    have e1 : P[fun ω => W v ω j] = 0 := hB.integral_eval v
    have e2 : P[fun ω => W u ω j] = 0 := hB.integral_eval u
    simp only at e1 e2
    rw [e1, e2]; ring
  · intro c b e hcb hce Y hY
    have hZ : Measurable[futSig W c]
        (fun ω => (W b ω j - W c ω j) * (W e ω j - W c ω j)) :=
      (hfut c b hcb).mul (hfut c e hce)
    rw [(hindY c Y _ hY hZ).integral_fun_mul_eq_mul_integral
      ((hY.mono (hle c) le_rfl).aestronglyMeasurable)
      (((hm b j).sub (hm c j)).mul ((hm e j).sub (hm c j))).aestronglyMeasurable]
    congr 1
    have hL : ∀ x, MemLp (fun ω => W x ω j) 2 P := fun x => stdBrownian_memLp_two hW x j
    have hi : ∀ x y, Integrable (fun ω => W x ω j * W y ω j) P :=
      fun x y => (hL x).integrable_mul (hL y)
    have expand : (fun ω => (W b ω j - W c ω j) * (W e ω j - W c ω j)) =
        fun ω => (W b ω j * W e ω j - W b ω j * W c ω j) -
          (W c ω j * W e ω j - W c ω j * W c ω j) := by
      funext ω; ring
    rw [expand, integral_sub (f := fun ω => W b ω j * W e ω j - W b ω j * W c ω j)
      (g := fun ω => W c ω j * W e ω j - W c ω j * W c ω j)
      ((hi b e).sub (hi b c)) ((hi c e).sub (hi c c)),
      integral_sub (hi b e) (hi b c), integral_sub (hi c e) (hi c c),
      integral_mul_eval hW, integral_mul_eval hW, integral_mul_eval hW, integral_mul_eval hW,
      min_eq_right hcb, min_eq_left hce, min_self]
    ring

end FBM

end SXI
-- ===== B =====

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false

namespace SXI

/-! ## Indicators of intervals and their integrals -/

/-- indicator of the real interval `(a, b]`. -/
noncomputable def indI (a b : ℝ) (u : ℝ) : ℝ := if a < u ∧ u ≤ b then 1 else 0

/-- length of `(a,b] ∩ (a',b']`. -/
noncomputable def ilen (a b a' b' : ℝ) : ℝ := max 0 (min b b' - max a a')

theorem indI_eq_indicator (a b u : ℝ) : indI a b u = (Set.Ioc a b).indicator 1 u := by
  unfold indI; by_cases h : a < u ∧ u ≤ b
  · rw [if_pos h, Set.indicator_of_mem (show u ∈ Set.Ioc a b from h)]; rfl
  · rw [if_neg h, Set.indicator_of_notMem (show u ∉ Set.Ioc a b from h)]

theorem indI_nonneg (a b u : ℝ) : 0 ≤ indI a b u := by unfold indI; split_ifs <;> norm_num

theorem indI_le_one (a b u : ℝ) : indI a b u ≤ 1 := by unfold indI; split_ifs <;> norm_num

theorem indI_mul (a b a' b' u : ℝ) :
    indI a b u * indI a' b' u = indI (max a a') (min b b') u := by
  unfold indI
  by_cases h1 : a < u ∧ u ≤ b
  · by_cases h2 : a' < u ∧ u ≤ b'
    · rw [if_pos h1, if_pos h2, if_pos ⟨max_lt h1.1 h2.1, le_min h1.2 h2.2⟩, mul_one]
    · rw [if_pos h1, if_neg h2, if_neg (show ¬(max a a' < u ∧ u ≤ min b b') from
        fun h => h2 ⟨(max_lt_iff.1 h.1).2, (le_min_iff.1 h.2).2⟩), mul_zero]
  · rw [if_neg h1, if_neg (show ¬(max a a' < u ∧ u ≤ min b b') from
        fun h => h1 ⟨(max_lt_iff.1 h.1).1, (le_min_iff.1 h.2).1⟩), zero_mul]

theorem measurable_indI (a b : ℝ) : Measurable (indI a b) := by
  have : indI a b = (Set.Ioc a b).indicator 1 := funext (indI_eq_indicator a b)
  rw [this]; exact measurable_one.indicator measurableSet_Ioc

theorem intervalIntegrable_indI (a b T : ℝ) : IntervalIntegrable (indI a b) volume 0 T := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun
    (measurable_indI a b).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun u => ?_
  simp only [Real.norm_eq_abs, abs_of_nonneg (indI_nonneg a b u), abs_one]
  exact indI_le_one a b u

theorem integral_indI {a b T : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) :
    ∫ u in (0:ℝ)..T, indI a b u = max 0 (b - a) := by
  by_cases hab : b ≤ a
  · have : ∀ u, indI a b u = 0 := fun u => by
      unfold indI; rw [if_neg]; rintro ⟨h1, h2⟩; linarith
    simp only [this, intervalIntegral.integral_zero]
    rw [max_eq_left (by linarith)]
  · push Not at hab
    have hT : 0 ≤ T := by linarith
    rw [intervalIntegral.integral_of_le hT]
    simp_rw [indI_eq_indicator]
    rw [integral_indicator_one measurableSet_Ioc, Measure.real_def,
      Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.2 (Set.Ioc_subset_Ioc ha hb), Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), max_eq_right (by linarith)]

theorem integral_indI_mul {a b a' b' T : ℝ} (ha : 0 ≤ a) (_ha' : 0 ≤ a') (hb : b ≤ T)
    (_hb' : b' ≤ T) :
    ∫ u in (0:ℝ)..T, indI a b u * indI a' b' u = ilen a b a' b' := by
  simp_rw [indI_mul]
  rw [integral_indI (le_max_of_le_left ha) (min_le_of_left_le hb)]
  rfl

theorem ilen_comm (a b a' b' : ℝ) : ilen a b a' b' = ilen a' b' a b := by
  unfold ilen; rw [min_comm b, max_comm a]

/-! ## Simple processes -/

section Simple

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι]

/-- The stochastic integral of a simple process `∑ cᵢ 1_{(aᵢ,bᵢ]}`. -/
noncomputable def sInt (B : ℝ≥0 → Ω → ℝ) (a b : ι → ℝ≥0) (c : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, c i ω * (B (b i) ω - B (a i) ω)

/-- The value at real time `u` of the simple process `∑ cᵢ 1_{(aᵢ,bᵢ]}`. -/
noncomputable def sVal (a b : ι → ℝ≥0) (c : ι → Ω → ℝ) (u : ℝ) (ω : Ω) : ℝ :=
  ∑ i, c i ω * indI (a i) (b i) u

/-- Admissibility: `aᵢ ≤ bᵢ`, `cᵢ` measurable at the left endpoint and uniformly bounded. -/
structure SAdm (F : ℝ≥0 → MeasurableSpace Ω) (a b : ι → ℝ≥0) (c : ι → Ω → ℝ) (C : ℝ) :
    Prop where
  le : ∀ i, a i ≤ b i
  meas : ∀ i, Measurable[F (a i)] (c i)
  bdd : ∀ i ω, |c i ω| ≤ C

theorem integral_sVal_sq (a b : ι → ℝ≥0) (c : ι → Ω → ℝ) {T : ℝ} (hT : ∀ i, (b i : ℝ) ≤ T)
    (ω : Ω) :
    ∫ u in (0:ℝ)..T, (sVal a b c u ω) ^ 2 =
      ∑ i, ∑ j, c i ω * c j ω * ilen (a i) (b i) (a j) (b j) := by
  have e : ∀ u, (sVal a b c u ω) ^ 2 =
      ∑ i, ∑ j, c i ω * c j ω * (indI (a i) (b i) u * indI (a j) (b j) u) := by
    intro u
    rw [sVal, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  have hii : ∀ i j, IntervalIntegrable (fun u => c i ω * c j ω *
      (indI (a i) (b i) u * indI (a j) (b j) u)) volume 0 T := by
    intro i j
    refine IntervalIntegrable.const_mul ?_ _
    simp_rw [indI_mul]; exact intervalIntegrable_indI _ _ _
  have hsum : ∀ i, IntervalIntegrable (fun u => ∑ j, c i ω * c j ω *
      (indI (a i) (b i) u * indI (a j) (b j) u)) volume 0 T := fun i => by
    have := IntervalIntegrable.sum Finset.univ (fun j _ => hii i j)
    rwa [Finset.sum_fn] at this
  rw [intervalIntegral.integral_finsetSum (fun i _ => hsum i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => hii i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul,
    integral_indI_mul (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (hT i) (hT j)]

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → MeasurableSpace Ω}
  {B : ℝ≥0 → Ω → ℝ}

theorem IsFBM.measurable (hB : IsFBM P F B) (t : ℝ≥0) : Measurable (B t) :=
  (hB.adapted t).mono (hB.le t) le_rfl

theorem IsFBM.integrable_incr_mul (hB : IsFBM P F B) (a b c e : ℝ≥0) :
    Integrable (fun ω => (B b ω - B a ω) * (B e ω - B c ω)) P :=
  ((hB.memLp b).sub (hB.memLp a)).integrable_mul ((hB.memLp e).sub (hB.memLp c))

theorem IsFBM.integrable_bdd_mul (hB : IsFBM P F B) {X : Ω → ℝ} (hX : Measurable X) {C : ℝ}
    (hXC : ∀ ω, |X ω| ≤ C) (a b c e : ℝ≥0) :
    Integrable (fun ω => X ω * ((B b ω - B a ω) * (B e ω - B c ω))) P :=
  (hB.integrable_incr_mul a b c e).bdd_mul hX.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hXC ω)

theorem IsFBM.integrable_bdd_mul_incr (hB : IsFBM P F B) {X : Ω → ℝ} (hX : Measurable X)
    {C : ℝ} (hXC : ∀ ω, |X ω| ≤ C) (a b : ℝ≥0) :
    Integrable (fun ω => X ω * (B b ω - B a ω)) P :=
  (((hB.memLp b).sub (hB.memLp a)).integrable one_le_two).bdd_mul hX.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hXC ω)

theorem IsFBM.memLp_bdd_mul_incr (hB : IsFBM P F B) {X : Ω → ℝ} (hX : Measurable X)
    {C : ℝ} (hXC : ∀ ω, |X ω| ≤ C) (a b : ℝ≥0) :
    MemLp (fun ω => X ω * (B b ω - B a ω)) 2 P := by
  have h := ((hB.memLp b).sub (hB.memLp a))
  refine h.of_le_mul (c := C) (hX.aestronglyMeasurable.mul h.1) ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  simp only [Real.norm_eq_abs, abs_mul, Pi.sub_apply]
  exact mul_le_mul_of_nonneg_right (hXC ω) (abs_nonneg _)

theorem pair_aux (hB : IsFBM P F B) {X Y : Ω → ℝ} {a b c e : ℝ≥0} (hab : a ≤ b) (hce : c ≤ e)
    (hac : a ≤ c) (hX : Measurable[F a] X) (hY : Measurable[F c] Y) {CX CY : ℝ}
    (hXb : ∀ ω, |X ω| ≤ CX) (hYb : ∀ ω, |Y ω| ≤ CY) :
    ∫ ω, X ω * Y ω * ((B b ω - B a ω) * (B e ω - B c ω)) ∂P =
      (∫ ω, X ω * Y ω ∂P) * ilen a b c e := by
  have hXc : Measurable[F c] X := hX.mono (hB.mono hac) le_rfl
  have hXY : Measurable[F c] (fun ω => X ω * Y ω) := hXc.mul hY
  have hXYa : Measurable (fun ω => X ω * Y ω) := hXY.mono (hB.le c) le_rfl
  have hXYb : ∀ ω, |X ω * Y ω| ≤ CX * CY := fun ω => by
    rw [abs_mul]; exact mul_le_mul (hXb ω) (hYb ω) (abs_nonneg _) ((abs_nonneg _).trans (hXb ω))
  by_cases hbc : b ≤ c
  · have hZ : Measurable[F c] (fun ω => X ω * Y ω * (B b ω - B a ω)) :=
      hXY.mul (((hB.adapted b).mono (hB.mono hbc) le_rfl).sub
        ((hB.adapted a).mono (hB.mono hac) le_rfl))
    have h0 := hB.incr_mean c e hce _ hZ
    have hl : ilen a b c e = 0 := by
      unfold ilen
      refine max_eq_left ?_
      have : min (b : ℝ) e ≤ max (a : ℝ) c :=
        (min_le_left _ _).trans ((NNReal.coe_le_coe.2 hbc).trans (le_max_right _ _))
      linarith
    rw [hl, mul_zero, ← h0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only; ring
  · push Not at hbc
    have hsplit : ∀ ω, X ω * Y ω * ((B b ω - B a ω) * (B e ω - B c ω)) =
        X ω * Y ω * (B c ω - B a ω) * (B e ω - B c ω) +
          X ω * Y ω * ((B b ω - B c ω) * (B e ω - B c ω)) := fun ω => by ring
    simp_rw [hsplit]
    have hZ : Measurable[F c] (fun ω => X ω * Y ω * (B c ω - B a ω)) :=
      hXY.mul ((hB.adapted c).sub ((hB.adapted a).mono (hB.mono hac) le_rfl))
    have i1 : Integrable (fun ω => X ω * Y ω * (B c ω - B a ω) * (B e ω - B c ω)) P := by
      have := hB.integrable_bdd_mul hXYa hXYb a c c e
      refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only; ring
    have i2 := hB.integrable_bdd_mul hXYa hXYb c b c e
    rw [integral_add i1 i2, hB.incr_mean c e hce _ hZ, zero_add,
      hB.incr_cov c b e hbc.le hce _ hXY]
    congr 1
    unfold ilen
    rw [max_eq_right (NNReal.coe_le_coe.2 hac)]
    have : (c : ℝ) ≤ min (b : ℝ) e := le_min (NNReal.coe_le_coe.2 hbc.le) (NNReal.coe_le_coe.2 hce)
    rw [max_eq_right (by linarith), NNReal.coe_min]

theorem pair (hB : IsFBM P F B) {X Y : Ω → ℝ} {a b c e : ℝ≥0} (hab : a ≤ b) (hce : c ≤ e)
    (hX : Measurable[F a] X) (hY : Measurable[F c] Y) {CX CY : ℝ}
    (hXb : ∀ ω, |X ω| ≤ CX) (hYb : ∀ ω, |Y ω| ≤ CY) :
    ∫ ω, X ω * Y ω * ((B b ω - B a ω) * (B e ω - B c ω)) ∂P =
      (∫ ω, X ω * Y ω ∂P) * ilen a b c e := by
  rcases le_total a c with hac | hca
  · exact pair_aux hB hab hce hac hX hY hXb hYb
  · have h := pair_aux (P := P) hB hce hab hca hY hX hYb hXb
    rw [ilen_comm]
    have e1 : ∀ ω, X ω * Y ω * ((B b ω - B a ω) * (B e ω - B c ω)) =
        Y ω * X ω * ((B e ω - B c ω) * (B b ω - B a ω)) := fun ω => by ring
    simp_rw [e1, h, mul_comm (X _) (Y _)]

theorem SAdm.measurable {F : ℝ≥0 → MeasurableSpace Ω} (hF : ∀ t, F t ≤ mΩ)
    {a b : ι → ℝ≥0} {c : ι → Ω → ℝ} {C : ℝ} (h : SAdm F a b c C) (i : ι) : Measurable (c i) :=
  (h.meas i).mono (hF _) le_rfl

theorem sInt_isometry (hB : IsFBM P F B) {a b : ι → ℝ≥0} {c : ι → Ω → ℝ} {C : ℝ}
    (h : SAdm F a b c C) {T : ℝ} (hT : ∀ i, (b i : ℝ) ≤ T) :
    ∫ ω, (sInt B a b c ω) ^ 2 ∂P = ∫ ω, (∫ u in (0:ℝ)..T, (sVal a b c u ω) ^ 2) ∂P := by
  have hcm := h.measurable hB.le
  have hcc : ∀ i j ω, |c i ω * c j ω| ≤ C * C := fun i j ω => by
    rw [abs_mul]
    exact mul_le_mul (h.bdd i ω) (h.bdd j ω) (abs_nonneg _) ((abs_nonneg _).trans (h.bdd i ω))
  have e1 : ∀ ω, (sInt B a b c ω) ^ 2 = ∑ i, ∑ j, c i ω * c j ω *
      ((B (b i) ω - B (a i) ω) * (B (b j) ω - B (a j) ω)) := fun ω => by
    rw [sInt, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hint : ∀ i j, Integrable (fun ω => c i ω * c j ω *
      ((B (b i) ω - B (a i) ω) * (B (b j) ω - B (a j) ω))) P :=
    fun i j => hB.integrable_bdd_mul ((hcm i).mul (hcm j)) (hcc i j) _ _ _ _
  simp_rw [e1, integral_sVal_sq a b c hT]
  rw [integral_finsetSum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint i j))]
  have hint2 : ∀ i j, Integrable (fun ω => c i ω * c j ω * ilen (a i) (b i) (a j) (b j)) P :=
    fun i j => (Integrable.of_bound ((hcm i).mul (hcm j)).aestronglyMeasurable (C * C)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hcc i j ω)).mul_const _
  rw [integral_finsetSum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint2 i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j),
    integral_finsetSum _ (fun j _ => hint2 i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, pair hB (h.le i) (h.le j) (h.meas i) (h.meas j) (h.bdd i) (h.bdd j)]


/-! ### Time truncation, differences, martingale property -/

/-- The simple stochastic integral up to time `t`. -/
noncomputable def sIntT (B : ℝ≥0 → Ω → ℝ) (a b : ι → ℝ≥0) (c : ι → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  ∑ i, c i ω * (B (min (b i) t) ω - B (min (a i) t) ω)

/-- coefficients killed after time `t`. -/
noncomputable def cT (a : ι → ℝ≥0) (c : ι → Ω → ℝ) (t : ℝ≥0) : ι → Ω → ℝ :=
  fun i ω => if a i ≤ t then c i ω else 0

omit [IsProbabilityMeasure P] in
theorem sIntT_eq (B : ℝ≥0 → Ω → ℝ) {a b : ι → ℝ≥0} (hab : ∀ i, a i ≤ b i) (c : ι → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    sIntT B a b c t ω = sInt B (fun i => min (a i) t) (fun i => min (b i) t) (cT a c t) ω := by
  unfold sIntT sInt cT
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : a i ≤ t
  · rw [if_pos h]
  · rw [if_neg h]
    push Not at h
    rw [min_eq_right ((h.le).trans (hab i)), min_eq_right h.le]; ring

omit [IsProbabilityMeasure P] in
theorem SAdm.trunc {a b : ι → ℝ≥0} {c : ι → Ω → ℝ} {C : ℝ} (h : SAdm F a b c C)
    (hFm : Monotone F) (t : ℝ≥0) :
    SAdm F (fun i => min (a i) t) (fun i => min (b i) t) (cT a c t) (max C 0) := by
  refine ⟨fun i => min_le_min_right _ (h.le i), fun i => ?_, fun i ω => ?_⟩
  · unfold cT
    by_cases hi : a i ≤ t
    · have e : min (a i) t = a i := min_eq_left hi
      simp only [hi, if_true]; rw [e]; exact h.meas i
    · simp only [hi, if_false]; exact measurable_const
  · unfold cT; split_ifs
    · exact (h.bdd i ω).trans (le_max_left _ _)
    · simp

omit [IsProbabilityMeasure P] in
theorem sVal_trunc (a b : ι → ℝ≥0) (c : ι → Ω → ℝ) (t : ℝ≥0) (u : ℝ) (ω : Ω) :
    sVal (fun i => min (a i) t) (fun i => min (b i) t) (cT a c t) u ω =
      sVal a b c u ω * indI 0 t u := by
  unfold sVal cT
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : a i ≤ t
  · rw [if_pos hi, mul_assoc, indI_mul]
    congr 1
    unfold indI
    rw [NNReal.coe_min, NNReal.coe_min, min_eq_left (NNReal.coe_le_coe.2 hi),
      max_eq_left (NNReal.coe_nonneg _)]
  · rw [if_neg hi, zero_mul, mul_assoc, indI_mul]
    push Not at hi
    unfold indI
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    have : (t : ℝ) < a i := NNReal.coe_lt_coe.2 hi
    have := le_max_left (a i : ℝ) 0
    have := min_le_right (b i : ℝ) t
    linarith

theorem sIntT_isometry (hB : IsFBM P F B) {a b : ι → ℝ≥0} {c : ι → Ω → ℝ} {C : ℝ}
    (h : SAdm F a b c C) (t : ℝ≥0) :
    ∫ ω, (sIntT B a b c t ω) ^ 2 ∂P = ∫ ω, (∫ u in (0:ℝ)..t, (sVal a b c u ω) ^ 2) ∂P := by
  simp_rw [sIntT_eq B h.le]
  rw [sInt_isometry hB (h.trunc hB.mono t) (T := t) (fun i => by
    simp only [NNReal.coe_min]; exact min_le_right _ _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  simp_rw [sVal_trunc]
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
    intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  show (sVal a b c u ω * indI 0 t u) ^ 2 = sVal a b c u ω ^ 2
  unfold indI; rw [if_pos (show 0 < u ∧ u ≤ (t:ℝ) from hu), mul_one]

variable {κ : Type*} [Fintype κ]

omit [IsProbabilityMeasure P] in
theorem sIntT_sum (B : ℝ≥0 → Ω → ℝ) (a b : ι → ℝ≥0) (c : ι → Ω → ℝ) (a' b' : κ → ℝ≥0)
    (c' : κ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    sIntT B (Sum.elim a a') (Sum.elim b b') (Sum.elim c (fun k ω => - c' k ω)) t ω =
      sIntT B a b c t ω - sIntT B a' b' c' t ω := by
  unfold sIntT
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
  ring

omit [IsProbabilityMeasure P] in
theorem sVal_sum (a b : ι → ℝ≥0) (c : ι → Ω → ℝ) (a' b' : κ → ℝ≥0)
    (c' : κ → Ω → ℝ) (u : ℝ) (ω : Ω) :
    sVal (Sum.elim a a') (Sum.elim b b') (Sum.elim c (fun k ω => - c' k ω)) u ω =
      sVal a b c u ω - sVal a' b' c' u ω := by
  unfold sVal
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
  ring

omit [IsProbabilityMeasure P] in
theorem SAdm.sum {a b : ι → ℝ≥0} {c : ι → Ω → ℝ} {C : ℝ} (h : SAdm F a b c C)
    {a' b' : κ → ℝ≥0} {c' : κ → Ω → ℝ} {C' : ℝ} (h' : SAdm F a' b' c' C') :
    SAdm F (Sum.elim a a') (Sum.elim b b') (Sum.elim c (fun k ω => - c' k ω)) (max C C') := by
  refine ⟨fun i => ?_, fun i => ?_, fun i ω => ?_⟩
  · cases i with
    | inl i => exact h.le i
    | inr k => exact h'.le k
  · cases i with
    | inl i => exact h.meas i
    | inr k => exact (h'.meas k).neg
  · cases i with
    | inl i => exact (h.bdd i ω).trans (le_max_left _ _)
    | inr k => simp only [Sum.elim_inr, abs_neg]; exact (h'.bdd k ω).trans (le_max_right _ _)

theorem sIntT_sub_isometry (hB : IsFBM P F B) {a b : ι → ℝ≥0} {c : ι → Ω → ℝ} {C : ℝ}
    (h : SAdm F a b c C) {a' b' : κ → ℝ≥0} {c' : κ → Ω → ℝ} {C' : ℝ} (h' : SAdm F a' b' c' C')
    (t : ℝ≥0) :
    ∫ ω, (sIntT B a b c t ω - sIntT B a' b' c' t ω) ^ 2 ∂P =
      ∫ ω, (∫ u in (0:ℝ)..t, (sVal a b c u ω - sVal a' b' c' u ω) ^ 2) ∂P := by
  have := sIntT_isometry hB (h.sum h') t
  simp_rw [sIntT_sum, sVal_sum] at this
  exact this

omit [IsProbabilityMeasure P] in
theorem sIntT_adapted (hB : IsFBM P F B) {a b : ι → ℝ≥0} {c : ι → Ω → ℝ} {C : ℝ}
    (h : SAdm F a b c C) (t : ℝ≥0) : Measurable[F t] (sIntT B a b c t) := by
  have e : sIntT B a b c t = sInt B (fun i => min (a i) t) (fun i => min (b i) t) (cT a c t) :=
    funext (sIntT_eq B h.le c t)
  rw [e]
  unfold sInt
  refine Finset.measurable_sum _ fun i _ => ?_
  have h2 := (h.trunc hB.mono t).meas i
  refine Measurable.mul (h2.mono (hB.mono (min_le_right _ _)) le_rfl) ?_
  exact ((hB.adapted _).mono (hB.mono (min_le_right _ _)) le_rfl).sub
    ((hB.adapted _).mono (hB.mono (min_le_right _ _)) le_rfl)

omit [IsProbabilityMeasure P] in
theorem sIntT_continuous (hB : IsFBM P F B) (a b : ι → ℝ≥0) (c : ι → Ω → ℝ) (ω : Ω) :
    Continuous fun t => sIntT B a b c t ω := by
  unfold sIntT
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  exact ((hB.cont ω).comp (continuous_const.min continuous_id)).sub
    ((hB.cont ω).comp (continuous_const.min continuous_id))

theorem sIntT_memLp (hB : IsFBM P F B) {a b : ι → ℝ≥0} {c : ι → Ω → ℝ} {C : ℝ}
    (h : SAdm F a b c C) (t : ℝ≥0) : MemLp (sIntT B a b c t) 2 P := by
  have e : sIntT B a b c t = fun ω => ∑ i, c i ω * (B (min (b i) t) ω - B (min (a i) t) ω) :=
    rfl
  rw [e]
  have := memLp_finsetSum (μ := P) (p := 2) Finset.univ (f := fun i ω =>
    c i ω * (B (min (b i) t) ω - B (min (a i) t) ω)) fun i _ =>
    hB.memLp_bdd_mul_incr (h.measurable hB.le i) (h.bdd i) _ _
  exact this

/-- martingale property of simple integrals, tested against a square-integrable variable of the
past. -/
theorem sIntT_mart (hB : IsFBM P F B) {a b : ι → ℝ≥0} {c : ι → Ω → ℝ} {C : ℝ}
    (h : SAdm F a b c C) {s t : ℝ≥0} (hst : s ≤ t) {Y : Ω → ℝ} (hYm : Measurable[F s] Y)
    (hY2 : MemLp Y 2 P) :
    ∫ ω, Y ω * (sIntT B a b c t ω - sIntT B a b c s ω) ∂P = 0 := by
  have hcm := h.measurable hB.le
  have hYc2 : ∀ i, MemLp (fun ω => Y ω * c i ω) 2 P := fun i => by
    refine hY2.of_le_mul (c := C) (hY2.1.mul (hcm i).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    simp only [Real.norm_eq_abs, abs_mul]
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (h.bdd i ω) (abs_nonneg _)
  have e : ∀ ω, Y ω * (sIntT B a b c t ω - sIntT B a b c s ω) =
      ∑ i, (Y ω * c i ω) *
        ((B (min (b i) t) ω - B (min (a i) t) ω) - (B (min (b i) s) ω - B (min (a i) s) ω)) := by
    intro ω; unfold sIntT
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => ?_]
  · refine Finset.sum_eq_zero fun i _ => ?_
    by_cases has : a i ≤ s
    · rw [min_eq_left (has.trans hst), min_eq_left has]
      by_cases hbs : b i ≤ s
      · rw [min_eq_left (hbs.trans hst), min_eq_left hbs]; simp
      · push Not at hbs
        rw [min_eq_right hbs.le]
        have hYs : Measurable[F s] (fun ω => Y ω * c i ω) :=
          hYm.mul ((h.meas i).mono (hB.mono has) le_rfl)
        have := hB.incr_mean s (min (b i) t) (le_min hbs.le hst) _ hYs
        rw [← this]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only; ring
    · push Not at has
      rw [min_eq_right ((has.le).trans (h.le i)), min_eq_right has.le]
      by_cases hat : a i ≤ t
      · rw [min_eq_left hat]
        have hYa : Measurable[F (a i)] (fun ω => Y ω * c i ω) :=
          (hYm.mono (hB.mono has.le) le_rfl).mul (h.meas i)
        have := hB.incr_mean (a i) (min (b i) t) (le_min (h.le i) hat) _ hYa
        rw [← this]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only; ring
      · push Not at hat
        rw [min_eq_right ((hat.le).trans (h.le i)), min_eq_right hat.le]; simp
  · have i1 := (hYc2 i).integrable_mul ((hB.memLp (min (b i) t)).sub (hB.memLp (min (a i) t)))
    have i2 := (hYc2 i).integrable_mul ((hB.memLp (min (b i) s)).sub (hB.memLp (min (a i) s)))
    refine (i1.sub i2).congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply, Pi.mul_apply]; ring

end Simple

end SXI
-- ===== C =====

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false

namespace SXI

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- dyadic grid of `[0,T]`. -/
noncomputable def gridT (T : ℝ≥0) (n k : ℕ) : ℝ≥0 := ((min k (2 ^ n) : ℕ) : ℝ≥0) * T / 2 ^ n

theorem gridT_mono (T : ℝ≥0) (n : ℕ) : Monotone (gridT T n) := by
  intro k l hkl
  unfold gridT
  gcongr

theorem gridT_top (T : ℝ≥0) (n : ℕ) : gridT T n (2 ^ n) = T := by
  unfold gridT
  rw [min_self]
  push_cast
  field_simp

theorem gridT_le (T : ℝ≥0) (n k : ℕ) : gridT T n k ≤ T := by
  unfold gridT
  have h : ((min k (2 ^ n) : ℕ) : ℝ≥0) ≤ 2 ^ n := by exact_mod_cast min_le_right _ _
  calc _ ≤ (2 ^ n : ℝ≥0) * T / 2 ^ n := by gcongr
     _ = T := by field_simp

theorem gridT_succ (T : ℝ≥0) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    gridT T n k = gridT T (n + 1) (2 * k) := by
  unfold gridT
  rw [min_eq_left hk, min_eq_left (by rw [pow_succ]; omega)]
  push_cast
  rw [pow_succ]
  field_simp

/-- **Weak-type maximal inequality** for a continuous martingale. -/
theorem max_ineq {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → MeasurableSpace Ω}
    (hFm : Monotone F) (hFle : ∀ t, F t ≤ mΩ) {M : ℝ≥0 → Ω → ℝ}
    (hadapt : ∀ t, Measurable[F t] (M t)) (hint : ∀ t, Integrable (M t) P)
    (hcont : ∀ ω, Continuous fun t => M t ω)
    (hmart : ∀ s t, s ≤ t → ∀ A, MeasurableSet[F s] A →
      ∫ ω in A, M t ω ∂P = ∫ ω in A, M s ω ∂P)
    (T : ℝ≥0) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ t ≤ T, (ε : ℝ) < |M t ω|} ≤ ENNReal.ofReal (∫ ω, |M T ω| ∂P) := by
  -- discrete maximal inequality on each dyadic grid
  let E : ℕ → Set Ω := fun n =>
    {ω | (ε : ℝ) ≤ (range (2 ^ n + 1)).sup' nonempty_range_add_one fun k => |M (gridT T n k) ω|}
  have hE : ∀ n, (ε : ℝ≥0∞) * P (E n) ≤ ENNReal.ofReal (∫ ω, |M T ω| ∂P) := by
    intro n
    let 𝒢 : Filtration ℕ mΩ :=
      { seq := fun k => F (gridT T n k)
        mono' := fun k l h => hFm (gridT_mono T n h)
        le' := fun k => hFle _ }
    let f : ℕ → Ω → ℝ := fun k => M (gridT T n k)
    have hmg : Martingale f 𝒢 P := by
      refine martingale_of_setIntegral_eq_succ (fun k => ?_) (fun k => hint _) ?_
      · exact (hadapt (gridT T n k)).stronglyMeasurable
      · intro k A hA
        exact (hmart _ _ (gridT_mono T n (Nat.le_succ k)) A hA).symm
    have hsub : Submartingale (f⁺ + (-f)⁺) 𝒢 P :=
      hmg.submartingale.pos.add hmg.neg.submartingale.pos
    have habs : (f⁺ + (-f)⁺) = fun k ω => |f k ω| := by
      funext k ω
      show max (f k ω) 0 + max (-f k ω) 0 = |f k ω|
      rcases le_total (f k ω) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    rw [habs] at hsub
    have hmax := maximal_ineq hsub (fun k ω => abs_nonneg _) (ε := ε) (2 ^ n)
    refine hmax.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [f, gridT_top]
    exact setIntegral_le_integral (hint T).abs (Filter.Eventually.of_forall fun ω => abs_nonneg _)
  have hmono : Monotone E := by
    refine monotone_nat_of_le_succ fun n ω hω => ?_
    simp only [E, Set.mem_setOf_eq, Finset.le_sup'_iff, Finset.mem_range] at hω ⊢
    obtain ⟨k, hk, hkε⟩ := hω
    refine ⟨2 * k, by rw [pow_succ]; omega, ?_⟩
    rwa [← gridT_succ T n k (by omega)]
  have hsub : {ω | ∃ t ≤ T, (ε : ℝ) < |M t ω|} ⊆ ⋃ n, E n := by
    rintro ω ⟨t, htT, ht⟩
    have hc : ContinuousAt (fun s => |M s ω|) t := ((hcont ω).abs).continuousAt
    have hev : ∀ᶠ s in 𝓝 t, (ε : ℝ) < |M s ω| := hc.eventually (lt_mem_nhds ht)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    -- choose n with T / 2^n < δ
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (T : ℝ) / 2 ^ n < δ := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ / ((T:ℝ) + 1) by positivity)
        (show (1/2 : ℝ) < 1 by norm_num)
      refine ⟨n, ?_⟩
      have hT1 : (T : ℝ) < T + 1 := by linarith
      rw [one_div_pow] at hn
      calc (T : ℝ) / 2 ^ n = T * (1 / 2 ^ n) := by ring
        _ ≤ (T + 1) * (1 / 2 ^ n) := by gcongr
        _ < (T + 1) * (δ / (T + 1)) := by gcongr
        _ = δ := by field_simp
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    simp only [E, Set.mem_setOf_eq, Finset.le_sup'_iff, Finset.mem_range]
    -- k = floor(t 2^n / T)
    by_cases hT : T = 0
    · refine ⟨0, by positivity, ?_⟩
      have : t = 0 := le_antisymm (hT ▸ htT) bot_le
      have e : gridT T n 0 = t := by simp [gridT, this]
      rw [e]; exact ht.le
    set k : ℕ := ⌊(t : ℝ) * 2 ^ n / T⌋₊ with hk
    have hTpos : (0 : ℝ) < T := by positivity
    have hk1 : (k : ℝ) ≤ (t : ℝ) * 2 ^ n / T := Nat.floor_le (by positivity)
    have hk2 : (t : ℝ) * 2 ^ n / T < k + 1 := Nat.lt_floor_add_one _
    have hkn : k ≤ 2 ^ n := by
      refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ hTpos]
      have : (t:ℝ) ≤ T := htT
      push_cast; nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) n]
    refine ⟨k, by omega, ?_⟩
    refine (hball ?_).le
    rw [NNReal.dist_eq]
    unfold gridT
    rw [min_eq_left hkn]
    push_cast
    have h2 : (0:ℝ) < 2 ^ n := by positivity
    rw [abs_lt]
    constructor
    · -- k T / 2^n - t > -δ
      have : (t : ℝ) * 2 ^ n / T - 1 < k := by linarith
      have h3 : (t : ℝ) - T / 2 ^ n < k * T / 2 ^ n := by
        have := mul_lt_mul_of_pos_right this (show (0:ℝ) < T / 2 ^ n by positivity)
        have e1 : ((t : ℝ) * 2 ^ n / T - 1) * (T / 2 ^ n) = t - T / 2 ^ n := by
          field_simp
        rw [e1] at this
        calc _ < (k:ℝ) * (T / 2 ^ n) := this
          _ = _ := by ring
      linarith
    · have h3 : (k : ℝ) * T / 2 ^ n ≤ t := by
        have := mul_le_mul_of_nonneg_right hk1 (show (0:ℝ) ≤ T / 2 ^ n by positivity)
        have e1 : (t : ℝ) * 2 ^ n / T * (T / 2 ^ n) = t := by field_simp
        rw [e1] at this
        calc (k : ℝ) * T / 2 ^ n = k * (T / 2 ^ n) := by ring
          _ ≤ t := this
      linarith [hδ]
  calc (ε : ℝ≥0∞) * P {ω | ∃ t ≤ T, (ε : ℝ) < |M t ω|}
      ≤ (ε : ℝ≥0∞) * P (⋃ n, E n) := by gcongr
    _ = (ε : ℝ≥0∞) * ⨆ n, P (E n) := by rw [hmono.measure_iUnion]
    _ = ⨆ n, (ε : ℝ≥0∞) * P (E n) := ENNReal.mul_iSup _ _
    _ ≤ _ := iSup_le hE

end SXI
-- ===== D =====

open MeasureTheory ProbabilityTheory Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false

namespace SXI

/-- step function of mesh `h` with `K` cells and values `a k` on `(kh,(k+1)h]`. -/
noncomputable def stepH (h : ℝ) (K : ℕ) (a : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ k ∈ range K, if (k : ℝ) * h < u ∧ u ≤ ((k : ℝ) + 1) * h then a k else 0

/-- average of `f` over the previous cell `((k-1)h, kh]`, zero for `k = 0`. -/
noncomputable def cavg (f : ℝ → ℝ) (h : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (1 / h) * ∫ v in ((k : ℝ) - 1) * h..(k : ℝ) * h, f v

theorem stepH_eq_cell {h : ℝ} (hh : 0 < h) (K : ℕ) (a : ℕ → ℝ) {u : ℝ} (hu0 : 0 < u)
    (huK : u ≤ K * h) :
    ∃ k : ℕ, k < K ∧ (k : ℝ) * h < u ∧ u ≤ ((k : ℝ) + 1) * h ∧ stepH h K a u = a k := by
  have hx0 : 0 < u / h := div_pos hu0 hh
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = ⌈u / h⌉₊ := ⟨⌈u / h⌉₊ - 1, by
    have := Nat.ceil_pos.2 hx0; omega⟩
  have hkR : (k : ℝ) + 1 = ⌈u / h⌉₊ := by exact_mod_cast hk
  have hlt : (k : ℝ) < u / h := by have := Nat.ceil_lt_add_one hx0.le; linarith
  have hge : u / h ≤ (k : ℝ) + 1 := by rw [hkR]; exact Nat.le_ceil _
  have hk2 : k < K := by
    have : ⌈u / h⌉₊ ≤ K := Nat.ceil_le.2 (by rw [div_le_iff₀ hh]; exact huK)
    omega
  have hlo : (k : ℝ) * h < u := by rwa [lt_div_iff₀ hh] at hlt
  have hhi : u ≤ ((k : ℝ) + 1) * h := by rwa [div_le_iff₀ hh] at hge
  refine ⟨k, hk2, hlo, hhi, ?_⟩
  unfold stepH
  rw [Finset.sum_eq_single k]
  · rw [if_pos ⟨hlo, hhi⟩]
  · intro l _ hlk
    rw [if_neg]
    rintro ⟨h1, h1'⟩
    rcases lt_or_gt_of_ne hlk with hl | hl
    · have hl' : (l : ℝ) + 1 ≤ k := by exact_mod_cast hl
      nlinarith
    · have hl' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hl
      nlinarith
  · intro hk'; exact absurd (Finset.mem_range.2 hk2) hk'

theorem measurable_stepH (h : ℝ) (K : ℕ) (a : ℕ → ℝ) : Measurable (stepH h K a) := by
  unfold stepH
  refine Finset.measurable_sum _ fun k _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_le measurable_id measurable_const)

theorem abs_stepH_le (h : ℝ) (K : ℕ) (a : ℕ → ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ k, |a k| ≤ C) (u : ℝ) (hh : 0 < h) : |stepH h K a u| ≤ C := by
  by_cases hu : 0 < u ∧ u ≤ K * h
  · obtain ⟨k, -, -, -, e⟩ := stepH_eq_cell hh K a hu.1 hu.2
    rw [e]; exact hC k
  · have : stepH h K a u = 0 := by
      unfold stepH
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply hu
      have hk' : (k : ℝ) + 1 ≤ K := by exact_mod_cast Finset.mem_range.1 hk
      refine ⟨lt_of_le_of_lt (by positivity) h1, h2.trans (by nlinarith)⟩
    rw [this, abs_zero]; exact hC0

theorem abs_cavg_le {f : ℝ → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ u, |f u| ≤ C) {h : ℝ}
    (hh : 0 < h) (k : ℕ) : |cavg f h k| ≤ C := by
  unfold cavg
  split_ifs
  · simp [hC0]
  · rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / h)]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := ((k : ℝ) - 1) * h) (b := (k : ℝ) * h) (f := f) (C := C)
      (fun x _ => by rw [Real.norm_eq_abs]; exact hC x)
    rw [Real.norm_eq_abs] at h2
    have e : (k : ℝ) * h - ((k : ℝ) - 1) * h = h := by ring
    rw [e, abs_of_pos hh] at h2
    calc 1 / h * |∫ v in ((k : ℝ) - 1) * h..(k : ℝ) * h, f v| ≤ 1 / h * (C * h) := by gcongr
      _ = C := by field_simp

theorem cavg_sub_le {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ u, |f u| ≤ C) {h : ℝ}
    (hh : 0 < h) {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hlo : (k : ℝ) * h < u)
    (hhi : u ≤ ((k : ℝ) + 1) * h) :
    |cavg f h k - f u| ≤ 4 * ⨍ v in closedBall u (2 * h), ‖f v - f u‖ := by
  have hk0 : k ≠ 0 := by omega
  have hle : ((k : ℝ) - 1) * h ≤ (k : ℝ) * h := by nlinarith
  have hint : IntervalIntegrable f volume (((k : ℝ) - 1) * h) ((k : ℝ) * h) := by
    refine (intervalIntegrable_const (c := C)).mono_fun hf.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun v => by
      show ‖f v‖ ≤ ‖C‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hC v).trans (le_abs_self C)
  have e1 : cavg f h k - f u =
      (1 / h) * ∫ v in ((k : ℝ) - 1) * h..(k : ℝ) * h, (f v - f u) := by
    unfold cavg
    rw [if_neg hk0, intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  have hsub : Set.Ioc (((k : ℝ) - 1) * h) ((k : ℝ) * h) ⊆ closedBall u (2 * h) := by
    intro v hv
    rw [mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> nlinarith [hv.1, hv.2]
  have hbint : IntegrableOn (fun v => ‖f v - f u‖) (closedBall u (2 * h)) volume := by
    refine Measure.integrableOn_of_bounded (M := 2 * C) (measure_closedBall_lt_top).ne
      ((hf.sub measurable_const).norm.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun v => ?_
    rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hC v, hC u])
  have hav : ⨍ v in closedBall u (2 * h), ‖f v - f u‖ =
      (1 / (4 * h)) * ∫ v in closedBall u (2 * h), ‖f v - f u‖ := by
    rw [setAverage_eq, Measure.real_def, Real.volume_closedBall, smul_eq_mul,
      ENNReal.toReal_ofReal (by positivity)]
    field_simp
    ring
  rw [e1, hav, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / h)]
  have h3 : |∫ v in ((k : ℝ) - 1) * h..(k : ℝ) * h, (f v - f u)| ≤
      ∫ v in closedBall u (2 * h), ‖f v - f u‖ := by
    rw [intervalIntegral.integral_of_le hle]
    refine (abs_integral_le_integral_abs).trans ?_
    simp_rw [← Real.norm_eq_abs]
    exact setIntegral_mono_set hbint (Filter.Eventually.of_forall fun v => norm_nonneg _)
      (Filter.Eventually.of_forall hsub)
  calc 1 / h * |∫ v in ((k : ℝ) - 1) * h..(k : ℝ) * h, (f v - f u)|
      ≤ 1 / h * ∫ v in closedBall u (2 * h), ‖f v - f u‖ := by gcongr
    _ = 4 * (1 / (4 * h) * ∫ v in closedBall u (2 * h), ‖f v - f u‖) := by field_simp

/-- **Shifted cell averages converge in `L²[0,T]`** for bounded measurable functions. -/
theorem stepH_cavg_tendsto {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ u, |f u| ≤ C)
    {T : ℝ} (hT : 0 ≤ T) {h : ℕ → ℝ} (hpos : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    {K : ℕ → ℕ} (hK : ∀ᶠ n in atTop, T ≤ K n * h n) :
    Tendsto (fun n => ∫ u in (0:ℝ)..T, (stepH (h n) (K n) (cavg f (h n)) u - f u) ^ 2)
      atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hloc : LocallyIntegrable f volume := by
    refine (locallyIntegrable_const (μ := volume) C).mono hf.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun v => by
      show ‖f v‖ ≤ ‖C‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hC v).trans (le_abs_self C)
  have hδ : Tendsto (fun n => 2 * h n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
    · simpa using hlim.const_mul 2
    · show 0 < 2 * h n; linarith [hpos n]
  have hLeb := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := volume) hloc 1
  suffices H : Tendsto (fun n => ∫ u in (0:ℝ)..T, (stepH (h n) (K n) (cavg f (h n)) u - f u) ^ 2)
      atTop (𝓝 (∫ u in (0:ℝ)..T, (fun _ => (0:ℝ)) u)) by simpa using H
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℕ)) (E := ℝ) (μ := volume) (f := fun _ => (0:ℝ)) (fun _ => (2 * C) ^ 2)
    (Filter.Eventually.of_forall fun n => ?_) (Filter.Eventually.of_forall fun n => ?_)
    (intervalIntegrable_const (μ := volume)) ?_
  · exact (((measurable_stepH _ _ _).sub hf).pow_const 2).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u _ => ?_
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    refine (abs_sub _ _).trans ?_
    have := abs_stepH_le (h n) (K n) (cavg f (h n)) hC0 (abs_cavg_le hC0 hC (hpos n)) u (hpos n)
    linarith [hC u]
  · filter_upwards [hLeb] with u hu hmem
    rw [Set.uIoc_of_le hT] at hmem
    have hu' := hu (w := fun _ => u) (δ := fun n => 2 * h n) hδ
      (Filter.Eventually.of_forall fun n => by simp [mem_closedBall]; exact (hpos n).le)
    -- eventually h n < u
    have hev : ∀ᶠ n in atTop, h n < u := (hlim.eventually (gt_mem_nhds hmem.1))
    have hbound : ∀ᶠ n in atTop, (stepH (h n) (K n) (cavg f (h n)) u - f u) ^ 2 ≤
        (4 * ⨍ v in closedBall u (2 * h n), ‖f v - f u‖) ^ 2 := by
      filter_upwards [hev, hK] with n hn hKn
      obtain ⟨k, -, hlo, hhi, e⟩ := stepH_eq_cell (hpos n) (K n) (cavg f (h n)) hmem.1
        (hmem.2.trans hKn)
      have hk : 1 ≤ k := by
        by_contra hk0
        push Not at hk0
        have : k = 0 := by omega
        subst this
        simp at hhi
        linarith
      rw [e, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (cavg_sub_le hf hC (hpos n) hk hlo hhi) 2
    have hb0 : Tendsto (fun n => (4 * ⨍ v in closedBall u (2 * h n), ‖f v - f u‖) ^ 2)
        atTop (𝓝 0) := by
      have := (hu'.const_mul 4).pow 2
      simpa using this
    exact squeeze_zero' (Filter.Eventually.of_forall fun n => sq_nonneg _) hbound hb0

end SXI
-- ===== E =====

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false

namespace SXI

theorem geom_cauchy_limit {F : ℕ → ℝ≥0 → ℝ} (hF : ∀ k, Continuous (F k)) {K : ℕ}
    (hK : ∀ k, K ≤ k → ∀ t : ℝ≥0, t ≤ k → |F (k + 1) t - F k t| ≤ (1 / 2 : ℝ) ^ k) :
    (∀ t, CauchySeq fun k => F k t) ∧
    (∀ (t : ℝ≥0) (m : ℕ), K ≤ m → t ≤ m →
      |F m t - limUnder atTop (fun k => F k t)| ≤ 2 * (1 / 2 : ℝ) ^ m) ∧
    Continuous (fun t => limUnder atTop fun k => F k t) := by
  have hstep : ∀ (t : ℝ≥0) (m : ℕ), K ≤ m → t ≤ m → ∀ n : ℕ,
      dist (F (n + m) t) (F (n + 1 + m) t) ≤ 2 * (1 / 2 : ℝ) ^ m / 2 / 2 ^ n := by
    intro t m hKm htm n
    rw [dist_comm, Real.dist_eq, show n + 1 + m = n + m + 1 by omega]
    have h1 := hK (n + m) (by omega) t (htm.trans (by exact_mod_cast Nat.le_add_left m n))
    have h2 : (1 / 2 : ℝ) ^ (n + m) = 2 * (1 / 2 : ℝ) ^ m / 2 / 2 ^ n := by
      rw [pow_add, div_pow, one_pow]; field_simp
    linarith
  have hcau : ∀ t, CauchySeq fun k => F k t := by
    intro t
    set m := max K ⌈t⌉₊
    have htm : t ≤ (m : ℝ≥0) := (Nat.le_ceil t).trans (by exact_mod_cast le_max_right K ⌈t⌉₊)
    exact (cauchySeq_shift m).1 (cauchySeq_of_le_geometric_two (C := 2 * (1 / 2 : ℝ) ^ m)
      (hstep t m (le_max_left _ _) htm))
  have hbd : ∀ (t : ℝ≥0) (m : ℕ), K ≤ m → t ≤ m →
      |F m t - limUnder atTop (fun k => F k t)| ≤ 2 * (1 / 2 : ℝ) ^ m := by
    intro t m hKm htm
    have hlim : Tendsto (fun n => F (n + m) t) atTop (𝓝 (limUnder atTop fun k => F k t)) :=
      (hcau t).tendsto_limUnder.comp (tendsto_add_atTop_nat m)
    have := dist_le_of_le_geometric_two_of_tendsto (C := 2 * (1 / 2 : ℝ) ^ m)
      (hstep t m hKm htm) hlim 0
    simpa [Real.dist_eq] using this
  refine ⟨hcau, hbd, ?_⟩
  refine continuous_iff_continuousAt.2 fun t0 => ?_
  refine continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  set m := max (max K (⌈t0⌉₊ + 1)) n0
  refine ⟨{t | t < ((⌈t0⌉₊ + 1 : ℕ) : ℝ≥0)}, ?_, F m, (hF m).continuousAt, fun y hy => ?_⟩
  · refine (isOpen_lt continuous_id continuous_const).mem_nhds ?_
    show t0 < ((⌈t0⌉₊ + 1 : ℕ) : ℝ≥0)
    exact (Nat.le_ceil t0).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  · apply hεu
    have hym : y ≤ (m : ℝ≥0) := (le_of_lt hy).trans (by
      exact_mod_cast (le_max_right K (⌈t0⌉₊ + 1)).trans (le_max_left _ n0))
    have h1 := hbd y m ((le_max_left _ _).trans (le_max_left _ _)) hym
    have h2 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ n0 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
    rw [dist_comm, Real.dist_eq]
    linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem abs_le_sq_div (x c : ℝ) (hc : 0 < c) : |x| ≤ (x ^ 2 / c + c) / 2 := by
  have h := sq_nonneg (|x| - c)
  rw [sub_sq, sq_abs] at h
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), div_add' _ _ _ hc.ne', le_div_iff₀ hc] at *
  nlinarith [abs_nonneg x]

theorem integral_sq_le_of_lintegral {P : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P ≤ ENNReal.ofReal δ) :
    MemLp f 2 P ∧ ∫ ω, f ω ^ 2 ∂P ≤ δ := by
  have hfin : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P < ∞ := h.trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable (fun ω => f ω ^ 2) P := by
    refine ⟨(hf.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω => sq_nonneg _)]
    exact hfin
  refine ⟨(memLp_two_iff_integrable_sq hf).2 hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => sq_nonneg _)
    (hf.pow 2)]
  exact ENNReal.toReal_le_of_le_ofReal hδ h

/-- **Continuous `L²` limits of Cauchy sequences of continuous martingales.** -/
theorem exists_cont_limit {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → MeasurableSpace Ω}
    (hFm : Monotone F) (hFle : ∀ t, F t ≤ mΩ)
    (hnull : ∀ N, MeasurableSet N → P N = 0 → MeasurableSet[F 0] N)
    {I : ℕ → ℝ≥0 → Ω → ℝ} (hIc : ∀ n ω, Continuous fun t => I n t ω)
    (hIa : ∀ n t, Measurable[F t] (I n t)) (hI2 : ∀ n t, MemLp (I n t) 2 P)
    (hImart : ∀ n s t, s ≤ t → ∀ A, MeasurableSet[F s] A →
      ∫ ω in A, I n t ω ∂P = ∫ ω in A, I n s ω ∂P)
    (hcau : ∀ T : ℕ, ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ t ≤ (T : ℝ≥0),
      ∫ ω, (I n t ω - I m t ω) ^ 2 ∂P ≤ δ) :
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t => M t ω) ∧ (∀ t, Measurable[F t] (M t)) ∧
      (∀ t, MemLp (M t) 2 P) ∧
      (∀ t, ∀ δ > 0, ∃ N, ∀ n ≥ N, ∫ ω, (I n t ω - M t ω) ^ 2 ∂P ≤ δ) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => I (φ k) t ω) atTop (𝓝 (M t ω)) := by
  have hIm : ∀ n t, Measurable (I n t) := fun n t => (hIa n t).mono (hFle t) le_rfl
  choose Nk hNk using fun k : ℕ => hcau k ((1 / 16 : ℝ) ^ k) (by positivity)
  let φ : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup Nk + k
  have hφmono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have : (Finset.range (k + 1)).sup Nk ≤ (Finset.range (k + 1 + 1)).sup Nk :=
      Finset.sup_mono (Finset.range_subset_range.2 (Nat.le_succ _))
    show (Finset.range (k + 1)).sup Nk + k < (Finset.range (k + 1 + 1)).sup Nk + (k + 1)
    omega
  have hφN : ∀ k, Nk k ≤ φ k := fun k =>
    (Finset.le_sup (f := Nk) (Finset.mem_range.2 (Nat.lt_succ_self k))).trans (Nat.le_add_right _ _)
  have hφge : ∀ k, k ≤ φ k := fun k => Nat.le_add_left _ _
  -- the bad events
  let Δ : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω => I (φ (k + 1)) t ω - I (φ k) t ω
  let E : ℕ → Set Ω := fun k => {ω | ∃ t ≤ (k : ℝ≥0), (((1 / 2 : ℝ≥0) ^ k : ℝ≥0) : ℝ) < |Δ k t ω|}
  have hPE : ∀ k, P (E k) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    intro k
    have hmax := max_ineq hFm hFle (M := Δ k)
      (fun t => (hIa _ t).sub (hIa _ t))
      (fun t => ((hI2 _ t).integrable one_le_two).sub ((hI2 _ t).integrable one_le_two))
      (fun ω => (hIc _ ω).sub (hIc _ ω))
      (fun s t hst A hA => by
        simp only [Δ]
        rw [integral_sub ((hI2 _ t).integrable one_le_two).integrableOn
          ((hI2 _ t).integrable one_le_two).integrableOn,
          integral_sub ((hI2 _ s).integrable one_le_two).integrableOn
          ((hI2 _ s).integrable one_le_two).integrableOn,
          hImart _ s t hst A hA, hImart _ s t hst A hA])
      (k : ℝ≥0) ((1 / 2 : ℝ≥0) ^ k)
    have hsq : ∫ ω, Δ k k ω ^ 2 ∂P ≤ (1 / 16 : ℝ) ^ k :=
      hNk k (φ (k + 1)) ((hφN k).trans (hφmono.monotone (Nat.le_succ k)))
        (φ k) (hφN k) k le_rfl
    have hΔ2 : MemLp (Δ k k) 2 P := (hI2 _ _).sub (hI2 _ _)
    have hc : (0:ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    have habs : ∫ ω, |Δ k k ω| ∂P ≤ (1 / 4 : ℝ) ^ k := by
      calc ∫ ω, |Δ k k ω| ∂P ≤ ∫ ω, (Δ k k ω ^ 2 / (1 / 4 : ℝ) ^ k + (1 / 4 : ℝ) ^ k) / 2 ∂P := by
            refine integral_mono (hΔ2.integrable one_le_two).abs ?_
              (fun ω => abs_le_sq_div _ _ hc)
            exact (((hΔ2.integrable_sq.div_const _).add (integrable_const _)).div_const _)
        _ = ((∫ ω, Δ k k ω ^ 2 ∂P) / (1 / 4 : ℝ) ^ k + (1 / 4 : ℝ) ^ k) / 2 := by
            rw [integral_div, integral_add (hΔ2.integrable_sq.div_const _) (integrable_const _),
              integral_div, integral_const, probReal_univ, one_smul]
        _ ≤ ((1 / 16 : ℝ) ^ k / (1 / 4 : ℝ) ^ k + (1 / 4 : ℝ) ^ k) / 2 := by gcongr
        _ = (1 / 4 : ℝ) ^ k := by
            rw [show (1 / 16 : ℝ) = (1 / 4) * (1 / 4) by norm_num, mul_pow]; field_simp; ring
    have h1 : (((1 / 2 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) * P (E k) ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ k) :=
      hmax.trans (ENNReal.ofReal_le_ofReal habs)
    have hpos : (((1 / 2 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
      simp
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.coe_ne_top)] at h1
    refine h1.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    push_cast
    rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, mul_pow]; field_simp
  have hsum : (∑' k, P (E k)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' k, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) ?_
      (ENNReal.tsum_le_tsum hPE)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  have hae := measure_setOfPred_frequently_eq_zero (μ := P) (p := fun k ω => ω ∈ E k) hsum
  set S : Set Ω := {ω | ∃ᶠ k in atTop, ω ∈ E k} with hS
  set N : Set Ω := toMeasurable P S with hN
  have hNmeas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hPN : P N = 0 := by rw [hN, measure_toMeasurable]; exact hae
  have hN0 : MeasurableSet[F 0] N := hnull N hNmeas hPN
  classical
  -- good ω
  have hgood : ∀ ω, ω ∉ N →
      (∀ t, CauchySeq fun k => I (φ k) t ω) ∧
      Continuous (fun t => limUnder atTop fun k => I (φ k) t ω) := by
    intro ω hω
    have hωS : ω ∉ S := fun h => hω (subset_toMeasurable _ _ h)
    have hωS' : ∀ᶠ k in atTop, ω ∉ E k := by
      have : ¬ ∃ᶠ k in atTop, ω ∈ E k := hωS
      exact Filter.not_frequently.1 this
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hωS'
    have := geom_cauchy_limit (F := fun k t => I (φ k) t ω) (fun k => hIc _ ω) (K := K)
      (fun k hk t ht => by
        have h := hK k hk
        simp only [E, Set.mem_setOf_eq, not_exists, not_and, not_lt] at h
        have := h t ht
        simpa [Δ, NNReal.coe_pow] using this)
    exact ⟨this.1, this.2.2⟩
  let M : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else limUnder atTop fun k => I (φ k) t ω
  have hMlim : ∀ t ω, Tendsto (fun k => if ω ∈ N then 0 else I (φ k) t ω) atTop (𝓝 (M t ω)) := by
    intro t ω
    by_cases hω : ω ∈ N
    · simp only [M, hω, if_true]; exact tendsto_const_nhds
    · simp only [M, hω, if_false]; exact ((hgood ω hω).1 t).tendsto_limUnder
  have hMmeas : ∀ t, Measurable[F t] (M t) := by
    intro t
    letI := F t
    refine measurable_of_tendsto_metrizable (fun k => ?_) (tendsto_pi_nhds.2 (hMlim t))
    exact Measurable.ite (hFm bot_le N hN0) measurable_const (hIa _ t)
  have hae_good : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hPN
  have hconv : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => I (φ k) t ω) atTop (𝓝 (M t ω)) := by
    filter_upwards [hae_good] with ω hω t
    have := hMlim t ω
    simpa [hω] using this
  -- L² closeness via Fatou
  have hL2 : ∀ t, ∀ δ > 0, ∃ N0, ∀ n ≥ N0,
      MemLp (fun ω => I n t ω - M t ω) 2 P ∧ ∫ ω, (I n t ω - M t ω) ^ 2 ∂P ≤ δ := by
    intro t δ hδ
    obtain ⟨N0, hN0'⟩ := hcau ⌈t⌉₊ δ hδ
    refine ⟨N0, fun n hn => ?_⟩
    have htT : t ≤ ((⌈t⌉₊ : ℕ) : ℝ≥0) := Nat.le_ceil t
    have hMm : Measurable (M t) := (hMmeas t).mono (hFle t) le_rfl
    refine integral_sq_le_of_lintegral ((hIm n t).sub hMm).aestronglyMeasurable hδ.le ?_
    have hfat := lintegral_liminf_le' (μ := P) (u := atTop)
      (f := fun k ω => ENNReal.ofReal ((I n t ω - I (φ k) t ω) ^ 2))
      (fun k => (((hIm n t).sub (hIm _ t)).pow_const 2).ennreal_ofReal.aemeasurable)
    calc ∫⁻ ω, ENNReal.ofReal ((I n t ω - M t ω) ^ 2) ∂P
        = ∫⁻ ω, liminf (fun k => ENNReal.ofReal ((I n t ω - I (φ k) t ω) ^ 2)) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hconv] with ω hω
          refine (Tendsto.liminf_eq ?_).symm
          exact (ENNReal.continuous_ofReal.tendsto _).comp
            (((tendsto_const_nhds.sub (hω t)).pow 2))
      _ ≤ liminf (fun k => ∫⁻ ω, ENNReal.ofReal ((I n t ω - I (φ k) t ω) ^ 2) ∂P) atTop := hfat
      _ ≤ ENNReal.ofReal δ := by
          refine liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_)
          filter_upwards [Filter.eventually_ge_atTop N0] with k hk
          have hk' : N0 ≤ φ k := hk.trans (hφge k)
          have hi : Integrable (fun ω => (I n t ω - I (φ k) t ω) ^ 2) P :=
            ((hI2 n t).sub (hI2 _ t)).integrable_sq
          rw [← ofReal_integral_eq_lintegral_ofReal hi
            (Filter.Eventually.of_forall fun ω => sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hN0' n hn (φ k) hk' t htT)
  refine ⟨M, fun ω => ?_, hMmeas, fun t => ?_, fun t δ hδ => ?_, φ, hφmono, hconv⟩
  · by_cases hω : ω ∈ N
    · simp only [M, hω, if_true]; exact continuous_const
    · simp only [M, hω, if_false]; exact (hgood ω hω).2
  · obtain ⟨N0, h⟩ := hL2 t 1 one_pos
    have := (hI2 N0 t).sub (h N0 le_rfl).1
    convert this using 1
    funext ω; simp
  · obtain ⟨N0, h⟩ := hL2 t δ hδ
    exact ⟨N0, fun n hn => (h n hn).2⟩

end SXI
-- ===== F =====

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false

namespace SXI

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Progressive measurability of a real process. -/
def IsProg (F : ℝ≥0 → MeasurableSpace Ω) (H : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ t : ℝ≥0, Measurable[@Prod.instMeasurableSpace ℝ Ω _ (F t)]
    (fun p : ℝ × Ω => H (min p.1.toNNReal t) p.2)

theorem prod_le_prod {m m' : MeasurableSpace Ω} (h : m' ≤ m) :
    @Prod.instMeasurableSpace ℝ Ω _ m' ≤ @Prod.instMeasurableSpace ℝ Ω _ m :=
  sup_le_sup_left (MeasurableSpace.comap_mono h) _

theorem IsProg.measurable_uncurry {F : ℝ≥0 → MeasurableSpace Ω} (hFle : ∀ t, F t ≤ mΩ)
    {H : ℝ≥0 → Ω → ℝ} (hH : IsProg F H) :
    Measurable (fun p : ℝ × Ω => H p.1.toNNReal p.2) := by
  have hm : ∀ n : ℕ, Measurable (fun p : ℝ × Ω => H (min p.1.toNNReal (n : ℝ≥0)) p.2) :=
    fun n => (hH n).mono (prod_le_prod (hFle n)) le_rfl
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun p => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈p.1.toNNReal⌉₊] with n hn
  rw [min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hn))]

theorem IsProg.measurable_path {F : ℝ≥0 → MeasurableSpace Ω} (hFle : ∀ t, F t ≤ mΩ)
    {H : ℝ≥0 → Ω → ℝ} (hH : IsProg F H) (ω : Ω) :
    Measurable (fun u : ℝ => H u.toNNReal ω) :=
  (hH.measurable_uncurry hFle).comp (measurable_id.prodMk measurable_const)

theorem intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ u, |f u| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => by show ‖f u‖ ≤ C; rw [Real.norm_eq_abs]; exact hC u)

theorem integrable_of_bdd {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

/-- measurability in `ω` of an interval integral of a jointly measurable function. -/
theorem measurable_intervalIntegral {m : MeasurableSpace Ω} {g : ℝ × Ω → ℝ}
    (hg : Measurable[@Prod.instMeasurableSpace ℝ Ω _ m] g) {a b : ℝ} (hab : a ≤ b) :
    Measurable[m] (fun ω => ∫ u in a..b, g (u, ω)) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  letI := m
  exact (StronglyMeasurable.integral_prod_left' (μ := volume.restrict (Set.Ioc a b))
    hg.stronglyMeasurable).measurable

theorem cavg_meas {F : ℝ≥0 → MeasurableSpace Ω} {H : ℝ≥0 → Ω → ℝ} (hH : IsProg F H)
    {h : ℝ} (hh : 0 ≤ h) {k : ℕ} {t : ℝ≥0} (hkt : (k : ℝ) * h ≤ t) :
    Measurable[F t] (fun ω => cavg (fun u => H u.toNNReal ω) h k) := by
  unfold cavg
  by_cases hk : k = 0
  · simp only [hk, if_true]; exact measurable_const
  simp only [hk, if_false]
  refine Measurable.const_mul ?_ _
  have e : ∀ ω, ∫ v in ((k : ℝ) - 1) * h..(k : ℝ) * h, H v.toNNReal ω =
      ∫ v in ((k : ℝ) - 1) * h..(k : ℝ) * h, (fun p : ℝ × Ω => H (min p.1.toNNReal t) p.2) (v, ω) := by
    intro ω
    refine intervalIntegral.integral_congr fun v hv => ?_
    have hle : ((k : ℝ) - 1) * h ≤ (k : ℝ) * h := by nlinarith
    rw [Set.uIcc_of_le hle] at hv
    simp only
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 (hv.2.trans hkt))]
  simp_rw [e]
  exact measurable_intervalIntegral (hH t) (by nlinarith)

/-! ### The approximating simple integrals -/

/-- left endpoints `i/2ⁿ` of the cells. -/
noncomputable def aN (n : ℕ) : Fin (n * 2 ^ n) → ℝ≥0 := fun i => (i : ℝ≥0) / 2 ^ n
/-- right endpoints `(i+1)/2ⁿ` of the cells. -/
noncomputable def bN (n : ℕ) : Fin (n * 2 ^ n) → ℝ≥0 := fun i => ((i : ℝ≥0) + 1) / 2 ^ n
/-- coefficients: average of `H` over the previous cell. -/
noncomputable def cN (H : ℝ≥0 → Ω → ℝ) (n : ℕ) : Fin (n * 2 ^ n) → Ω → ℝ :=
  fun i ω => cavg (fun u => H u.toNNReal ω) (1 / 2 ^ n) i

/-- the approximating simple stochastic integrals. -/
noncomputable def apx (B : ℝ≥0 → Ω → ℝ) (H : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  sIntT B (aN n) (bN n) (cN H n) t ω

theorem sAdm_apx {F : ℝ≥0 → MeasurableSpace Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : IsProg F H) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ u ω, |H u ω| ≤ C) (n : ℕ) :
    SAdm F (aN n) (bN n) (cN H n) C := by
  refine ⟨fun i => ?_, fun i => ?_, fun i ω => ?_⟩
  · simp only [aN, bN]; gcongr; exact le_add_of_nonneg_right zero_le_one
  · refine cavg_meas hH (by positivity) (le_of_eq ?_)
    simp only [aN]; push_cast; ring
  · exact abs_cavg_le hC0 (fun u => hC _ ω) (by positivity) _

theorem sVal_apx (H : ℝ≥0 → Ω → ℝ) (n : ℕ) (u : ℝ) (ω : Ω) :
    sVal (aN n) (bN n) (cN H n) u ω =
      stepH (1 / 2 ^ n) (n * 2 ^ n) (cavg (fun u => H u.toNNReal ω) (1 / 2 ^ n)) u := by
  unfold sVal stepH
  simp only [cN, aN, bN]
  rw [Fin.sum_univ_eq_sum_range (fun k => cavg (fun u => H u.toNNReal ω) (1 / 2 ^ n) k *
    indI ((k : ℝ≥0) / 2 ^ n : ℝ≥0) (((k : ℝ≥0) + 1) / 2 ^ n : ℝ≥0) u)]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold indI
  have e1 : (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ) = (k : ℝ) * (1 / 2 ^ n) := by push_cast; ring
  have e2 : ((((k : ℝ≥0) + 1) / 2 ^ n : ℝ≥0) : ℝ) = ((k : ℝ) + 1) * (1 / 2 ^ n) := by
    push_cast; ring
  rw [e1, e2]
  split_ifs <;> simp

theorem measurable_sVal_uncurry {ι : Type*} [Fintype ι] (a b : ι → ℝ≥0) {c : ι → Ω → ℝ}
    (hc : ∀ i, Measurable (c i)) :
    Measurable (fun p : ℝ × Ω => sVal a b c p.1 p.2) := by
  unfold sVal
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((hc i).comp measurable_snd).mul ((measurable_indI _ _).comp measurable_fst)

theorem abs_sVal_apx_le (H : ℝ≥0 → Ω → ℝ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ u ω, |H u ω| ≤ C)
    (n : ℕ) (u : ℝ) (ω : Ω) : |sVal (aN n) (bN n) (cN H n) u ω| ≤ C := by
  rw [sVal_apx]
  exact abs_stepH_le _ _ _ hC0 (fun k => abs_cavg_le hC0 (fun v => hC _ ω) (by positivity) k) u
    (by positivity)

theorem sq_sub_le_four {x y C : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ C) : (x - y) ^ 2 ≤ 4 * C ^ 2 := by
  have h1 : |x - y| ≤ 2 * C := (abs_sub _ _).trans (by linarith)
  have h2 : (x - y) ^ 2 = |x - y| ^ 2 := (sq_abs _).symm
  rw [h2]
  have : 0 ≤ |x - y| := abs_nonneg _
  nlinarith

section Approx

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → MeasurableSpace Ω}
  {B : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ} {C : ℝ}

/-- the pathwise squared error of the approximating step processes on `[0,T]`. -/
theorem measurable_err (hFle : ∀ t, F t ≤ mΩ) (hH : IsProg F H) (hC0 : 0 ≤ C)
    (hC : ∀ u ω, |H u ω| ≤ C) (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    Measurable (fun ω => ∫ u in (0:ℝ)..T, (sVal (aN n) (bN n) (cN H n) u ω - H u.toNNReal ω) ^ 2) := by
  have hg : Measurable (fun p : ℝ × Ω =>
      (sVal (aN n) (bN n) (cN H n) p.1 p.2 - H p.1.toNNReal p.2) ^ 2) :=
    ((measurable_sVal_uncurry _ _ ((sAdm_apx hH hC0 hC n).measurable hFle)).sub
      (hH.measurable_uncurry hFle)).pow_const 2
  exact measurable_intervalIntegral (m := mΩ) hg hT

theorem err_bound (hC0 : 0 ≤ C) (hC : ∀ u ω, |H u ω| ≤ C) (n : ℕ) {T : ℝ} (hT : 0 ≤ T) (ω : Ω) :
    |∫ u in (0:ℝ)..T, (sVal (aN n) (bN n) (cN H n) u ω - H u.toNNReal ω) ^ 2| ≤ 4 * C ^ 2 * T := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := 4 * C ^ 2)
    (f := fun u => (sVal (aN n) (bN n) (cN H n) u ω - H u.toNNReal ω) ^ 2) (fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_sub_le_four (abs_sVal_apx_le H hC0 hC n u ω) (hC _ ω))
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT] at this
  exact this

theorem err_tendsto (hFle : ∀ t, F t ≤ mΩ) (hH : IsProg F H) (hC0 : 0 ≤ C)
    (hC : ∀ u ω, |H u ω| ≤ C) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun n => ∫ ω, (∫ u in (0:ℝ)..T,
      (sVal (aN n) (bN n) (cN H n) u ω - H u.toNNReal ω) ^ 2) ∂P) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n ω => ∫ u in (0:ℝ)..T, (sVal (aN n) (bN n) (cN H n) u ω - H u.toNNReal ω) ^ 2)
    (f := fun _ => (0:ℝ)) (fun _ => 4 * C ^ 2 * T)
    (fun n => (measurable_err hFle hH hC0 hC n hT).aestronglyMeasurable)
    (integrable_const _)
    (fun n => Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact err_bound hC0 hC n hT ω)
    (Filter.Eventually.of_forall fun ω => by
      simp_rw [sVal_apx]
      refine stepH_cavg_tendsto (hH.measurable_path hFle ω) (fun u => hC _ ω) hT
        (fun n => by positivity) ?_ ?_
      · simp_rw [one_div, ← inv_pow]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      · filter_upwards [eventually_ge_atTop ⌈T⌉₊] with n hn
        have : ((n * 2 ^ n : ℕ) : ℝ) * (1 / 2 ^ n) = n := by push_cast; field_simp
        rw [this]
        exact (Nat.le_ceil T).trans (by exact_mod_cast hn))
  simpa using h

end Approx


theorem tendsto_of_sq_bound {a e : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n (c : ℝ), 0 < c → |a n| ≤ e n / c + c * K) : Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set c : ℝ := ε / (2 * (K + 1)) with hc
  have hcpos : 0 < c := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 he (ε / 2 * c) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := h n c hcpos
  have h2 := hN n hn
  rw [Real.dist_eq, sub_zero] at h2 ⊢
  have h3 : e n / c < ε / 2 := by
    rw [div_lt_iff₀ hcpos]; exact lt_of_le_of_lt (le_abs_self _) h2
  have h4 : c * K < ε / 2 := by
    rw [hc, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

theorem abs_mul_le_sq (y z c : ℝ) (hc : 0 < c) : |y * z| ≤ z ^ 2 / c + c * y ^ 2 := by
  have h := sq_nonneg (c * |y| - |z|)
  rw [abs_mul]
  have hz : |z| ^ 2 = z ^ 2 := sq_abs z
  have hy : |y| ^ 2 = y ^ 2 := sq_abs y
  rw [sub_sq, mul_pow, hz, hy] at h
  rw [div_add' _ _ _ hc.ne', le_div_iff₀ hc]
  nlinarith [mul_nonneg (abs_nonneg y) (abs_nonneg z), sq_nonneg z, sq_nonneg y,
    mul_nonneg (mul_nonneg hc.le hc.le) (sq_nonneg y)]

/-- `L²`-pairing is continuous. -/
theorem tendsto_integral_mul_of_sq {P : Measure Ω} {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    {Z : ℕ → Ω → ℝ} (hZ : ∀ n, MemLp (Z n) 2 P)
    (h : Tendsto (fun n => ∫ ω, Z n ω ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, Y ω * Z n ω ∂P) atTop (𝓝 0) := by
  refine tendsto_of_sq_bound (K := ∫ ω, Y ω ^ 2 ∂P) (integral_nonneg fun ω => sq_nonneg _) h
    fun n c hc => ?_
  calc |∫ ω, Y ω * Z n ω ∂P| ≤ ∫ ω, |Y ω * Z n ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (Z n ω ^ 2 / c + c * Y ω ^ 2) ∂P := by
        refine integral_mono (hY.integrable_mul (hZ n)).abs ?_ fun ω => abs_mul_le_sq _ _ c hc
        exact ((hZ n).integrable_sq.div_const _).add (hY.integrable_sq.const_mul _)
    _ = (∫ ω, Z n ω ^ 2 ∂P) / c + c * ∫ ω, Y ω ^ 2 ∂P := by
        rw [integral_add ((hZ n).integrable_sq.div_const _) (hY.integrable_sq.const_mul _),
          integral_div, integral_const_mul]

/-- From the martingale identity against `L²` test variables to set integrals. -/
theorem setIntegral_eq_of_mart {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (h : ∀ Y : Ω → ℝ, Measurable[m] Y → MemLp Y 2 P → ∫ ω, Y ω * (f ω - g ω) ∂P = 0)
    {A : Set Ω} (hA : MeasurableSet[m] A) : ∫ ω in A, f ω ∂P = ∫ ω in A, g ω ∂P := by
  have hY : Measurable[m] (A.indicator fun _ => (1:ℝ)) :=
    (show Measurable[m] (fun _ : Ω => (1:ℝ)) from measurable_const).indicator hA
  have h2 : MemLp (A.indicator fun _ => (1:ℝ)) 2 P :=
    memLp_top_of_bound (hY.mono hm le_rfl).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        by_cases hω : ω ∈ A <;> simp [Set.indicator, hω]) |>.mono_exponent le_top
  have := h _ hY h2
  have e : (fun ω => A.indicator (fun _ => (1:ℝ)) ω * (f ω - g ω)) =
      A.indicator (fun ω => f ω - g ω) := by
    funext ω; by_cases hω : ω ∈ A <;> simp [Set.indicator, hω]
  rw [e, integral_indicator (hm _ hA), integral_sub hf.integrableOn hg.integrableOn] at this
  linarith

section Ito

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → MeasurableSpace Ω}
  {B : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ} {C : ℝ}

theorem measurable_sVal_path {ι : Type*} [Fintype ι] (a b : ι → ℝ≥0) (c : ι → Ω → ℝ) (ω : Ω) :
    Measurable (fun u => sVal a b c u ω) := by
  unfold sVal
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_indI _ _)

theorem apx_sub_sq_le (hB : IsFBM P F B) (hH : IsProg F H) (hC0 : 0 ≤ C)
    (hC : ∀ u ω, |H u ω| ≤ C) (n m : ℕ) {t : ℝ≥0} {T : ℝ} (htT : (t : ℝ) ≤ T) :
    ∫ ω, (apx B H n t ω - apx B H m t ω) ^ 2 ∂P ≤
      2 * ∫ ω, (∫ u in (0:ℝ)..T, (sVal (aN n) (bN n) (cN H n) u ω - H u.toNNReal ω) ^ 2) ∂P +
      2 * ∫ ω, (∫ u in (0:ℝ)..T, (sVal (aN m) (bN m) (cN H m) u ω - H u.toNNReal ω) ^ 2) ∂P := by
  have hT : 0 ≤ T := (NNReal.coe_nonneg t).trans htT
  have hn := sAdm_apx hH hC0 hC n
  have hm := sAdm_apx hH hC0 hC m
  unfold apx
  rw [sIntT_sub_isometry hB hn hm t]
  have hcm := fun k => (sAdm_apx hH hC0 hC k).measurable hB.le
  have hint1 : Integrable (fun ω => ∫ u in (0:ℝ)..t,
      (sVal (aN n) (bN n) (cN H n) u ω - sVal (aN m) (bN m) (cN H m) u ω) ^ 2) P := by
    refine integrable_of_bdd (C := 4 * C ^ 2 * t) ?_ fun ω => ?_
    · exact measurable_intervalIntegral (m := mΩ)
        (((measurable_sVal_uncurry _ _ (hcm n)).sub (measurable_sVal_uncurry _ _ (hcm m))).pow_const 2)
        (NNReal.coe_nonneg t)
    · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t:ℝ))
        (C := 4 * C ^ 2) (f := fun u =>
          (sVal (aN n) (bN n) (cN H n) u ω - sVal (aN m) (bN m) (cN H m) u ω) ^ 2) (fun u _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact sq_sub_le_four (abs_sVal_apx_le H hC0 hC n u ω) (abs_sVal_apx_le H hC0 hC m u ω))
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)] at this
      exact this
  have hint2 : ∀ k, Integrable (fun ω => ∫ u in (0:ℝ)..T,
      (sVal (aN k) (bN k) (cN H k) u ω - H u.toNNReal ω) ^ 2) P := fun k =>
    integrable_of_bdd (measurable_err hB.le hH hC0 hC k hT) (fun ω => err_bound hC0 hC k hT ω)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hint2 n).const_mul _)
    ((hint2 m).const_mul _)]
  refine integral_mono hint1 (((hint2 n).const_mul _).add ((hint2 m).const_mul _)) fun ω => ?_
  simp only
  have hii : ∀ k, IntervalIntegrable (fun u =>
      (sVal (aN k) (bN k) (cN H k) u ω - H u.toNNReal ω) ^ 2) volume 0 T := fun k =>
    intervalIntegrable_of_bdd
      (((measurable_sVal_path _ _ _ ω).sub (hH.measurable_path hB.le ω)).pow_const 2)
      (fun u => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_sub_le_four (abs_sVal_apx_le H hC0 hC k u ω) (hC _ ω)) _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hii n).const_mul _) ((hii m).const_mul _)]
  refine (intervalIntegral.integral_mono_on (NNReal.coe_nonneg t) (g := fun u =>
    2 * (sVal (aN n) (bN n) (cN H n) u ω - H u.toNNReal ω) ^ 2 +
      2 * (sVal (aN m) (bN m) (cN H m) u ω - H u.toNNReal ω) ^ 2) ?_ ?_ fun u _ => ?_).trans ?_
  · exact intervalIntegrable_of_bdd (((measurable_sVal_path _ _ _ ω).sub
      (measurable_sVal_path _ _ _ ω)).pow_const 2) (fun u => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_sub_le_four (abs_sVal_apx_le H hC0 hC n u ω) (abs_sVal_apx_le H hC0 hC m u ω)) _ _
  · exact (((hii n).const_mul 2).add ((hii m).const_mul 2)).mono_set
      (by rw [Set.uIcc_of_le (NNReal.coe_nonneg t), Set.uIcc_of_le hT]
          exact Set.Icc_subset_Icc le_rfl htT)
  · nlinarith [sq_nonneg (sVal (aN n) (bN n) (cN H n) u ω + sVal (aN m) (bN m) (cN H m) u ω
      - 2 * H u.toNNReal ω)]
  · refine intervalIntegral.integral_mono_interval le_rfl (NNReal.coe_nonneg t) htT
      (Filter.Eventually.of_forall fun u => by positivity) (((hii n).const_mul 2).add ((hii m).const_mul 2))

/-- The Itô integral of `H` against `B`: a continuous adapted `L²` process which is the `L²`
limit, at every time, of the cell-average simple integrals. -/
structure IsIto (P : Measure Ω) (F : ℝ≥0 → MeasurableSpace Ω) (B H M : ℝ≥0 → Ω → ℝ) : Prop where
  cont : ∀ ω, Continuous fun t => M t ω
  adapted : ∀ t, Measurable[F t] (M t)
  memLp : ∀ t, MemLp (M t) 2 P
  lim : ∀ t, Tendsto (fun n => ∫ ω, (apx B H n t ω - M t ω) ^ 2 ∂P) atTop (𝓝 0)

theorem exists_ito (hB : IsFBM P F B) (hnull : ∀ N, MeasurableSet N → P N = 0 → MeasurableSet[F 0] N)
    (hH : IsProg F H) (hC0 : 0 ≤ C) (hC : ∀ u ω, |H u ω| ≤ C) : ∃ M, IsIto P F B H M := by
  have hS := sAdm_apx hH hC0 hC
  obtain ⟨M, hMc, hMa, hM2, hMl, -⟩ := exists_cont_limit (P := P) hB.mono hB.le hnull
    (I := apx B H) (fun n ω => sIntT_continuous hB _ _ _ ω) (fun n t => sIntT_adapted hB (hS n) t)
    (fun n t => sIntT_memLp hB (hS n) t)
    (fun n s t hst A hA => setIntegral_eq_of_mart (hB.le s)
      ((sIntT_memLp hB (hS n) t).integrable one_le_two) ((sIntT_memLp hB (hS n) s).integrable one_le_two)
      (fun Y hYm hY2 => sIntT_mart hB (hS n) hst hYm hY2) hA)
    (fun T δ hδ => by
      have he := err_tendsto (P := P) hB.le hH hC0 hC (T := (T : ℝ)) (Nat.cast_nonneg T)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 he (δ / 4) (by positivity)
      refine ⟨N, fun n hn m hm t ht => ?_⟩
      have h1 := hN n hn
      have h2 := hN m hm
      rw [Real.dist_eq, sub_zero] at h1 h2
      have := apx_sub_sq_le (P := P) hB hH hC0 hC n m (t := t) (T := T) (by exact_mod_cast ht)
      have := le_abs_self (∫ ω, (∫ u in (0:ℝ)..T,
        (sVal (aN n) (bN n) (cN H n) u ω - H u.toNNReal ω) ^ 2) ∂P)
      have := le_abs_self (∫ ω, (∫ u in (0:ℝ)..T,
        (sVal (aN m) (bN m) (cN H m) u ω - H u.toNNReal ω) ^ 2) ∂P)
      linarith)
  refine ⟨M, ⟨hMc, hMa, hM2, fun t => ?_⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hMl t (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)]
  linarith [hN n hn]

end Ito


/-! ### Generic `L²` facts and the product measure `dt ⊗ dP` -/

theorem memLp_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : MemLp f 2 μ :=
  (memLp_top_of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)).mono_exponent le_top

theorem tendsto_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    {g : α → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => ∫ x, (f n x - g x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 (∫ x, g x ^ 2 ∂μ)) := by
  have h2 := tendsto_integral_mul_of_sq hg (fun n => (hf n).sub hg) h
  have h3 := (h.add (h2.const_mul 2)).add_const (∫ x, g x ^ 2 ∂μ)
  rw [mul_zero, add_zero, zero_add] at h3
  refine h3.congr fun n => ?_
  have i1 : Integrable (fun x => (f n x - g x) ^ 2) μ := ((hf n).sub hg).integrable_sq
  have i2 : Integrable (fun x => g x * (f n x - g x)) μ := hg.integrable_mul ((hf n).sub hg)
  have i3 : Integrable (fun x => g x ^ 2) μ := hg.integrable_sq
  simp only [Pi.sub_apply]
  rw [← integral_const_mul, ← integral_add i1 (i2.const_mul 2)]
  rw [← integral_add (f := fun x => (f n x - g x) ^ 2 + 2 * (g x * (f n x - g x)))
    (i1.add (i2.const_mul 2)) i3]
  congr 1; funext x; ring

instance isFiniteMeasure_Ioc (a b : ℝ) : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
  ⟨by simp⟩

/-- the measure `dt ⊗ dP` on `(0,T] × Ω`. -/
noncomputable def μT (P : Measure Ω) (T : ℝ) : Measure (ℝ × Ω) :=
  (volume.restrict (Set.Ioc (0:ℝ) T)).prod P

instance {P : Measure Ω} [IsFiniteMeasure P] (T : ℝ) : IsFiniteMeasure (μT P T) := by
  unfold μT; infer_instance

theorem integral_μT {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ} (hT : 0 ≤ T) {g : ℝ × Ω → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ p, |g p| ≤ C) :
    ∫ p, g p ∂(μT P T) = ∫ ω, (∫ u in (0:ℝ)..T, g (u, ω)) ∂P := by
  unfold μT
  rw [integral_prod_symm g (integrable_of_bdd hg hC)]
  simp_rw [intervalIntegral.integral_of_le hT]

/-! ### Cutting a simple process at time `s` on an event -/

/-- the indicator of an event as a real function. -/
noncomputable def ind (A : Set Ω) (ω : Ω) : ℝ := A.indicator (fun _ => (1:ℝ)) ω

theorem ind_mem {A : Set Ω} {ω : Ω} (h : ω ∈ A) : ind A ω = 1 := by simp [ind, h]
theorem ind_not_mem {A : Set Ω} {ω : Ω} (h : ω ∉ A) : ind A ω = 0 := by simp [ind, h]
theorem ind_nonneg (A : Set Ω) (ω : Ω) : 0 ≤ ind A ω := by
  by_cases h : ω ∈ A <;> simp [ind, h]
theorem ind_le_one (A : Set Ω) (ω : Ω) : ind A ω ≤ 1 := by
  by_cases h : ω ∈ A <;> simp [ind, h]
theorem abs_ind_le (A : Set Ω) (ω : Ω) : |ind A ω| ≤ 1 := by
  rw [abs_of_nonneg (ind_nonneg A ω)]; exact ind_le_one A ω
theorem ind_sq (A : Set Ω) (ω : Ω) : ind A ω ^ 2 = ind A ω := by
  by_cases h : ω ∈ A <;> simp [ind, h]
theorem measurable_ind {m : MeasurableSpace Ω} {A : Set Ω} (hA : MeasurableSet[m] A) :
    Measurable[m] (ind A) :=
  (show Measurable[m] (fun _ : Ω => (1:ℝ)) from measurable_const).indicator hA

section Cut

variable {ι : Type*} [Fintype ι]

theorem sIntT_cut (B : ℝ≥0 → Ω → ℝ) {a b : ι → ℝ≥0} (hab : ∀ i, a i ≤ b i) (c : ι → Ω → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) (ω : Ω) :
    sIntT B (fun i => max (a i) s) (fun i => max (b i) s) (fun i ω => ind A ω * c i ω) t ω =
      ind A ω * (sIntT B a b c t ω - sIntT B a b c s ω) := by
  unfold sIntT
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only
  rcases le_total (b i) s with hbs | hsb
  · have has : a i ≤ s := (hab i).trans hbs
    rw [max_eq_right has, max_eq_right hbs, min_eq_left hst, min_eq_left (hbs.trans hst),
      min_eq_left (has.trans hst), min_eq_left hbs, min_eq_left has]
    ring
  rcases le_total (a i) s with has | hsa
  · rw [max_eq_right has, max_eq_left hsb, min_eq_left hst, min_eq_left (has.trans hst),
      min_eq_right hsb, min_eq_left has]
    ring
  · rw [max_eq_left hsa, max_eq_left hsb, min_eq_right hsb, min_eq_right hsa]
    ring

theorem sVal_cut {a b : ι → ℝ≥0} (c : ι → Ω → ℝ) (s : ℝ≥0) (A : Set Ω) (u : ℝ) (ω : Ω) :
    sVal (fun i => max (a i) s) (fun i => max (b i) s) (fun i ω => ind A ω * c i ω) u ω =
      ind A ω * (if (s : ℝ) < u then sVal a b c u ω else 0) := by
  unfold sVal
  split_ifs with hsu
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold indI
    simp only [NNReal.coe_max, max_lt_iff, le_max_iff]
    by_cases h1 : (a i : ℝ) < u ∧ u ≤ b i
    · rw [if_pos h1, if_pos ⟨⟨h1.1, hsu⟩, Or.inl h1.2⟩]; ring
    · rw [if_neg h1, if_neg]; · ring
      rintro ⟨⟨h2, -⟩, h3 | h3⟩
      · exact h1 ⟨h2, h3⟩
      · linarith
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold indI
    rw [if_neg, mul_zero]
    rintro ⟨h2, -⟩
    exact hsu ((le_max_right _ _).trans_lt (by exact_mod_cast h2))

theorem SAdm.cut {F : ℝ≥0 → MeasurableSpace Ω} (hFm : Monotone F) {a b : ι → ℝ≥0}
    {c : ι → Ω → ℝ} {C : ℝ} (h : SAdm F a b c C) {s : ℝ≥0} {A : Set Ω}
    (hA : MeasurableSet[F s] A) :
    SAdm F (fun i => max (a i) s) (fun i => max (b i) s) (fun i ω => ind A ω * c i ω) C := by
  refine ⟨fun i => max_le_max (h.le i) le_rfl, fun i => ?_, fun i ω => ?_⟩
  · exact ((measurable_ind hA).mono (hFm (le_max_right _ _)) le_rfl).mul
      ((h.meas i).mono (hFm (le_max_left _ _)) le_rfl)
  · rw [abs_mul]
    calc |ind A ω| * |c i ω| ≤ 1 * |c i ω| := by gcongr; exact abs_ind_le A ω
      _ ≤ C := by rw [one_mul]; exact h.bdd i ω

end Cut


theorem squeeze_zero_two {a b c : ℕ → ℝ} (h0 : ∀ n, 0 ≤ a n) (hab : ∀ n, a n ≤ 2 * b n + 2 * c n)
    (hb : Tendsto b atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  have := (hb.const_mul 2).add (hc.const_mul 2)
  rw [mul_zero, add_zero] at this
  exact squeeze_zero h0 hab this

theorem memLp_ind_mul {P : Measure Ω} {A : Set Ω} (hA : MeasurableSet A) {X : Ω → ℝ}
    (hX : MemLp X 2 P) : MemLp (fun ω => ind A ω * X ω) 2 P := by
  have e : (fun ω => ind A ω * X ω) = A.indicator X := by
    funext ω; by_cases h : ω ∈ A <;> simp [ind, h]
  rw [e]; exact hX.indicator hA

theorem sq_ind_mul_le (A : Set Ω) (ω : Ω) (x : ℝ) : (ind A ω * x) ^ 2 ≤ x ^ 2 := by
  rw [mul_pow, ind_sq]
  have := ind_le_one A ω
  have := ind_nonneg A ω
  nlinarith [sq_nonneg x]

theorem sq_ite_le (p : Prop) [Decidable p] (x : ℝ) : (if p then x else 0) ^ 2 ≤ x ^ 2 := by
  split_ifs <;> simp [sq_nonneg]

section ItoProps

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → MeasurableSpace Ω}
  {B H M : ℝ≥0 → Ω → ℝ} {C : ℝ}

theorem IsIto.cond_isometry (hM : IsIto P F B H M) (hB : IsFBM P F B) (hH : IsProg F H)
    (hC0 : 0 ≤ C) (hC : ∀ u ω, |H u ω| ≤ C) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[F s] A) :
    ∫ ω, (ind A ω * (M t ω - M s ω)) ^ 2 ∂P =
      ∫ p, (ind A p.2 * (if (s : ℝ) < p.1 then H p.1.toNNReal p.2 else 0)) ^ 2 ∂(μT P t) := by
  have hS := sAdm_apx hH hC0 hC
  have hAm : MeasurableSet A := hB.le s _ hA
  have hindm : Measurable (fun p : ℝ × Ω => ind A p.2) := (measurable_ind hAm).comp measurable_snd
  have hlt : MeasurableSet {p : ℝ × Ω | (s : ℝ) < p.1} := measurableSet_lt measurable_const measurable_fst
  have hSm : ∀ n, Measurable (fun p : ℝ × Ω => sVal (aN n) (bN n) (cN H n) p.1 p.2) := fun n =>
    measurable_sVal_uncurry _ _ ((hS n).measurable hB.le)
  have hHm := hH.measurable_uncurry hB.le
  have hwS : ∀ n, Measurable (fun p : ℝ × Ω =>
      ind A p.2 * (if (s : ℝ) < p.1 then sVal (aN n) (bN n) (cN H n) p.1 p.2 else 0)) := fun n =>
    hindm.mul (Measurable.ite hlt (hSm n) measurable_const)
  have hwH : Measurable (fun p : ℝ × Ω =>
      ind A p.2 * (if (s : ℝ) < p.1 then H p.1.toNNReal p.2 else 0)) :=
    hindm.mul (Measurable.ite hlt hHm measurable_const)
  have bnd : ∀ (x : ℝ) (p : ℝ × Ω), |x| ≤ C →
      |ind A p.2 * (if (s : ℝ) < p.1 then x else 0)| ≤ C := by
    intro x p hx
    rw [abs_mul]
    calc |ind A p.2| * |if (s : ℝ) < p.1 then x else 0| ≤ 1 * C := by
          gcongr
          · exact abs_ind_le _ _
          · split_ifs
            · exact hx
            · simpa using hC0
      _ = C := one_mul C
  have bnd2 : ∀ (x : ℝ) (p : ℝ × Ω), |x| ≤ C →
      |(ind A p.2 * (if (s : ℝ) < p.1 then x else 0)) ^ 2| ≤ C ^ 2 := by
    intro x p hx
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (bnd x p hx) 2
  -- the identity for the approximations
  have hid : ∀ n, ∫ ω, (ind A ω * (apx B H n t ω - apx B H n s ω)) ^ 2 ∂P =
      ∫ p, (ind A p.2 * (if (s : ℝ) < p.1 then sVal (aN n) (bN n) (cN H n) p.1 p.2 else 0)) ^ 2
        ∂(μT P t) := by
    intro n
    have := sIntT_isometry hB ((hS n).cut hB.mono hA) t
    simp_rw [sIntT_cut B (hS n).le _ hst A, sVal_cut] at this
    unfold apx
    rw [this, integral_μT (NNReal.coe_nonneg t) ((hwS n).pow_const 2)
      (fun p => bnd2 _ p (abs_sVal_apx_le H hC0 hC n p.1 p.2))]
  -- convergence of the left side
  have hL : Tendsto (fun n => ∫ ω, (ind A ω * (apx B H n t ω - apx B H n s ω)) ^ 2 ∂P) atTop
      (𝓝 (∫ ω, (ind A ω * (M t ω - M s ω)) ^ 2 ∂P)) := by
    refine tendsto_integral_sq (fun n => memLp_ind_mul hAm
      ((sIntT_memLp hB (hS n) t).sub (sIntT_memLp hB (hS n) s)))
      (memLp_ind_mul hAm ((hM.memLp t).sub (hM.memLp s))) ?_
    refine squeeze_zero_two (fun n => integral_nonneg fun ω => sq_nonneg _) (fun n => ?_)
      (hM.lim t) (hM.lim s)
    have i1 : Integrable (fun ω => (apx B H n t ω - M t ω) ^ 2) P :=
      ((sIntT_memLp hB (hS n) t).sub (hM.memLp t)).integrable_sq
    have i2 : Integrable (fun ω => (apx B H n s ω - M s ω) ^ 2) P :=
      ((sIntT_memLp hB (hS n) s).sub (hM.memLp s)).integrable_sq
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
    refine integral_mono ?_ ((i1.const_mul 2).add (i2.const_mul 2)) fun ω => ?_
    · exact ((memLp_ind_mul hAm ((sIntT_memLp hB (hS n) t).sub (sIntT_memLp hB (hS n) s))).sub
        (memLp_ind_mul hAm ((hM.memLp t).sub (hM.memLp s)))).integrable_sq
    · simp only [Pi.sub_apply]
      have e : ind A ω * (apx B H n t ω - apx B H n s ω) - ind A ω * (M t ω - M s ω) =
          ind A ω * ((apx B H n t ω - M t ω) - (apx B H n s ω - M s ω)) := by ring
      rw [e]
      refine (sq_ind_mul_le A ω _).trans ?_
      unfold apx
      nlinarith [sq_nonneg (sIntT B (aN n) (bN n) (cN H n) t ω - M t ω +
        (sIntT B (aN n) (bN n) (cN H n) s ω - M s ω))]
  -- convergence of the right side
  have hR : Tendsto (fun n => ∫ p, (ind A p.2 * (if (s : ℝ) < p.1 then
      sVal (aN n) (bN n) (cN H n) p.1 p.2 else 0)) ^ 2 ∂(μT P t)) atTop
      (𝓝 (∫ p, (ind A p.2 * (if (s : ℝ) < p.1 then H p.1.toNNReal p.2 else 0)) ^ 2 ∂(μT P t))) := by
    refine tendsto_integral_sq (fun n => memLp_of_bdd (hwS n)
      (fun p => bnd _ p (abs_sVal_apx_le H hC0 hC n p.1 p.2)))
      (memLp_of_bdd hwH (fun p => bnd _ p (hC _ p.2))) ?_
    have herr := err_tendsto (P := P) hB.le hH hC0 hC (T := (t : ℝ)) (NNReal.coe_nonneg t)
    refine squeeze_zero (fun n => integral_nonneg fun p => sq_nonneg _) (fun n => ?_) herr
    have hg : Measurable (fun p : ℝ × Ω =>
        (sVal (aN n) (bN n) (cN H n) p.1 p.2 - H p.1.toNNReal p.2) ^ 2) :=
      ((hSm n).sub hHm).pow_const 2
    rw [← integral_μT (NNReal.coe_nonneg t) hg (C := 4 * C ^ 2) (fun p => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_sub_le_four (abs_sVal_apx_le H hC0 hC n p.1 p.2) (hC _ p.2))]
    refine integral_mono ?_ ?_ fun p => ?_
    · exact ((memLp_of_bdd (μ := μT P t) (hwS n)
        (fun p => bnd _ p (abs_sVal_apx_le H hC0 hC n p.1 p.2))).sub
        (memLp_of_bdd hwH (fun p => bnd _ p (hC _ p.2)))).integrable_sq
    · exact integrable_of_bdd hg (C := 4 * C ^ 2) (fun p => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_sub_le_four (abs_sVal_apx_le H hC0 hC n p.1 p.2) (hC _ p.2))
    · simp only [Pi.sub_apply]
      rw [← mul_sub]
      refine (sq_ind_mul_le A p.2 _).trans ?_
      split_ifs <;> simp [sq_nonneg]
  rw [← tendsto_nhds_unique (hL.congr hid) hR]


theorem apx_zero (B H : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : apx B H n 0 ω = 0 := by
  unfold apx sIntT
  simp

theorem IsIto.zero_ae (hM : IsIto P F B H M) : M 0 =ᵐ[P] 0 := by
  have h := hM.lim 0
  simp_rw [apx_zero, zero_sub, neg_sq] at h
  have h0 : ∫ ω, M 0 ω ^ 2 ∂P = 0 := tendsto_nhds_unique tendsto_const_nhds h
  have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (M 0 ω))
    (hM.memLp 0).integrable_sq).1 h0
  filter_upwards [this] with ω hω
  simpa using hω

theorem IsIto.mart (hM : IsIto P F B H M) (hB : IsFBM P F B) (hH : IsProg F H)
    (hC0 : 0 ≤ C) (hC : ∀ u ω, |H u ω| ≤ C) {s t : ℝ≥0} (hst : s ≤ t) {Y : Ω → ℝ}
    (hYm : Measurable[F s] Y) (hY2 : MemLp Y 2 P) :
    ∫ ω, Y ω * (M t ω - M s ω) ∂P = 0 := by
  have hS := sAdm_apx hH hC0 hC
  let Z : ℕ → Ω → ℝ := fun n ω => (apx B H n t ω - M t ω) - (apx B H n s ω - M s ω)
  have hZ2 : ∀ n, MemLp (Z n) 2 P := fun n =>
    ((sIntT_memLp hB (hS n) t).sub (hM.memLp t)).sub ((sIntT_memLp hB (hS n) s).sub (hM.memLp s))
  have hZ : Tendsto (fun n => ∫ ω, Z n ω ^ 2 ∂P) atTop (𝓝 0) := by
    refine squeeze_zero_two (fun n => integral_nonneg fun ω => sq_nonneg _) (fun n => ?_)
      (hM.lim t) (hM.lim s)
    have i1 : Integrable (fun ω => (apx B H n t ω - M t ω) ^ 2) P :=
      ((sIntT_memLp hB (hS n) t).sub (hM.memLp t)).integrable_sq
    have i2 : Integrable (fun ω => (apx B H n s ω - M s ω) ^ 2) P :=
      ((sIntT_memLp hB (hS n) s).sub (hM.memLp s)).integrable_sq
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
    refine integral_mono (hZ2 n).integrable_sq ((i1.const_mul 2).add (i2.const_mul 2)) fun ω => ?_
    simp only [Z]
    nlinarith [sq_nonneg (apx B H n t ω - M t ω + (apx B H n s ω - M s ω))]
  have h1 := tendsto_integral_mul_of_sq hY2 hZ2 hZ
  have h2 : ∀ n, ∫ ω, Y ω * (M t ω - M s ω) ∂P = - ∫ ω, Y ω * Z n ω ∂P := by
    intro n
    have hm := sIntT_mart hB (hS n) hst hYm hY2
    have i1 : Integrable (fun ω => Y ω * (sIntT B (aN n) (bN n) (cN H n) t ω -
        sIntT B (aN n) (bN n) (cN H n) s ω)) P :=
      hY2.integrable_mul ((sIntT_memLp hB (hS n) t).sub (sIntT_memLp hB (hS n) s))
    have i2 : Integrable (fun ω => Y ω * Z n ω) P := hY2.integrable_mul (hZ2 n)
    have e : (fun ω => Y ω * (M t ω - M s ω)) = fun ω => Y ω * (sIntT B (aN n) (bN n) (cN H n) t ω -
        sIntT B (aN n) (bN n) (cN H n) s ω) - Y ω * Z n ω := by
      funext ω; simp only [Z, apx]; ring
    rw [e, integral_sub i1 i2, hm, zero_sub]
  have h3 : Tendsto (fun n => - ∫ ω, Y ω * Z n ω ∂P) atTop (𝓝 0) := by
    simpa using h1.neg
  exact tendsto_nhds_unique (tendsto_const_nhds.congr h2) h3

/-- set-integral form of the martingale property. -/
theorem IsIto.setIntegral (hM : IsIto P F B H M) (hB : IsFBM P F B) (hH : IsProg F H)
    (hC0 : 0 ≤ C) (hC : ∀ u ω, |H u ω| ≤ C) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[F s] A) : ∫ ω in A, M t ω ∂P = ∫ ω in A, M s ω ∂P :=
  setIntegral_eq_of_mart (hB.le s) ((hM.memLp t).integrable one_le_two)
    ((hM.memLp s).integrable one_le_two) (fun Y hYm hY2 => hM.mart hB hH hC0 hC hst hYm hY2) hA

theorem IsIto.isometry (hM : IsIto P F B H M) (hB : IsFBM P F B) (hH : IsProg F H)
    (hC0 : 0 ≤ C) (hC : ∀ u ω, |H u ω| ≤ C) (t : ℝ≥0) :
    ∫ ω, M t ω ^ 2 ∂P = ∫ ω, (∫ u in (0:ℝ)..t, H u.toNNReal ω ^ 2) ∂P := by
  have h := hM.cond_isometry hB hH hC0 hC (s := 0) (t := t) (by positivity) (A := Set.univ) MeasurableSet.univ
  have hHm := hH.measurable_uncurry hB.le
  have hg : Measurable (fun p : ℝ × Ω =>
      (ind Set.univ p.2 * (if ((0:ℝ≥0) : ℝ) < p.1 then H p.1.toNNReal p.2 else 0)) ^ 2) :=
    (((measurable_ind MeasurableSet.univ).comp measurable_snd).mul (Measurable.ite
      (measurableSet_lt measurable_const measurable_fst) hHm measurable_const)).pow_const 2
  rw [integral_μT (NNReal.coe_nonneg t) hg (C := C ^ 2) (fun p => by
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [ind_mem (Set.mem_univ _), one_mul]
    split_ifs
    · exact hC _ _
    · simpa using hC0)] at h
  have e1 : ∫ ω, (ind Set.univ ω * (M t ω - M 0 ω)) ^ 2 ∂P = ∫ ω, M t ω ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hM.zero_ae] with ω hω
    simp [ind_mem (Set.mem_univ ω), hω]
  rw [← e1, h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
  rw [Set.uIoc_of_le (NNReal.coe_nonneg t)] at hu
  simp [ind_mem (Set.mem_univ ω), hu.1]

/-- linearity. -/
theorem cN_lin (hFle : ∀ t, F t ≤ mΩ) {H₁ H₂ : ℝ≥0 → Ω → ℝ} (h₁ : IsProg F H₁)
    (h₂ : IsProg F H₂) {C₁ C₂ : ℝ} (hC₁ : ∀ u ω, |H₁ u ω| ≤ C₁) (hC₂ : ∀ u ω, |H₂ u ω| ≤ C₂)
    (a b : ℝ) (n : ℕ) (i : Fin (n * 2 ^ n)) (ω : Ω) :
    cN (fun u ω => a * H₁ u ω + b * H₂ u ω) n i ω = a * cN H₁ n i ω + b * cN H₂ n i ω := by
  unfold cN cavg
  split_ifs
  · ring
  · rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    · ring
    · exact (intervalIntegrable_of_bdd (h₁.measurable_path hFle ω) (fun u => hC₁ _ ω) _ _).const_mul _
    · exact (intervalIntegrable_of_bdd (h₂.measurable_path hFle ω) (fun u => hC₂ _ ω) _ _).const_mul _

theorem apx_lin (hFle : ∀ t, F t ≤ mΩ) {H₁ H₂ : ℝ≥0 → Ω → ℝ} (h₁ : IsProg F H₁)
    (h₂ : IsProg F H₂) {C₁ C₂ : ℝ} (hC₁ : ∀ u ω, |H₁ u ω| ≤ C₁) (hC₂ : ∀ u ω, |H₂ u ω| ≤ C₂)
    (a b : ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    apx B (fun u ω => a * H₁ u ω + b * H₂ u ω) n t ω = a * apx B H₁ n t ω + b * apx B H₂ n t ω := by
  unfold apx sIntT
  simp_rw [cN_lin hFle h₁ h₂ hC₁ hC₂ a b n, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem IsProg.lin {H₁ H₂ : ℝ≥0 → Ω → ℝ} (h₁ : IsProg F H₁) (h₂ : IsProg F H₂) (a b : ℝ) :
    IsProg F (fun u ω => a * H₁ u ω + b * H₂ u ω) := fun t =>
  ((h₁ t).const_mul a).add ((h₂ t).const_mul b)

theorem IsIto.lin (hB : IsFBM P F B) {H₁ H₂ M₁ M₂ : ℝ≥0 → Ω → ℝ} (hM₁ : IsIto P F B H₁ M₁)
    (hM₂ : IsIto P F B H₂ M₂) (h₁ : IsProg F H₁) (h₂ : IsProg F H₂) {C₁ C₂ : ℝ}
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hC₁ : ∀ u ω, |H₁ u ω| ≤ C₁) (hC₂ : ∀ u ω, |H₂ u ω| ≤ C₂) (a b : ℝ) :
    IsIto P F B (fun u ω => a * H₁ u ω + b * H₂ u ω) (fun t ω => a * M₁ t ω + b * M₂ t ω) := by
  refine ⟨fun ω => ((hM₁.cont ω).const_mul a).add ((hM₂.cont ω).const_mul b),
    fun t => ((hM₁.adapted t).const_mul a).add ((hM₂.adapted t).const_mul b),
    fun t => ((hM₁.memLp t).const_mul a).add ((hM₂.memLp t).const_mul b), fun t => ?_⟩
  simp_rw [apx_lin hB.le h₁ h₂ hC₁ hC₂ a b]
  have hb₁ := (hM₁.lim t).const_mul (2 * a ^ 2)
  have hb₂ := (hM₂.lim t).const_mul (2 * b ^ 2)
  rw [mul_zero] at hb₁ hb₂
  have hS₁ : ∀ n, MemLp (apx B H₁ n t) 2 P := fun n => sIntT_memLp hB (sAdm_apx h₁ hC₁0 hC₁ n) t
  have hS₂ : ∀ n, MemLp (apx B H₂ n t) 2 P := fun n => sIntT_memLp hB (sAdm_apx h₂ hC₂0 hC₂ n) t
  refine squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) (fun n => ?_)
    (by simpa using hb₁.add hb₂)
  have i1 : Integrable (fun ω => (apx B H₁ n t ω - M₁ t ω) ^ 2) P :=
    ((hS₁ n).sub (hM₁.memLp t)).integrable_sq
  have i2 : Integrable (fun ω => (apx B H₂ n t ω - M₂ t ω) ^ 2) P :=
    ((hS₂ n).sub (hM₂.memLp t)).integrable_sq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _)]
  refine integral_mono ?_ ((i1.const_mul _).add (i2.const_mul _)) fun ω => ?_
  · exact ((((hS₁ n).const_mul a).add ((hS₂ n).const_mul b)).sub
      (((hM₁.memLp t).const_mul a).add ((hM₂.memLp t).const_mul b))).integrable_sq
  · simp only
    nlinarith [sq_nonneg (a * (apx B H₁ n t ω - M₁ t ω) - b * (apx B H₂ n t ω - M₂ t ω))]


theorem apx_local {H₁ H₂ : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω} (h : ∀ u ≤ t, H₁ u ω = H₂ u ω)
    (n : ℕ) : apx B H₁ n t ω = apx B H₂ n t ω := by
  unfold apx sIntT
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hit : aN n i < t
  · congr 1
    unfold cN cavg
    split_ifs
    · rfl
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    have hh : (0:ℝ) ≤ 1 / 2 ^ n := by positivity
    have hle : ((i : ℕ) - 1 : ℝ) * (1 / 2 ^ n) ≤ ((i : ℕ) : ℝ) * (1 / 2 ^ n) := by nlinarith
    rw [Set.uIcc_of_le hle] at hv
    have e1 : ((aN n i : ℝ≥0) : ℝ) = ((i : ℕ) : ℝ) * (1 / 2 ^ n) := by
      simp only [aN]; push_cast; ring
    have hvt : v ≤ t := by
      have : ((aN n i : ℝ≥0) : ℝ) < t := by exact_mod_cast hit
      linarith [hv.2]
    exact h _ (Real.toNNReal_le_iff_le_coe.2 hvt)
  · have hta : t ≤ aN n i := not_lt.1 hit
    have hab : aN n i ≤ bN n i := by
      simp only [aN, bN]; gcongr; exact le_add_of_nonneg_right zero_le_one
    rw [min_eq_right hta, min_eq_right (hta.trans hab)]
    simp

theorem IsIto.local (hB : IsFBM P F B) {H₁ H₂ M₁ M₂ : ℝ≥0 → Ω → ℝ} (hM₁ : IsIto P F B H₁ M₁)
    (hM₂ : IsIto P F B H₂ M₂) (h₁ : IsProg F H₁) (h₂ : IsProg F H₂) {C₁ C₂ : ℝ}
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂)
    (hC₁ : ∀ u ω, |H₁ u ω| ≤ C₁) (hC₂ : ∀ u ω, |H₂ u ω| ≤ C₂) {t : ℝ≥0} {A : Set Ω}
    (hA : MeasurableSet A) (h : ∀ ω ∈ A, ∀ u ≤ t, H₁ u ω = H₂ u ω) :
    ∀ᵐ ω ∂P, ω ∈ A → M₁ t ω = M₂ t ω := by
  have hS₁ : ∀ n, MemLp (apx B H₁ n t) 2 P := fun n => sIntT_memLp hB (sAdm_apx h₁ hC₁0 hC₁ n) t
  have hS₂ : ∀ n, MemLp (apx B H₂ n t) 2 P := fun n => sIntT_memLp hB (sAdm_apx h₂ hC₂0 hC₂ n) t
  have hD2 : MemLp (fun ω => ind A ω * (M₁ t ω - M₂ t ω)) 2 P :=
    memLp_ind_mul hA ((hM₁.memLp t).sub (hM₂.memLp t))
  have hlim := (hM₁.lim t).const_mul 2 |>.add ((hM₂.lim t).const_mul 2)
  rw [mul_zero, add_zero] at hlim
  have hD : ∫ ω, (ind A ω * (M₁ t ω - M₂ t ω)) ^ 2 ∂P ≤ 0 := by
    refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
    have i1 : Integrable (fun ω => (apx B H₁ n t ω - M₁ t ω) ^ 2) P :=
      ((hS₁ n).sub (hM₁.memLp t)).integrable_sq
    have i2 : Integrable (fun ω => (apx B H₂ n t ω - M₂ t ω) ^ 2) P :=
      ((hS₂ n).sub (hM₂.memLp t)).integrable_sq
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _)]
    refine integral_mono hD2.integrable_sq ((i1.const_mul _).add (i2.const_mul _)) fun ω => ?_
    have e : ind A ω * (M₁ t ω - M₂ t ω) =
        ind A ω * ((apx B H₂ n t ω - M₂ t ω) - (apx B H₁ n t ω - M₁ t ω)) := by
      by_cases hω : ω ∈ A
      · rw [apx_local (h ω hω) n]; ring
      · simp [ind_not_mem hω]
    simp only
    rw [e]
    refine (sq_ind_mul_le A ω _).trans ?_
    nlinarith [sq_nonneg (apx B H₂ n t ω - M₂ t ω + (apx B H₁ n t ω - M₁ t ω))]
  have h0 : ∫ ω, (ind A ω * (M₁ t ω - M₂ t ω)) ^ 2 ∂P = 0 :=
    le_antisymm hD (integral_nonneg fun ω => sq_nonneg _)
  have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hD2.integrable_sq).1 h0
  filter_upwards [this] with ω hω hωA
  simp only [Pi.zero_apply, ind_mem hωA, one_mul, pow_eq_zero_iff two_ne_zero, sub_eq_zero] at hω
  exact hω

end ItoProps

theorem ae_forall_of_cont {β : Type*} [TopologicalSpace β] [T2Space β] {P : Measure Ω}
    {X Y : ℝ≥0 → Ω → β} (hX : ∀ ω, Continuous fun t => X t ω) (hY : ∀ ω, Continuous fun t => Y t ω)
    (h : ∀ t, ∀ᵐ ω ∂P, X t ω = Y t ω) : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : ∀ᵐ ω ∂P, ∀ t ∈ S, X t ω = Y t ω := (ae_ball_iff hSc).2 fun t _ => h t
  filter_upwards [this] with ω hω t
  exact congrFun (Continuous.ext_on hSd (hX ω) (hY ω) hω) t

end SXI
-- ===== G =====

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false

namespace SXI

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem tendstoInMeasure_of_sq {P : Measure Ω} [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Integrable (fun ω => (f n ω - g ω) ^ 2) P)
    (h : Tendsto (fun n => ∫ ω, (f n ω - g ω) ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop g := by
  refine tendstoInMeasure_of_ne_top fun ε hε hεt => ?_
  set e : ℝ := ε.toReal with he_def
  have he : 0 < e := ENNReal.toReal_pos hε.ne' hεt
  have hb : ∀ n, P {x | ε ≤ edist (f n x) (g x)} ≤
      ENNReal.ofReal ((∫ ω, (f n ω - g ω) ^ 2 ∂P) / e ^ 2) := by
    intro n
    have hsub : {x | ε ≤ edist (f n x) (g x)} ⊆ {x | e ^ 2 ≤ (f n x - g x) ^ 2} := by
      intro x hx
      simp only [Set.mem_setOf_eq, edist_dist, Real.dist_eq] at hx ⊢
      have h1 : e ≤ |f n x - g x| := ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) hx
      rw [← sq_abs (f n x - g x)]
      exact pow_le_pow_left₀ he.le h1 2
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _)
      (hf n) _
  have ht : Tendsto (fun n => ENNReal.ofReal ((∫ ω, (f n ω - g ω) ^ 2 ∂P) / e ^ 2)) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto _).comp (h.div_const (e ^ 2))
    rw [zero_div, ENNReal.ofReal_zero] at this
    exact this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun n => zero_le) hb

theorem stepH_congr {h : ℝ} {K : ℕ} {a a' : ℕ → ℝ} (haa : ∀ k < K, a k = a' k) (u : ℝ) :
    stepH h K a u = stepH h K a' u := by
  unfold stepH
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [haa k (Finset.mem_range.1 hk)]

/-- cell averages of `H` on the uniform grid of `[0,t]` with `2ⁿ` cells. -/
noncomputable def tc (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  cavg (fun u => H u.toNNReal ω) ((t : ℝ) / 2 ^ n) k

/-- `tc` only depends on `H` on `[0,t]` for the cells of the grid. -/
theorem tc_congr {H₁ H₂ : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω} (h : ∀ u ≤ t, H₁ u ω = H₂ u ω) (n : ℕ)
    {k : ℕ} (hk : k < 2 ^ n) : tc H₁ t n k ω = tc H₂ t n k ω := by
  unfold tc cavg
  split_ifs
  · rfl
  congr 1
  refine intervalIntegral.integral_congr fun v hv => ?_
  have hh : (0:ℝ) ≤ (t : ℝ) / 2 ^ n := by positivity
  have hle : ((k : ℝ) - 1) * ((t : ℝ) / 2 ^ n) ≤ (k : ℝ) * ((t : ℝ) / 2 ^ n) := by nlinarith
  rw [Set.uIcc_of_le hle] at hv
  have hk' : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hk.le
  have : (k : ℝ) * ((t : ℝ) / 2 ^ n) ≤ t := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [NNReal.coe_nonneg t]
  exact h _ (Real.toNNReal_le_iff_le_coe.2 (hv.2.trans this))

/-- grid endpoints. -/
noncomputable def tga (t : ℝ≥0) (n : ℕ) : Fin (2 ^ n) → ℝ≥0 := fun k => (k : ℝ≥0) * t / 2 ^ n
noncomputable def tgb (t : ℝ≥0) (n : ℕ) : Fin (2 ^ n) → ℝ≥0 := fun k => ((k : ℝ≥0) + 1) * t / 2 ^ n

theorem tgb_le (t : ℝ≥0) (n : ℕ) (k : Fin (2 ^ n)) : tgb t n k ≤ t := by
  unfold tgb
  have hk : ((k : ℕ) : ℝ≥0) + 1 ≤ 2 ^ n := by exact_mod_cast k.isLt
  rw [div_le_iff₀ (by positivity), mul_comm t]
  exact mul_le_mul_of_nonneg_right hk (zero_le)

theorem itoStepSum_eq (B : ℝ≥0 → Ω → ℝ) (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) :
    EthierKurtz.itoStepSum B t n (fun k => tc H t n k) ω =
      sIntT B (tga t n) (tgb t n) (fun k => tc H t n k) t ω := by
  unfold EthierKurtz.itoStepSum sIntT
  simp only [tga, tgb]
  rw [Fin.sum_univ_eq_sum_range (fun k => tc H t n k ω *
    (B (min (((k : ℝ≥0) + 1) * t / 2 ^ n) t) ω - B (min ((k : ℝ≥0) * t / 2 ^ n) t) ω))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    have h1 := tgb_le t n ⟨k, hk'⟩
    have h2 : (k : ℝ≥0) * t / 2 ^ n ≤ ((k : ℝ≥0) + 1) * t / 2 ^ n := by gcongr; exact le_add_of_nonneg_right zero_le_one
    simp only [tgb] at h1
    rw [min_eq_left h1, min_eq_left (h2.trans h1)]

theorem sVal_tg (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (u : ℝ) (ω : Ω) :
    sVal (tga t n) (tgb t n) (fun k => tc H t n k) u ω =
      stepH ((t : ℝ) / 2 ^ n) (2 ^ n) (cavg (fun u => H u.toNNReal ω) ((t : ℝ) / 2 ^ n)) u := by
  unfold sVal stepH
  simp only [tc, tga, tgb]
  rw [Fin.sum_univ_eq_sum_range (fun k => cavg (fun u => H u.toNNReal ω) ((t : ℝ) / 2 ^ n) k *
    indI ((k : ℝ≥0) * t / 2 ^ n : ℝ≥0) ((((k : ℝ≥0) + 1) * t / 2 ^ n : ℝ≥0)) u)]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold indI
  have e1 : (((k : ℝ≥0) * t / 2 ^ n : ℝ≥0) : ℝ) = (k : ℝ) * ((t : ℝ) / 2 ^ n) := by push_cast; ring
  have e2 : ((((k : ℝ≥0) + 1) * t / 2 ^ n : ℝ≥0) : ℝ) = ((k : ℝ) + 1) * ((t : ℝ) / 2 ^ n) := by
    push_cast; ring
  rw [e1, e2]
  split_ifs <;> simp

theorem itoStepValue_eq (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (u : ℝ) (ω : Ω) :
    EthierKurtz.itoStepValue t n (fun k => tc H t n k) u ω =
      stepH ((t : ℝ) / 2 ^ n) (2 ^ n) (cavg (fun u => H u.toNNReal ω) ((t : ℝ) / 2 ^ n)) u := by
  unfold EthierKurtz.itoStepValue stepH
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : (k : ℝ) * t.val / 2 ^ n = (k : ℝ) * ((t : ℝ) / 2 ^ n) := by
    rw [mul_div_assoc]; rfl
  have e2 : ((k : ℝ) + 1) * t.val / 2 ^ n = ((k : ℝ) + 1) * ((t : ℝ) / 2 ^ n) := by
    rw [mul_div_assoc]; rfl
  rw [e1, e2]
  rfl


section TG

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → MeasurableSpace Ω}
  {B H M : ℝ≥0 → Ω → ℝ} {C : ℝ}

theorem sAdm_tg (hH : IsProg F H) (hC0 : 0 ≤ C) (hC : ∀ u ω, |H u ω| ≤ C) {t : ℝ≥0}
    (ht : 0 < t) (n : ℕ) : SAdm F (tga t n) (tgb t n) (fun k => tc H t n k) C := by
  refine ⟨fun i => ?_, fun i => ?_, fun i ω => ?_⟩
  · simp only [tga, tgb]; gcongr; exact le_add_of_nonneg_right zero_le_one
  · refine cavg_meas hH (by positivity) (le_of_eq ?_)
    simp only [tga]; push_cast; ring
  · exact abs_cavg_le hC0 (fun u => hC _ ω) (by positivity) _

theorem sub_sq_le_mu (hB : IsFBM P F B) {ι κ : Type*} [Fintype ι] [Fintype κ] {a b : ι → ℝ≥0}
    {c : ι → Ω → ℝ} {C₁ : ℝ} (h₁ : SAdm F a b c C₁) {a' b' : κ → ℝ≥0} {c' : κ → Ω → ℝ} {C₂ : ℝ}
    (h₂ : SAdm F a' b' c' C₂) {D : ℝ} (hD1 : ∀ u ω, |sVal a b c u ω| ≤ D)
    (hD2 : ∀ u ω, |sVal a' b' c' u ω| ≤ D) {g : ℝ × Ω → ℝ} (hg : Measurable g)
    (hgD : ∀ p, |g p| ≤ D) (t : ℝ≥0) :
    ∫ ω, (sIntT B a b c t ω - sIntT B a' b' c' t ω) ^ 2 ∂P ≤
      2 * ∫ p, (sVal a b c p.1 p.2 - g p) ^ 2 ∂(μT P t) +
      2 * ∫ p, (sVal a' b' c' p.1 p.2 - g p) ^ 2 ∂(μT P t) := by
  have m1 := measurable_sVal_uncurry a b (h₁.measurable hB.le)
  have m2 := measurable_sVal_uncurry a' b' (h₂.measurable hB.le)
  have mm : Measurable (fun p : ℝ × Ω => (sVal a b c p.1 p.2 - sVal a' b' c' p.1 p.2) ^ 2) :=
    (m1.sub m2).pow_const 2
  rw [sIntT_sub_isometry hB h₁ h₂ t, ← integral_μT (NNReal.coe_nonneg t) mm
    (C := 4 * D ^ 2) (fun p => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact sq_sub_le_four (hD1 _ _) (hD2 _ _))]
  have i1 : Integrable (fun p : ℝ × Ω => (sVal a b c p.1 p.2 - g p) ^ 2) (μT P t) :=
    integrable_of_bdd ((m1.sub hg).pow_const 2) (C := 4 * D ^ 2) (fun p => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact sq_sub_le_four (hD1 _ _) (hgD _))
  have i2 : Integrable (fun p : ℝ × Ω => (sVal a' b' c' p.1 p.2 - g p) ^ 2) (μT P t) :=
    integrable_of_bdd ((m2.sub hg).pow_const 2) (C := 4 * D ^ 2) (fun p => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact sq_sub_le_four (hD2 _ _) (hgD _))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _)]
  refine integral_mono ?_ ((i1.const_mul _).add (i2.const_mul _)) fun p => ?_
  · exact integrable_of_bdd ((m1.sub m2).pow_const 2) (C := 4 * D ^ 2) (fun p => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact sq_sub_le_four (hD1 _ _) (hD2 _ _))
  · simp only
    nlinarith [sq_nonneg (sVal a b c p.1 p.2 + sVal a' b' c' p.1 p.2 - 2 * g p)]

theorem tendsto_mu_of_path {f : ℕ → ℝ × Ω → ℝ} (hf : ∀ n, Measurable (f n)) {D : ℝ}
    (hD : ∀ n p, |f n p| ≤ D) {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ ω, Tendsto (fun n => ∫ u in (0:ℝ)..T, f n (u, ω)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p, f n p ∂(μT P T)) atTop (𝓝 0) := by
  have e : ∀ n, ∫ p, f n p ∂(μT P T) = ∫ ω, (∫ u in (0:ℝ)..T, f n (u, ω)) ∂P := fun n =>
    integral_μT hT (hf n) (hD n)
  simp_rw [e]
  have := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n ω => ∫ u in (0:ℝ)..T, f n (u, ω)) (f := fun _ => (0:ℝ)) (fun _ => D * T)
    (fun n => (measurable_intervalIntegral (m := mΩ) (hf n) hT).aestronglyMeasurable)
    (integrable_const _)
    (fun n => Filter.Eventually.of_forall fun ω => by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := D)
        (f := fun u => f n (u, ω)) (fun u _ => by rw [Real.norm_eq_abs]; exact hD n _)
      rwa [sub_zero, abs_of_nonneg hT] at this)
    (Filter.Eventually.of_forall h)
  simpa using this

theorem IsIto.tg_L2 (hM : IsIto P F B H M) (hB : IsFBM P F B) (hH : IsProg F H)
    (hC0 : 0 ≤ C) (hC : ∀ u ω, |H u ω| ≤ C) {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun n => ∫ ω, (sIntT B (tga t n) (tgb t n) (fun k => tc H t n k) t ω - M t ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have hHm := hH.measurable_uncurry hB.le
  have hT := sAdm_tg hH hC0 hC ht
  have hS := sAdm_apx hH hC0 hC
  have hbT : ∀ n u ω, |sVal (tga t n) (tgb t n) (fun k => tc H t n k) u ω| ≤ C := by
    intro n u ω
    rw [sVal_tg]
    exact abs_stepH_le _ _ _ hC0 (fun k => abs_cavg_le hC0 (fun v => hC _ ω) (by positivity) k) u
      (by positivity)
  have mT : ∀ n, Measurable (fun p : ℝ × Ω => sVal (tga t n) (tgb t n) (fun k => tc H t n k) p.1 p.2) :=
    fun n => measurable_sVal_uncurry _ _ ((hT n).measurable hB.le)
  have mS : ∀ n, Measurable (fun p : ℝ × Ω => sVal (aN n) (bN n) (cN H n) p.1 p.2) :=
    fun n => measurable_sVal_uncurry _ _ ((hS n).measurable hB.le)
  -- errors
  set e' : ℕ → ℝ := fun n => ∫ p, (sVal (tga t n) (tgb t n) (fun k => tc H t n k) p.1 p.2 -
    H p.1.toNNReal p.2) ^ 2 ∂(μT P t) with he'
  set e : ℕ → ℝ := fun n => ∫ p, (sVal (aN n) (bN n) (cN H n) p.1 p.2 -
    H p.1.toNNReal p.2) ^ 2 ∂(μT P t) with he
  have he'0 : Tendsto e' atTop (𝓝 0) := by
    refine tendsto_mu_of_path (fun n => ((mT n).sub hHm).pow_const 2) (D := 4 * C ^ 2)
      (fun n p => by rw [abs_of_nonneg (sq_nonneg _)]; exact sq_sub_le_four (hbT _ _ _) (hC _ _))
      (NNReal.coe_nonneg t) fun ω => ?_
    simp_rw [sVal_tg]
    refine stepH_cavg_tendsto (hH.measurable_path hB.le ω) (fun u => hC _ ω) (NNReal.coe_nonneg t)
      (fun n => by positivity) ?_ (Filter.Eventually.of_forall fun n => ?_)
    · have : Tendsto (fun n : ℕ => (t : ℝ) * ((1:ℝ) / 2) ^ n) atTop (𝓝 ((t : ℝ) * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
      rw [mul_zero] at this
      refine this.congr fun n => ?_
      rw [div_pow, one_pow]; ring
    · push_cast; field_simp; exact le_rfl
  have he0 : Tendsto e atTop (𝓝 0) := by
    have := err_tendsto (P := P) hB.le hH hC0 hC (NNReal.coe_nonneg t)
    refine this.congr fun n => ?_
    have mm : Measurable (fun p : ℝ × Ω =>
        (sVal (aN n) (bN n) (cN H n) p.1 p.2 - H p.1.toNNReal p.2) ^ 2) :=
      ((mS n).sub hHm).pow_const 2
    have hb : ∀ p : ℝ × Ω, |(sVal (aN n) (bN n) (cN H n) p.1 p.2 - H p.1.toNNReal p.2) ^ 2| ≤
        4 * C ^ 2 := fun p => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_sub_le_four (abs_sVal_apx_le H hC0 hC _ _ _) (hC _ _)
    exact (integral_μT (P := P) (NNReal.coe_nonneg t) mm hb).symm
  -- the bound
  have hbd : ∀ n m, ∫ ω, (sIntT B (tga t n) (tgb t n) (fun k => tc H t n k) t ω - M t ω) ^ 2 ∂P ≤
      4 * e' n + 4 * e m + 2 * ∫ ω, (apx B H m t ω - M t ω) ^ 2 ∂P := by
    intro n m
    have h1 := sub_sq_le_mu (P := P) hB (hT n) (hS m) (hbT n) (abs_sVal_apx_le H hC0 hC m) hHm
      (fun p => hC _ _) t
    have hG2 := sIntT_memLp hB (hT n) t
    have hA2 := sIntT_memLp hB (hS m) t
    have i1 : Integrable (fun ω => (sIntT B (tga t n) (tgb t n) (fun k => tc H t n k) t ω -
        apx B H m t ω) ^ 2) P := (hG2.sub hA2).integrable_sq
    have i2 : Integrable (fun ω => (apx B H m t ω - M t ω) ^ 2) P :=
      (hA2.sub (hM.memLp t)).integrable_sq
    have h2 : ∫ ω, (sIntT B (tga t n) (tgb t n) (fun k => tc H t n k) t ω - M t ω) ^ 2 ∂P ≤
        2 * ∫ ω, (sIntT B (tga t n) (tgb t n) (fun k => tc H t n k) t ω - apx B H m t ω) ^ 2 ∂P +
        2 * ∫ ω, (apx B H m t ω - M t ω) ^ 2 ∂P := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _)]
      refine integral_mono (hG2.sub (hM.memLp t)).integrable_sq ((i1.const_mul _).add (i2.const_mul _))
        fun ω => ?_
      simp only
      nlinarith [sq_nonneg (sIntT B (tga t n) (tgb t n) (fun k => tc H t n k) t ω -
        apx B H m t ω - (apx B H m t ω - M t ω))]
    unfold apx at h1 h2 ⊢
    linarith
  have hlim : ∀ n, ∫ ω, (sIntT B (tga t n) (tgb t n) (fun k => tc H t n k) t ω - M t ω) ^ 2 ∂P ≤
      4 * e' n := by
    intro n
    have : Tendsto (fun m => 4 * e' n + 4 * e m + 2 * ∫ ω, (apx B H m t ω - M t ω) ^ 2 ∂P) atTop
        (𝓝 (4 * e' n + 4 * 0 + 2 * 0)) :=
      (tendsto_const_nhds.add (he0.const_mul 4)).add ((hM.lim t).const_mul 2)
    rw [mul_zero, mul_zero, add_zero, add_zero] at this
    exact ge_of_tendsto' this (hbd n)
  have := he'0.const_mul 4
  rw [mul_zero] at this
  exact squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) hlim this

end TG


section Local

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → MeasurableSpace Ω}
  {B : ℝ≥0 → Ω → ℝ}

theorem measurable_itoStepValue (t : ℝ≥0) (n : ℕ) {a : ℕ → Ω → ℝ} (ha : ∀ k, Measurable (a k)) :
    Measurable (fun p : ℝ × Ω => EthierKurtz.itoStepValue t n a p.1 p.2) := by
  unfold EthierKurtz.itoStepValue
  refine Finset.measurable_sum _ fun k _ => ?_
  refine Measurable.ite ?_ ((ha k).comp measurable_snd) measurable_const
  exact (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const)

/-- **The localized bridge to `HasBrownianItoIntegral`** at a fixed time `t`. -/
theorem hasBrownianIto_local {ℱ : ℝ≥0 → MeasurableSpace Ω} (hFℱ : ∀ t, F t ≤ ℱ t)
    (hB : IsFBM P F B) {H J : ℝ≥0 → Ω → ℝ} (hHm : Measurable (fun p : ℝ × Ω => H p.1.toNNReal p.2))
    {Hn Mn : ℕ → ℝ≥0 → Ω → ℝ} (hprog : ∀ n, IsProg F (Hn n)) {Cn : ℕ → ℝ}
    (hC0 : ∀ n, 0 ≤ Cn n) (hCn : ∀ n u ω, |Hn n u ω| ≤ Cn n)
    (hM : ∀ n, IsIto P F B (Hn n) (Mn n)) (t : ℝ≥0) {E : ℕ → Set Ω}
    (hE : Tendsto (fun N => P (E N)ᶜ) atTop (𝓝 0))
    (hEH : ∀ N, ∀ n ≥ N, ∀ ω ∈ E N, ∀ u ≤ t, Hn n u ω = H u ω)
    (hEJ : ∀ N, ∀ᵐ ω ∂P, ω ∈ E N → J t ω = Mn N t ω) :
    ∃ a : ℕ → ℕ → Ω → ℝ,
      (∀ (n k : ℕ), k < 2 ^ n → Measurable[ℱ ((k : ℝ≥0) * t / (2 : ℝ≥0) ^ n)] (a n k)) ∧
      (∀ n, ∃ C : ℝ, ∀ k, k < 2 ^ n → ∀ ω, |a n k ω| ≤ C) ∧
      TendstoInMeasure P
        (fun n ω => ∫ u in (0 : ℝ)..t.val,
          (EthierKurtz.itoStepValue t n (a n) u ω - H u.toNNReal ω) ^ 2)
        atTop (fun _ => (0 : ℝ)) ∧
      TendstoInMeasure P (fun n => EthierKurtz.itoStepSum B t n (a n)) atTop (J t) := by
  -- almost every `ω` lies in some `E N`
  have hall : ∀ᵐ ω ∂P, ∃ N, ω ∈ E N := by
    rw [ae_iff]
    have h0 : ∀ N, P {ω | ¬ ∃ N, ω ∈ E N} ≤ P (E N)ᶜ := fun N =>
      measure_mono fun ω hω h => hω ⟨N, h⟩
    exact le_antisymm (ge_of_tendsto' hE h0) zero_le
  rcases eq_zero_or_pos t with ht0 | ht
  · -- `t = 0`
    subst ht0
    have hJ0 : J 0 =ᵐ[P] 0 := by
      have h1 : ∀ N, ∀ᵐ ω ∂P, ω ∈ E N → J 0 ω = 0 := fun N => by
        filter_upwards [hEJ N, (hM N).zero_ae] with ω h1 h2 hω
        rw [h1 hω, h2]; rfl
      rw [← ae_all_iff] at h1
      filter_upwards [h1, hall] with ω h1 ⟨N, hN⟩
      exact h1 N hN
    refine ⟨fun _ _ _ => 0, fun n k _ => measurable_const, fun n => ⟨0, fun k _ ω => by simp⟩, ?_, ?_⟩
    · refine tendstoInMeasure_of_sq (fun n => by simp) ?_
      simp
    · refine TendstoInMeasure.congr_right hJ0.symm ?_
      refine tendstoInMeasure_of_sq (fun n => by simp [EthierKurtz.itoStepSum]) ?_
      simp [EthierKurtz.itoStepSum]
  -- `t > 0`
  refine ⟨fun n k ω => tc (Hn n) t n k ω, fun n k hk => ?_, fun n => ⟨Cn n, fun k hk ω => ?_⟩, ?_, ?_⟩
  · exact ((sAdm_tg (hprog n) (hC0 n) (hCn n) ht n).meas ⟨k, hk⟩).mono (hFℱ _) le_rfl
  · exact abs_cavg_le (hC0 n) (fun u => hCn n _ ω) (by positivity) k
  · refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
    · refine (measurable_intervalIntegral (m := mΩ) (g := fun p : ℝ × Ω =>
        (EthierKurtz.itoStepValue t n (fun k ω => tc (Hn n) t n k ω) p.1 p.2 - H p.1.toNNReal p.2) ^ 2)
        ?_ (NNReal.coe_nonneg t)).aestronglyMeasurable
      refine ((measurable_itoStepValue t n fun k => ?_).sub hHm).pow_const 2
      exact (cavg_meas (hprog n) (h := (t : ℝ) / 2 ^ n) (by positivity) (t := (k : ℝ≥0) * t / 2 ^ n)
        (le_of_eq (by push_cast; ring))).mono (hB.le _) le_rfl
    filter_upwards [hall] with ω ⟨N, hN⟩
    have hlim := stepH_cavg_tendsto (hprog N |>.measurable_path hB.le ω) (fun u => hCn N _ ω)
      (NNReal.coe_nonneg t) (h := fun n => (t : ℝ) / 2 ^ n) (K := fun n => 2 ^ n)
      (fun n => by positivity) ?_ (Filter.Eventually.of_forall fun n => ?_)
    rotate_left
    · have : Tendsto (fun n : ℕ => (t : ℝ) * ((1:ℝ) / 2) ^ n) atTop (𝓝 ((t : ℝ) * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
      rw [mul_zero] at this
      refine this.congr fun n => ?_
      rw [div_pow, one_pow]; ring
    · push_cast; field_simp; exact le_rfl
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hu
    have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
    rw [itoStepValue_eq, ← hEH N N le_rfl ω hN _ hut]
    congr 2
    refine stepH_congr (fun k hk => ?_) u
    exact (tc_congr (fun v hv => by rw [hEH N n hn ω hN v hv, hEH N N le_rfl ω hN v hv]) n hk).symm
  · intro ε hε
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 hE (δ / 2) (ENNReal.half_pos hδ.ne')
    have hG : TendstoInMeasure P (fun n => EthierKurtz.itoStepSum B t n (fun k => tc (Hn N) t n k))
        atTop (Mn N t) := by
      refine tendstoInMeasure_of_sq (fun n => ?_) ?_
      · simp_rw [itoStepSum_eq]
        exact ((sIntT_memLp hB (sAdm_tg (hprog N) (hC0 N) (hCn N) ht n) t).sub
          ((hM N).memLp t)).integrable_sq
      · simp_rw [itoStepSum_eq]
        exact (hM N).tg_L2 hB (hprog N) (hC0 N) (hCn N) ht
    obtain ⟨N', hN'⟩ := ENNReal.tendsto_atTop_zero.1 (hG ε hε) (δ / 2) (ENNReal.half_pos hδ.ne')
    refine ⟨max N N', fun n hn => ?_⟩
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hnull : P {ω | ¬ (ω ∈ E N → J t ω = Mn N t ω)} = 0 := ae_iff.1 (hEJ N)
    have heq : ∀ ω ∈ E N, EthierKurtz.itoStepSum B t n (fun k ω => tc (Hn n) t n k ω) ω =
        EthierKurtz.itoStepSum B t n (fun k => tc (Hn N) t n k) ω := by
      intro ω hω
      unfold EthierKurtz.itoStepSum
      refine Finset.sum_congr rfl fun k hk => ?_
      have := tc_congr (H₁ := Hn n) (H₂ := Hn N) (t := t) (ω := ω)
        (fun v hv => by rw [hEH N n hnN ω hω v hv, hEH N N le_rfl ω hω v hv]) n
        (Finset.mem_range.1 hk)
      simp only [this]
    have hsub : {ω | ε ≤ edist (EthierKurtz.itoStepSum B t n (fun k ω => tc (Hn n) t n k ω) ω)
        (J t ω)} ⊆ (E N)ᶜ ∪ {ω | ¬ (ω ∈ E N → J t ω = Mn N t ω)} ∪
        {ω | ε ≤ edist (EthierKurtz.itoStepSum B t n (fun k => tc (Hn N) t n k) ω) (Mn N t ω)} := by
      intro ω hω
      by_cases h1 : ω ∈ E N
      · by_cases h2 : J t ω = Mn N t ω
        · right
          simp only [Set.mem_setOf_eq] at hω ⊢
          rwa [← h2, ← heq ω h1]
        · left; right; exact fun h => h2 (h h1)
      · left; left; exact h1
    calc _ ≤ P ((E N)ᶜ ∪ {ω | ¬ (ω ∈ E N → J t ω = Mn N t ω)} ∪
        {ω | ε ≤ edist (EthierKurtz.itoStepSum B t n (fun k => tc (Hn N) t n k) ω) (Mn N t ω)}) :=
          measure_mono hsub
      _ ≤ P (E N)ᶜ + P {ω | ¬ (ω ∈ E N → J t ω = Mn N t ω)} +
          P {ω | ε ≤ edist (EthierKurtz.itoStepSum B t n (fun k => tc (Hn N) t n k) ω) (Mn N t ω)} :=
          (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
      _ ≤ δ / 2 + 0 + δ / 2 := by
          gcongr
          · exact hN N le_rfl
          · exact hnull.le
          · exact hN' n ((le_max_right _ _).trans hn)
      _ = δ := by rw [add_zero, ENNReal.add_halves]

end Local

end SXI
-- ===== H =====

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false

namespace SXI

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem isProg_comp {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E]
    [BorelSpace E] {F : ℝ≥0 → MeasurableSpace Ω} (hFm : Monotone F) {X : ℝ≥0 → Ω → E}
    (hXc : ∀ ω, Continuous fun t => X t ω) (hXa : ∀ t, Measurable[F t] (X t))
    {g : ℝ≥0 × E → ℝ} (hg : Measurable g) : IsProg F (fun u ω => g (u, X u ω)) := by
  intro t
  letI : MeasurableSpace Ω := F t
  have hYc : ∀ ω, Continuous fun u : ℝ => X (min u.toNNReal t) ω := fun ω =>
    (hXc ω).comp (continuous_real_toNNReal.min continuous_const)
  have hYm : ∀ u : ℝ, Measurable (X (min u.toNNReal t)) := fun u =>
    (hXa _).mono (hFm (min_le_right _ _)) le_rfl
  have h1 := measurable_uncurry_of_continuous_of_measurable hYc hYm
  have h2 : Measurable (fun p : ℝ × Ω => min p.1.toNNReal t) :=
    (measurable_real_toNNReal.comp measurable_fst).min measurable_const
  exact hg.comp (h2.prodMk h1)

theorem IsProg.adapted_integral {F : ℝ≥0 → MeasurableSpace Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : IsProg F H) (t : ℝ≥0) :
    Measurable[F t] (fun ω => ∫ u in (0:ℝ)..t, H u.toNNReal ω) := by
  have e : ∀ ω, ∫ u in (0:ℝ)..t, H u.toNNReal ω =
      ∫ u in (0:ℝ)..t, (fun p : ℝ × Ω => H (min p.1.toNNReal t) p.2) (u, ω) := by
    intro ω
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hu
    simp only
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hu.2)]
  simp_rw [e]
  exact measurable_intervalIntegral (hH t) (NNReal.coe_nonneg t)

theorem continuous_primitive_nnreal {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ u, |f u| ≤ C) : Continuous fun t : ℝ≥0 => ∫ u in (0:ℝ)..t, f u :=
  (intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_of_bdd hf hC a b) 0).comp
    NNReal.continuous_coe

theorem sq_intervalIntegral_le {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (hf2 : IntervalIntegrable (fun u => f u ^ 2) volume 0 t) :
    (∫ u in (0:ℝ)..t, f u) ^ 2 ≤ t * ∫ u in (0:ℝ)..t, f u ^ 2 := by
  rcases eq_or_lt_of_le ht with h0 | hpos
  · subst h0; simp
  set I := ∫ u in (0:ℝ)..t, f u
  set m := I / t
  have h := intervalIntegral.integral_nonneg (μ := volume) ht (f := fun u => (f u - m) ^ 2) (fun u _ => sq_nonneg _)
  have e : ∫ u in (0:ℝ)..t, (f u - m) ^ 2 = (∫ u in (0:ℝ)..t, f u ^ 2) - 2 * m * I + m ^ 2 * t := by
    have e1 : (fun u => (f u - m) ^ 2) = fun u => (f u ^ 2 - 2 * m * f u) + m ^ 2 := by
      funext u; ring
    rw [e1, intervalIntegral.integral_add (hf2.sub (hf.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hf2 (hf.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero]
    ring
  rw [e] at h
  have : m * I = I ^ 2 / t := by simp only [m]; ring
  have h3 : m ^ 2 * t = I ^ 2 / t := by simp only [m]; field_simp
  have h2 : 0 ≤ (∫ u in (0:ℝ)..t, f u ^ 2) - I ^ 2 / t := by nlinarith
  rw [sub_nonneg, div_le_iff₀ hpos] at h2
  linarith

/-! ### Iterated integral inequalities (Picard / Gronwall) -/

theorem integral_poly {a C B : ℝ} (n : ℕ) {t : ℝ} :
    ∫ u in (0:ℝ)..t, (a * ∑ k ∈ range n, (C * u) ^ k / (k.factorial : ℝ) +
        B * (C * u) ^ n / (n.factorial : ℝ)) =
      a * ∑ k ∈ range n, C ^ k * t ^ (k + 1) / ((k + 1).factorial : ℝ) +
        B * C ^ n * t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hint : ∀ k : ℕ, IntervalIntegrable (fun u : ℝ => (C * u) ^ k / (k.factorial : ℝ)) volume 0 t :=
    fun k => (by fun_prop : Continuous fun u : ℝ => (C * u) ^ k / (k.factorial : ℝ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun k _ => hint k)]
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [mul_pow, mul_div_assoc]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_pow]
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    · simp_rw [mul_pow, mul_div_assoc]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_div, integral_pow]
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
  · exact (by fun_prop : Continuous fun u : ℝ => a * ∑ k ∈ range n,
      (C * u) ^ k / (k.factorial : ℝ)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun u : ℝ => B * (C * u) ^ n / (n.factorial : ℝ)).intervalIntegrable _ _

theorem iter_bound {f : ℕ → ℝ → ℝ} {T a C B : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hm : ∀ n, Measurable (f n)) (hD : ∀ n, ∃ D, ∀ t, 0 ≤ t → t ≤ T → |f n t| ≤ D)
    (h0 : ∀ t, 0 ≤ t → t ≤ T → f 0 t ≤ B)
    (hstep : ∀ n t, 0 ≤ t → t ≤ T → f (n + 1) t ≤ a + C * ∫ u in (0:ℝ)..t, f n u) :
    ∀ n t, 0 ≤ t → t ≤ T →
      f n t ≤ a * ∑ k ∈ range n, (C * t) ^ k / (k.factorial : ℝ) + B * (C * t) ^ n / (n.factorial : ℝ) := by
  intro n
  induction n with
  | zero => intro t ht0 htT; simpa using h0 t ht0 htT
  | succ n ih =>
    intro t ht0 htT
    refine (hstep n t ht0 htT).trans ?_
    have hmono : ∫ u in (0:ℝ)..t, f n u ≤ ∫ u in (0:ℝ)..t, (a * ∑ k ∈ range n,
        (C * u) ^ k / (k.factorial : ℝ) + B * (C * u) ^ n / (n.factorial : ℝ)) := by
      refine intervalIntegral.integral_mono_on ht0 ?_ ?_ fun u hu => ih u hu.1 (hu.2.trans htT)
      · obtain ⟨D, hD⟩ := hD n
        refine (intervalIntegrable_const (c := D)).mono_fun' (hm n).aestronglyMeasurable ?_
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
        refine Filter.Eventually.of_forall fun u hu => ?_
        rw [Set.uIoc_of_le ht0] at hu
        rw [Real.norm_eq_abs]; exact hD u hu.1.le (hu.2.trans htT)
      · exact (by fun_prop : Continuous fun u : ℝ => a * ∑ k ∈ range n,
          (C * u) ^ k / (k.factorial : ℝ) + B * (C * u) ^ n / (n.factorial : ℝ)).intervalIntegrable _ _
    rw [integral_poly] at hmono
    calc a + C * ∫ u in (0:ℝ)..t, f n u
        ≤ a + C * (a * ∑ k ∈ range n, C ^ k * t ^ (k + 1) / ((k + 1).factorial : ℝ) +
          B * C ^ n * t ^ (n + 1) / ((n + 1).factorial : ℝ)) := by gcongr
      _ = a * ∑ k ∈ range (n + 1), (C * t) ^ k / (k.factorial : ℝ) +
          B * (C * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [Finset.sum_range_succ', mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
        have : ∀ k ∈ range n, C * (a * (C ^ k * t ^ (k + 1) / ((k + 1).factorial : ℝ))) =
            a * ((C * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
          intro k _; rw [mul_pow, pow_succ]; ring
        rw [Finset.sum_congr rfl this, mul_pow, pow_succ]
        ring

/-- **Gronwall's inequality** (integral form, bounded measurable functions). -/
theorem gronwall {f : ℝ → ℝ} {T a C D : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hm : Measurable f)
    (hD : ∀ t, 0 ≤ t → t ≤ T → |f t| ≤ D)
    (h : ∀ t, 0 ≤ t → t ≤ T → f t ≤ a + C * ∫ u in (0:ℝ)..t, f u) :
    ∀ t, 0 ≤ t → t ≤ T → f t ≤ a * Real.exp (C * t) := by
  intro t ht0 htT
  have hb := iter_bound (f := fun _ => f) (B := D) ha hC (fun _ => hm) (fun _ => ⟨D, hD⟩)
    (fun t h1 h2 => (le_abs_self _).trans (hD t h1 h2)) (fun _ => h) 
  have hlim : Tendsto (fun n => a * ∑ k ∈ range n, (C * t) ^ k / (k.factorial : ℝ) +
      D * (C * t) ^ n / (n.factorial : ℝ)) atTop (𝓝 (a * Real.exp (C * t) + D * 0)) := by
    have he := (NormedSpace.expSeries_div_hasSum_exp (C * t)).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ] at he
    refine (he.const_mul a).add ?_
    simp_rw [mul_div_assoc]
    exact (FloorSemiring.tendsto_pow_div_factorial_atTop (C * t)).const_mul D
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim fun n => hb n t ht0 htT

end SXI
-- ===== I =====

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false

namespace SXI
open EthierKurtz

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

/-- continuous adapted processes. -/
structure CA (F : ℝ≥0 → MeasurableSpace Ω) (X : ℝ≥0 → Ω → SDEState d) : Prop where
  cont : ∀ ω, Continuous fun t => X t ω
  adapted : ∀ t, Measurable[F t] (X t)

/-- the `j`-th Brownian coordinate. -/
def Wc (W : ℝ≥0 → Ω → SDEState d) (j : Fin d) : ℝ≥0 → Ω → ℝ := fun t ω => W t ω j

/-- a chosen Itô integral (junk if none exists). -/
noncomputable def ito (P : Measure Ω) (F : ℝ≥0 → MeasurableSpace Ω) (W : ℝ≥0 → Ω → SDEState d)
    (j : Fin d) (H : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := by
  classical
  exact if h : ∃ M, IsIto P F (Wc W j) H M then h.choose else 0

/-- diffusion integrand. -/
def Hs (s : ℝ≥0 × SDEState d → SDEDiffusion d) (X : ℝ≥0 → Ω → SDEState d) (i j : Fin d) :
    ℝ≥0 → Ω → ℝ := fun u ω => s (u, X u ω) (i, j)

/-- drift integrand. -/
def Hb (b : ℝ≥0 × SDEState d → SDEState d) (X : ℝ≥0 → Ω → SDEState d) (i : Fin d) :
    ℝ≥0 → Ω → ℝ := fun u ω => b (u, X u ω) i

/-- the Picard map. -/
noncomputable def step (P : Measure Ω) (F : ℝ≥0 → MeasurableSpace Ω) (W : ℝ≥0 → Ω → SDEState d)
    (ξ : Ω → SDEState d) (s : ℝ≥0 × SDEState d → SDEDiffusion d) (b : ℝ≥0 × SDEState d → SDEState d)
    (X : ℝ≥0 → Ω → SDEState d) : ℝ≥0 → Ω → SDEState d := fun t ω =>
  WithLp.toLp 2 (fun i => ξ ω i + ∑ j, ito P F W j (Hs s X i j) t ω +
    ∫ u in (0:ℝ)..t, Hb b X i u.toNNReal ω)

/-- Picard iterates. -/
noncomputable def pic (P : Measure Ω) (F : ℝ≥0 → MeasurableSpace Ω) (W : ℝ≥0 → Ω → SDEState d)
    (ξ : Ω → SDEState d) (s : ℝ≥0 × SDEState d → SDEDiffusion d)
    (b : ℝ≥0 × SDEState d → SDEState d) : ℕ → ℝ≥0 → Ω → SDEState d
  | 0 => fun _ ω => ξ ω
  | n + 1 => step P F W ξ s b (pic P F W ξ s b n)

theorem abs_coord_le (x : SDEState d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  rwa [Real.norm_eq_abs] at this

theorem abs_coord_le' (x : SDEDiffusion d) (i j : Fin d) : |x (i, j)| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x (i, j)
  rwa [Real.norm_eq_abs] at this

theorem norm_sq_state (x : SDEState d) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := EuclideanSpace.real_norm_sq_eq x

theorem norm_sq_diff (x : SDEDiffusion d) : ‖x‖ ^ 2 = ∑ i, ∑ j, x (i, j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]

theorem sq_sum_add_le (a : Fin d → ℝ) (c : ℝ) :
    (∑ j, a j + c) ^ 2 ≤ (d + 1) * (∑ j, a j ^ 2 + c ^ 2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Option (Fin d))))
    (f := fun k => Option.elim k c a)
  simp only [Fintype.sum_option, Option.elim, Finset.card_univ, Fintype.card_option,
    Fintype.card_fin] at h
  push_cast at h
  linarith

theorem norm_sq_vec_le (v : SDEState d) (a : Fin d → Fin d → ℝ) (c : Fin d → ℝ)
    (hv : ∀ i, v i = ∑ j, a i j + c i) :
    ‖v‖ ^ 2 ≤ (d + 1) * (∑ i, ∑ j, a i j ^ 2 + ∑ i, c i ^ 2) := by
  rw [norm_sq_state, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hv i, ← mul_add]
  exact sq_sum_add_le (a i) (c i)

section Pic

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → MeasurableSpace Ω}
  {W : ℝ≥0 → Ω → SDEState d} {ξ : Ω → SDEState d}
  {s : ℝ≥0 × SDEState d → SDEDiffusion d} {b : ℝ≥0 × SDEState d → SDEState d} {K0 : ℝ}

theorem Hs_prog (hFm : Monotone F) {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (hs : Measurable s)
    (i j : Fin d) : IsProg F (Hs s X i j) := by
  have : Measurable fun z : ℝ≥0 × SDEState d => s z (i, j) := by fun_prop
  exact isProg_comp hFm hX.cont hX.adapted this

theorem Hb_prog (hFm : Monotone F) {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (hb : Measurable b)
    (i : Fin d) : IsProg F (Hb b X i) := by
  have : Measurable fun z : ℝ≥0 × SDEState d => b z i := by fun_prop
  exact isProg_comp hFm hX.cont hX.adapted this

theorem Hs_bdd {X : ℝ≥0 → Ω → SDEState d} (hsC : ∀ z, ‖s z‖ ≤ K0) (i j : Fin d) (u : ℝ≥0)
    (ω : Ω) : |Hs s X i j u ω| ≤ K0 := (abs_coord_le' _ i j).trans (hsC _)

theorem Hb_bdd {X : ℝ≥0 → Ω → SDEState d} (hbC : ∀ z, ‖b z‖ ≤ K0) (i : Fin d) (u : ℝ≥0)
    (ω : Ω) : |Hb b X i u ω| ≤ K0 := (abs_coord_le _ i).trans (hbC _)

theorem ito_spec (hW : ∀ j, IsFBM P F (Wc W j))
    (hnull : ∀ N, MeasurableSet N → P N = 0 → MeasurableSet[F 0] N) {j : Fin d}
    {H : ℝ≥0 → Ω → ℝ} (hH : IsProg F H) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ u ω, |H u ω| ≤ C) :
    IsIto P F (Wc W j) H (ito P F W j H) := by
  have h := exists_ito (hW j) hnull hH hC0 hC
  unfold ito
  rw [dif_pos h]
  exact h.choose_spec


theorem measurable_coord {m : MeasurableSpace Ω} {X : Ω → SDEState d} (hX : Measurable[m] X)
    (i : Fin d) : Measurable[m] (fun ω => X ω i) := by
  letI := m
  fun_prop

theorem measurable_vec {m : MeasurableSpace Ω} {f : Fin d → Ω → ℝ} (hf : ∀ i, Measurable[m] (f i)) :
    Measurable[m] (fun ω => (WithLp.toLp 2 (fun i => f i ω) : SDEState d)) := by
  letI := m
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp (measurable_pi_lambda _ hf)

theorem continuous_vec {f : Fin d → ℝ≥0 → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun t => (WithLp.toLp 2 (fun i => f i t) : SDEState d)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi hf)

theorem IsProg.integral_measurable {F : ℝ≥0 → MeasurableSpace Ω} (hFle : ∀ t, F t ≤ mΩ)
    {H : ℝ≥0 → Ω → ℝ} (hH : IsProg F H) (t : ℝ≥0) :
    Measurable (fun ω => ∫ u in (0:ℝ)..t, H u.toNNReal ω) :=
  (hH.adapted_integral t).mono (hFle t) le_rfl

theorem IsProg.integral_sq_measurable {F : ℝ≥0 → MeasurableSpace Ω} (hFle : ∀ t, F t ≤ mΩ)
    {H : ℝ≥0 → Ω → ℝ} (hH : IsProg F H) (t : ℝ≥0) :
    Measurable (fun ω => ∫ u in (0:ℝ)..t, H u.toNNReal ω ^ 2) :=
  measurable_intervalIntegral (m := mΩ) (g := fun p : ℝ × Ω => H p.1.toNNReal p.2 ^ 2)
    ((hH.measurable_uncurry hFle).pow_const 2) (NNReal.coe_nonneg t)

theorem abs_integral_le_mul {f : ℝ → ℝ} {c : ℝ} (hc : ∀ u, |f u| ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    |∫ u in (0:ℝ)..t, f u| ≤ c * t := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := c) (f := f)
    (fun u _ => by rw [Real.norm_eq_abs]; exact hc u)
  rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at this

end Pic

theorem norm_le_sum_abs (x : SDEState d) : ‖x‖ ≤ ∑ i, |x i| := by
  have h : ‖x‖ ^ 2 ≤ (∑ i, |x i|) ^ 2 := by
    rw [norm_sq_state, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => |x j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg _)
  exact le_of_sq_le_sq h (Finset.sum_nonneg fun i _ => abs_nonneg _) |>.trans (le_abs_self _)
    |>.trans (by rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)])

section Rep

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → MeasurableSpace Ω}
  {W : ℝ≥0 → Ω → SDEState d}

/-- **the basic `L²` estimate** for `v = ∑ⱼ ∫ Q dWʲ + ∫ G du`. -/
theorem rep_L2 (hFle : ∀ t, F t ≤ mΩ) (hW : ∀ j, IsFBM P F (Wc W j)) {c : ℝ} (hc : 0 ≤ c)
    {Q : Fin d → Fin d → ℝ≥0 → Ω → ℝ} {N : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    {G : Fin d → ℝ≥0 → Ω → ℝ} {v : ℝ≥0 → Ω → SDEState d}
    (hQ : ∀ i j, IsProg F (Q i j)) (hQc : ∀ i j u ω, |Q i j u ω| ≤ c)
    (hN : ∀ i j, IsIto P F (Wc W j) (Q i j) (N i j)) (hG : ∀ i, IsProg F (G i))
    (hGc : ∀ i u ω, |G i u ω| ≤ c)
    (hv : ∀ t ω i, v t ω i = ∑ j, N i j t ω + ∫ u in (0:ℝ)..t, G i u.toNNReal ω) (t : ℝ≥0) :
    (∀ i, MemLp (fun ω => v t ω i) 2 P) ∧ Integrable (fun ω => ‖v t ω‖ ^ 2) P ∧
    ∫ ω, ‖v t ω‖ ^ 2 ∂P ≤ (d + 1) * (∫ ω, (∫ u in (0:ℝ)..t, ∑ i, ∑ j, Q i j u.toNNReal ω ^ 2) ∂P +
      t * ∫ ω, (∫ u in (0:ℝ)..t, ∑ i, G i u.toNNReal ω ^ 2) ∂P) := by
  set A : Fin d → Ω → ℝ := fun i ω => ∫ u in (0:ℝ)..t, G i u.toNNReal ω with hAdef
  have hAm : ∀ i, Measurable (A i) := fun i => (hG i).integral_measurable hFle t
  have hAb : ∀ i ω, |A i ω| ≤ c * t := fun i ω =>
    abs_integral_le_mul (fun u => hGc i _ ω) (NNReal.coe_nonneg t)
  have hA2 : ∀ i, MemLp (A i) 2 P := fun i => memLp_of_bdd (hAm i) (hAb i)
  have hN2 : ∀ i j, MemLp (N i j t) 2 P := fun i j => (hN i j).memLp t
  have hvi : ∀ i, MemLp (fun ω => v t ω i) 2 P := by
    intro i
    have e : (fun ω => v t ω i) = fun ω => ∑ j, N i j t ω + A i ω := funext fun ω => hv t ω i
    rw [e]
    exact (memLp_finsetSum _ fun j _ => hN2 i j).add (hA2 i)
  have hnorm : ∀ ω, ‖v t ω‖ ^ 2 = ∑ i, (v t ω i) ^ 2 := fun ω => norm_sq_state _
  have hint : Integrable (fun ω => ‖v t ω‖ ^ 2) P := by
    simp_rw [hnorm]; exact integrable_finsetSum _ fun i _ => (hvi i).integrable_sq
  refine ⟨hvi, hint, ?_⟩
  have hpt : ∀ ω, ‖v t ω‖ ^ 2 ≤ (d + 1) * (∑ i, ∑ j, N i j t ω ^ 2 + ∑ i, A i ω ^ 2) := fun ω =>
    norm_sq_vec_le _ (fun i j => N i j t ω) (fun i => A i ω) (fun i => hv t ω i)
  have hGi : ∀ i ω, IntervalIntegrable (fun u : ℝ => G i u.toNNReal ω) volume 0 t := fun i ω =>
    intervalIntegrable_of_bdd ((hG i).measurable_path hFle ω) (fun u => hGc i _ ω) _ _
  have hGi2 : ∀ i ω, IntervalIntegrable (fun u : ℝ => G i u.toNNReal ω ^ 2) volume 0 t := fun i ω =>
    intervalIntegrable_of_bdd (((hG i).measurable_path hFle ω).pow_const 2)
      (fun u => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hGc i _ ω) 2) _ _
  have hQi2 : ∀ i j ω, IntervalIntegrable (fun u : ℝ => Q i j u.toNNReal ω ^ 2) volume 0 t :=
    fun i j ω => intervalIntegrable_of_bdd (((hQ i j).measurable_path hFle ω).pow_const 2)
      (fun u => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hQc i j _ ω) 2) _ _
  have hA_le : ∀ i ω, A i ω ^ 2 ≤ t * ∫ u in (0:ℝ)..t, G i u.toNNReal ω ^ 2 := fun i ω =>
    sq_intervalIntegral_le (NNReal.coe_nonneg t) (hGi i ω) (hGi2 i ω)
  have iN : ∀ i j, Integrable (fun ω => N i j t ω ^ 2) P := fun i j => (hN2 i j).integrable_sq
  have iA : ∀ i, Integrable (fun ω => A i ω ^ 2) P := fun i => (hA2 i).integrable_sq
  have iQ : ∀ i j, Integrable (fun ω => ∫ u in (0:ℝ)..t, Q i j u.toNNReal ω ^ 2) P := fun i j =>
    integrable_of_bdd ((hQ i j).integral_sq_measurable hFle t) (C := c ^ 2 * t) (fun ω =>
      abs_integral_le_mul (fun u => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hQc i j _ ω) 2) (NNReal.coe_nonneg t))
  have iG : ∀ i, Integrable (fun ω => ∫ u in (0:ℝ)..t, G i u.toNNReal ω ^ 2) P := fun i =>
    integrable_of_bdd ((hG i).integral_sq_measurable hFle t) (C := c ^ 2 * t) (fun ω =>
      abs_integral_le_mul (fun u => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hGc i _ ω) 2) (NNReal.coe_nonneg t))
  have iS : Integrable (fun ω => ∑ i, ∑ j, N i j t ω ^ 2 + ∑ i, A i ω ^ 2) P :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iN i j).add
      (integrable_finsetSum _ fun i _ => iA i)
  calc ∫ ω, ‖v t ω‖ ^ 2 ∂P
      ≤ ∫ ω, (d + 1) * (∑ i, ∑ j, N i j t ω ^ 2 + ∑ i, A i ω ^ 2) ∂P :=
        integral_mono hint (iS.const_mul _) hpt
    _ = (d + 1) * (∑ i, ∑ j, ∫ ω, N i j t ω ^ 2 ∂P + ∑ i, ∫ ω, A i ω ^ 2 ∂P) := by
        rw [integral_const_mul, integral_add (integrable_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun j _ => iN i j) (integrable_finsetSum _ fun i _ => iA i),
          integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iN i j,
          integral_finsetSum _ fun i _ => iA i]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        exact integral_finsetSum _ fun j _ => iN i j
    _ ≤ (d + 1) * (∑ i, ∑ j, ∫ ω, (∫ u in (0:ℝ)..t, Q i j u.toNNReal ω ^ 2) ∂P +
          ∑ i, ∫ ω, t * (∫ u in (0:ℝ)..t, G i u.toNNReal ω ^ 2) ∂P) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => le_of_eq ((hN i j).isometry (hW j) (hQ i j) hc (hQc i j) t))
          (Finset.sum_le_sum fun i _ => integral_mono (iA i) ((iG i).const_mul _) (hA_le i)))
          (by positivity)
    _ = (d + 1) * (∫ ω, (∫ u in (0:ℝ)..t, ∑ i, ∑ j, Q i j u.toNNReal ω ^ 2) ∂P +
          t * ∫ ω, (∫ u in (0:ℝ)..t, ∑ i, G i u.toNNReal ω ^ 2) ∂P) := by
        congr 2
        · have e1 : ∀ i, ∑ j, ∫ ω, (∫ u in (0:ℝ)..t, Q i j u.toNNReal ω ^ 2) ∂P =
              ∫ ω, ∑ j, (∫ u in (0:ℝ)..t, Q i j u.toNNReal ω ^ 2) ∂P := fun i =>
            (integral_finsetSum _ fun j _ => iQ i j).symm
          rw [Finset.sum_congr rfl fun i _ => e1 i,
            ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iQ i j]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          simp only
          rw [intervalIntegral.integral_finsetSum fun i _ => intervalIntegrable_of_bdd
            (Finset.measurable_sum _ fun j _ => ((hQ i j).measurable_path hFle ω).pow_const 2)
            (C := ∑ j : Fin d, c ^ 2) (fun u => by
              rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]
              exact Finset.sum_le_sum fun j _ => by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hQc i j _ ω) 2) _ _]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [intervalIntegral.integral_finsetSum fun j _ => hQi2 i j ω]
        · rw [← integral_const_mul, ← integral_finsetSum _ fun i _ => (iG i).const_mul _]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          simp only
          rw [intervalIntegral.integral_finsetSum fun i _ => hGi2 i ω, Finset.mul_sum]


/-- **maximal probability estimate** for `v = ∑ⱼ ∫ Q dWʲ + ∫ G du`. -/
theorem rep_prob (hFle : ∀ t, F t ≤ mΩ) (hW : ∀ j, IsFBM P F (Wc W j)) {c : ℝ} (hc : 0 ≤ c)
    {Q : Fin d → Fin d → ℝ≥0 → Ω → ℝ} {N : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    {G : Fin d → ℝ≥0 → Ω → ℝ} {v : ℝ≥0 → Ω → SDEState d}
    (hQ : ∀ i j, IsProg F (Q i j)) (hQc : ∀ i j u ω, |Q i j u ω| ≤ c)
    (hN : ∀ i j, IsIto P F (Wc W j) (Q i j) (N i j)) (hG : ∀ i, IsProg F (G i))
    (hGc : ∀ i u ω, |G i u ω| ≤ c)
    (hv : ∀ t ω i, v t ω i = ∑ j, N i j t ω + ∫ u in (0:ℝ)..t, G i u.toNNReal ω) (T : ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) {c' : ℝ} (hc' : 0 < c') :
    P {ω | ∃ t ≤ T, δ < ‖v t ω‖} ≤ ENNReal.ofReal (((d : ℝ) ^ 2 + 1) / δ *
      (∑ i, ∑ j, ((∫ ω, N i j T ω ^ 2 ∂P) / c' + c') / 2 +
        ∫ ω, (∫ u in (0:ℝ)..T, ∑ i, |G i u.toNNReal ω|) ∂P)) := by
  set m : ℝ := (d : ℝ) ^ 2 + 1 with hm
  have hm0 : 0 < m := by positivity
  set ε : ℝ≥0 := ⟨δ / m, by positivity⟩ with hε
  have hεv : (ε : ℝ) = δ / m := rfl
  have hεpos : (0:ℝ) < ε := by rw [hεv]; positivity
  set S : Ω → ℝ := fun ω => ∫ u in (0:ℝ)..T, ∑ i, |G i u.toNNReal ω| with hS
  have hGm : ∀ i ω, Measurable (fun u : ℝ => G i u.toNNReal ω) := fun i ω =>
    (hG i).measurable_path hFle ω
  have hGii : ∀ i ω (a b : ℝ), IntervalIntegrable (fun u : ℝ => G i u.toNNReal ω) volume a b :=
    fun i ω a b => intervalIntegrable_of_bdd (hGm i ω) (fun u => hGc i _ ω) a b
  have hSii : ∀ ω (a b : ℝ), IntervalIntegrable (fun u : ℝ => ∑ i, |G i u.toNNReal ω|) volume a b :=
    fun ω a b => intervalIntegrable_of_bdd (Finset.measurable_sum _ fun i _ => (hGm i ω).abs)
      (C := ∑ i : Fin d, c) (fun u => by
        rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
        exact Finset.sum_le_sum fun i _ => hGc i _ ω) a b
  -- pointwise bound
  have hpt : ∀ ω, ∀ t ≤ T, ‖v t ω‖ ≤ ∑ i, ∑ j, |N i j t ω| + S ω := by
    intro ω t ht
    refine (norm_le_sum_abs _).trans ?_
    have h1 : ∀ i, |v t ω i| ≤ ∑ j, |N i j t ω| + ∫ u in (0:ℝ)..t, |G i u.toNNReal ω| := by
      intro i
      rw [hv]
      refine (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_)
      exact intervalIntegral.abs_integral_le_integral_abs (NNReal.coe_nonneg t)
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add le_rfl ?_
    rw [← intervalIntegral.integral_finsetSum fun i _ => (hGii i ω 0 t).abs]
    refine intervalIntegral.integral_mono_interval le_rfl (NNReal.coe_nonneg t)
      (by exact_mod_cast ht) (Filter.Eventually.of_forall fun u => ?_) (hSii ω 0 T)
    exact Finset.sum_nonneg fun i _ => abs_nonneg _
  -- covering
  have hsub : {ω | ∃ t ≤ T, δ < ‖v t ω‖} ⊆
      (⋃ i, ⋃ j, {ω | ∃ t ≤ T, (ε : ℝ) < |N i j t ω|}) ∪ {ω | (ε : ℝ) ≤ S ω} := by
    intro ω ⟨t, ht, hδt⟩
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_and,
      not_lt, not_le] at hcon
    have h1 : ∑ i, ∑ j, |N i j t ω| ≤ ∑ i : Fin d, ∑ j : Fin d, (ε : ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcon.1 i j t ht
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := hpt ω t ht
    have h3 : (d : ℝ) * ((d : ℝ) * ε) + ε = δ := by
      rw [hεv]; field_simp; ring
    linarith [hcon.2]
  -- the pieces
  have hNi : ∀ i j, P {ω | ∃ t ≤ T, (ε : ℝ) < |N i j t ω|} ≤
      ENNReal.ofReal ((∫ ω, |N i j T ω| ∂P) / ε) := by
    intro i j
    have hmx := max_ineq (hW j).mono (hW j).le (M := N i j) (hN i j).adapted
      (fun t => ((hN i j).memLp t).integrable one_le_two) (hN i j).cont
      (fun s t hst A hA => (hN i j).setIntegral (hW j) (hQ i j) hc (hQc i j) hst hA) T ε
    rw [ENNReal.ofReal_div_of_pos hεpos, ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    simpa [ENNReal.ofReal_coe_nnreal] using hmx
  have hSm : Measurable S := by
    refine measurable_intervalIntegral (m := mΩ)
      (g := fun p : ℝ × Ω => ∑ i, |G i p.1.toNNReal p.2|) ?_ (NNReal.coe_nonneg T)
    exact Finset.measurable_sum _ fun i _ => ((hG i).measurable_uncurry hFle).abs
  have hSint : Integrable S P := by
    refine integrable_of_bdd hSm (C := (∑ i : Fin d, c) * T) fun ω => ?_
    exact abs_integral_le_mul (fun u => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
      exact Finset.sum_le_sum fun i _ => hGc i _ ω) (NNReal.coe_nonneg T)
  have hS0 : 0 ≤ᵐ[P] S := Filter.Eventually.of_forall fun ω =>
    intervalIntegral.integral_nonneg (NNReal.coe_nonneg T) fun u _ =>
      Finset.sum_nonneg fun i _ => abs_nonneg _
  have hSP : P {ω | (ε : ℝ) ≤ S ω} ≤ ENNReal.ofReal ((∫ ω, S ω ∂P) / ε) := by
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hεpos, mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg hS0 hSint _
  -- absolute moments
  have habs : ∀ i j, ∫ ω, |N i j T ω| ∂P ≤ ((∫ ω, N i j T ω ^ 2 ∂P) / c' + c') / 2 := by
    intro i j
    have h2 := (hN i j).memLp T
    calc ∫ ω, |N i j T ω| ∂P ≤ ∫ ω, (N i j T ω ^ 2 / c' + c') / 2 ∂P :=
          integral_mono (h2.integrable one_le_two).abs
            (((h2.integrable_sq.div_const _).add (integrable_const _)).div_const _)
            (fun ω => abs_le_sq_div _ _ hc')
      _ = ((∫ ω, N i j T ω ^ 2 ∂P) / c' + c') / 2 := by
          rw [integral_div, integral_add (h2.integrable_sq.div_const _) (integrable_const _),
            integral_div, integral_const, probReal_univ, one_smul]
  have hab0 : ∀ i j, 0 ≤ ∫ ω, |N i j T ω| ∂P := fun i j => integral_nonneg fun ω => abs_nonneg _
  calc P {ω | ∃ t ≤ T, δ < ‖v t ω‖}
      ≤ P ((⋃ i, ⋃ j, {ω | ∃ t ≤ T, (ε : ℝ) < |N i j t ω|}) ∪ {ω | (ε : ℝ) ≤ S ω}) :=
        measure_mono hsub
    _ ≤ (∑ i, ∑ j, P {ω | ∃ t ≤ T, (ε : ℝ) < |N i j t ω|}) + P {ω | (ε : ℝ) ≤ S ω} := by
        refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
        refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact measure_iUnion_fintype_le _ _
    _ ≤ (∑ i, ∑ j, ENNReal.ofReal ((∫ ω, |N i j T ω| ∂P) / ε)) +
          ENNReal.ofReal ((∫ ω, S ω ∂P) / ε) := by
        gcongr with i _ j _
        exact hNi i j
    _ = ENNReal.ofReal (∑ i, ∑ j, (∫ ω, |N i j T ω| ∂P) / ε + (∫ ω, S ω ∂P) / ε) := by
        rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          div_nonneg (hab0 i j) hεpos.le) (div_nonneg (integral_nonneg_of_ae hS0) hεpos.le),
          ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
            div_nonneg (hab0 i j) hεpos.le)]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (hab0 i j) hεpos.le)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : ∀ x : ℝ, x / ε = m / δ * x := fun x => by rw [hεv]; field_simp
        simp_rw [e, ← Finset.mul_sum]
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => habs i j) le_rfl) (by positivity)

end Rep

end SXI
-- ===== J =====

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false

namespace SXI
open EthierKurtz

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

theorem integral_swap {P : Measure Ω} [IsFiniteMeasure P] {g : ℝ × Ω → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ p, |g p| ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (∫ u in (0:ℝ)..t, g (u, ω)) ∂P = ∫ u in (0:ℝ)..t, (∫ ω, g (u, ω) ∂P) := by
  rw [← integral_μT ht hg hC]
  unfold μT
  rw [integral_prod g (integrable_of_bdd hg hC), intervalIntegral.integral_of_le ht]

theorem measurable_integral_right {P : Measure Ω} [SFinite P] {g : ℝ × Ω → ℝ} (hg : Measurable g) :
    Measurable (fun u : ℝ => ∫ ω, g (u, ω) ∂P) :=
  (StronglyMeasurable.integral_prod_right' (ν := P) hg.stronglyMeasurable).measurable

theorem measurable_uncurry_CA {X : ℝ≥0 → Ω → SDEState d} (hc : ∀ ω, Continuous fun t => X t ω)
    (hm : ∀ t, Measurable (X t)) : Measurable (fun p : ℝ × Ω => X p.1.toNNReal p.2) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun (u : ℝ) ω => X u.toNNReal ω)
    (fun ω => (hc ω).comp continuous_real_toNNReal) (fun u => hm _)

theorem integral_le_of_le {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {C : ℝ}
    (hf : Integrable f P) (h : ∀ ω, f ω ≤ C) : ∫ ω, f ω ∂P ≤ C := by
  have := integral_mono hf (integrable_const C) h
  rwa [integral_const, probReal_univ, one_smul] at this

theorem norm_le_sq_div (x : ℝ) (c : ℝ) (hc : 0 < c) : |x| ≤ (x ^ 2 / c + c) / 2 :=
  abs_le_sq_div x c hc

theorem swap_le {P : Measure Ω} [IsProbabilityMeasure P] {g : ℝ × Ω → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ p, |g p| ≤ C) {Z : ℝ → Ω → ℝ} (hZ : ∀ u, Integrable (Z u) P) {K : ℝ}
    (hgZ : ∀ u ω, g (u, ω) ≤ K * Z u ω)
    {t : ℝ} (ht : 0 ≤ t) (hφ : IntervalIntegrable (fun u => ∫ ω, Z u ω ∂P) volume 0 t) :
    ∫ ω, (∫ u in (0:ℝ)..t, g (u, ω)) ∂P ≤ K * ∫ u in (0:ℝ)..t, (∫ ω, Z u ω ∂P) := by
  rw [integral_swap hg hC ht, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht ?_ (hφ.const_mul K) fun u _ => ?_
  · refine intervalIntegrable_of_bdd (measurable_integral_right hg) (C := C) (fun u => ?_) _ _
    refine (abs_integral_le_integral_abs).trans ?_
    exact integral_le_of_le (integrable_of_bdd (hg.comp (measurable_const.prodMk measurable_id))
      (fun ω => hC _)).abs fun ω => hC _
  · rw [← integral_const_mul]
    exact integral_mono (integrable_of_bdd (hg.comp (measurable_const.prodMk measurable_id))
      (fun ω => hC _)) ((hZ u).const_mul K) fun ω => hgZ u ω

section Picard

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → MeasurableSpace Ω}
  {W : ℝ≥0 → Ω → SDEState d} {ξ : Ω → SDEState d}
  {s : ℝ≥0 × SDEState d → SDEDiffusion d} {b : ℝ≥0 × SDEState d → SDEState d} {K0 L : ℝ}

/-- standing hypotheses for the Picard iteration. -/
structure PicHyp (P : Measure Ω) (F : ℝ≥0 → MeasurableSpace Ω) (W : ℝ≥0 → Ω → SDEState d)
    (ξ : Ω → SDEState d) (s : ℝ≥0 × SDEState d → SDEDiffusion d)
    (b : ℝ≥0 × SDEState d → SDEState d) (K0 L : ℝ) : Prop where
  Fm : Monotone F
  Fle : ∀ t, F t ≤ mΩ
  null : ∀ N, MeasurableSet N → P N = 0 → MeasurableSet[F 0] N
  W : ∀ j, IsFBM P F (Wc W j)
  ξm : Measurable[F 0] ξ
  sm : Measurable s
  bm : Measurable b
  hK0 : 0 ≤ K0
  hL0 : 0 ≤ L
  sC : ∀ z, ‖s z‖ ≤ K0
  bC : ∀ z, ‖b z‖ ≤ K0
  sL : ∀ t x y, ‖s (t, x) - s (t, y)‖ ≤ L * ‖x - y‖
  bL : ∀ t x y, ‖b (t, x) - b (t, y)‖ ≤ L * ‖x - y‖

variable (h : PicHyp P F W ξ s b K0 L)
include h

theorem PicHyp.itoS {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (i j : Fin d) :
    IsIto P F (Wc W j) (Hs s X i j) (ito P F W j (Hs s X i j)) :=
  ito_spec h.W h.null (Hs_prog h.Fm hX h.sm i j) h.hK0 (Hs_bdd h.sC i j)

theorem PicHyp.step_CA {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X) : CA F (step P F W ξ s b X) := by
  refine ⟨fun ω => ?_, fun t => ?_⟩
  · refine continuous_vec fun i => ?_
    refine (continuous_const.add (continuous_finsetSum _ fun j _ => (h.itoS hX i j).cont ω)).add ?_
    exact continuous_primitive_nnreal ((Hb_prog h.Fm hX h.bm i).measurable_path h.Fle ω)
      (fun u => Hb_bdd h.bC i _ ω)
  · refine measurable_vec fun i => ?_
    refine ((measurable_coord (h.ξm.mono (h.Fm bot_le) le_rfl) i).add
      (Finset.measurable_sum _ fun j _ => (h.itoS hX i j).adapted t)).add ?_
    exact (Hb_prog h.Fm hX h.bm i).adapted_integral t

theorem PicHyp.pic_CA (n : ℕ) : CA F (pic P F W ξ s b n) := by
  induction n with
  | zero =>
    refine ⟨fun ω => continuous_const, fun t => ?_⟩
    exact h.ξm.mono (h.Fm bot_le) le_rfl
  | succ n ih => exact h.step_CA ih

theorem PicHyp.measurable_of_CA {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (t : ℝ≥0) :
    Measurable (X t) := (hX.adapted t).mono (h.Fle t) le_rfl

/-- representation of `step X - ξ`. -/
theorem PicHyp.rep0 {X : ℝ≥0 → Ω → SDEState d} (t : ℝ≥0) (ω : Ω) (i : Fin d) :
    (step P F W ξ s b X t ω - ξ ω) i =
      ∑ j, ito P F W j (Hs s X i j) t ω + ∫ u in (0:ℝ)..t, Hb b X i u.toNNReal ω := by
  simp only [step, PiLp.sub_apply]
  ring

/-- representation of `step X - step Y`. -/
theorem PicHyp.rep1 {X Y : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (hY : CA F Y) (t : ℝ≥0) (ω : Ω)
    (i : Fin d) :
    (step P F W ξ s b X t ω - step P F W ξ s b Y t ω) i =
      ∑ j, (1 * ito P F W j (Hs s X i j) t ω + (-1) * ito P F W j (Hs s Y i j) t ω) +
        ∫ u in (0:ℝ)..t, (Hb b X i u.toNNReal ω - Hb b Y i u.toNNReal ω) := by
  simp only [step, PiLp.sub_apply]
  rw [intervalIntegral.integral_sub
    (intervalIntegrable_of_bdd ((Hb_prog h.Fm hX h.bm i).measurable_path h.Fle ω)
      (fun u => Hb_bdd h.bC i _ ω) _ _)
    (intervalIntegrable_of_bdd ((Hb_prog h.Fm hY h.bm i).measurable_path h.Fle ω)
      (fun u => Hb_bdd h.bC i _ ω) _ _)]
  simp only [Finset.sum_add_distrib, one_mul, neg_one_mul, Finset.sum_neg_distrib]
  ring

theorem PicHyp.itoD {X Y : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (hY : CA F Y) (i j : Fin d) :
    IsIto P F (Wc W j) (fun u ω => 1 * Hs s X i j u ω + (-1) * Hs s Y i j u ω)
      (fun t ω => 1 * ito P F W j (Hs s X i j) t ω + (-1) * ito P F W j (Hs s Y i j) t ω) :=
  (h.itoS hX i j).lin (h.W j) (h.itoS hY i j) (Hs_prog h.Fm hX h.sm i j)
    (Hs_prog h.Fm hY h.sm i j) h.hK0 h.hK0 (Hs_bdd h.sC i j) (Hs_bdd h.sC i j) 1 (-1)

theorem PicHyp.progD {X Y : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (hY : CA F Y) (i j : Fin d) :
    IsProg F (fun u ω => 1 * Hs s X i j u ω + (-1) * Hs s Y i j u ω) :=
  (Hs_prog h.Fm hX h.sm i j).lin (Hs_prog h.Fm hY h.sm i j) 1 (-1)

theorem PicHyp.progDb {X Y : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (hY : CA F Y) (i : Fin d) :
    IsProg F (fun u ω => Hb b X i u ω - Hb b Y i u ω) := by
  have := (Hb_prog h.Fm hX h.bm i).lin (Hb_prog h.Fm hY h.bm i) 1 (-1)
  intro t; simpa [sub_eq_add_neg] using this t

theorem PicHyp.bddD {X Y : ℝ≥0 → Ω → SDEState d} (i j : Fin d) (u : ℝ≥0) (ω : Ω) :
    |1 * Hs s X i j u ω + (-1) * Hs s Y i j u ω| ≤ 2 * K0 := by
  have h1 := Hs_bdd (X := X) h.sC i j u ω
  have h2 := Hs_bdd (X := Y) h.sC i j u ω
  rw [one_mul, neg_one_mul, ← sub_eq_add_neg]
  exact (abs_sub _ _).trans (by linarith)

theorem PicHyp.bddDb {X Y : ℝ≥0 → Ω → SDEState d} (i : Fin d) (u : ℝ≥0) (ω : Ω) :
    |Hb b X i u ω - Hb b Y i u ω| ≤ 2 * K0 := by
  have h1 := Hb_bdd (X := X) h.bC i u ω
  have h2 := Hb_bdd (X := Y) h.bC i u ω
  exact (abs_sub _ _).trans (by linarith)


theorem PicHyp.rep0_L2 {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (t : ℝ≥0) :
    (∀ i, MemLp (fun ω => (step P F W ξ s b X t ω - ξ ω) i) 2 P) ∧
    Integrable (fun ω => ‖step P F W ξ s b X t ω - ξ ω‖ ^ 2) P ∧
    ∫ ω, ‖step P F W ξ s b X t ω - ξ ω‖ ^ 2 ∂P ≤
      (d + 1) * (d * d * K0 ^ 2 * t + t * (d * K0 ^ 2 * t)) := by
  obtain ⟨h1, h2, h3⟩ := rep_L2 (v := fun t ω => step P F W ξ s b X t ω - ξ ω) h.Fle h.W h.hK0
    (fun i j => Hs_prog h.Fm hX h.sm i j) (fun i j => Hs_bdd h.sC i j) (fun i j => h.itoS hX i j)
    (fun i => Hb_prog h.Fm hX h.bm i) (fun i => Hb_bdd h.bC i)
    (fun t ω i => h.rep0 (X := X) t ω i) t
  refine ⟨h1, h2, h3.trans ?_⟩
  have hb2 : ∀ (x : ℝ), |x| ≤ K0 → x ^ 2 ≤ K0 ^ 2 := fun x hx => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg t)))
    (by positivity)
  · refine integral_le_of_le ?_ fun ω => ?_
    · refine integrable_of_bdd (measurable_intervalIntegral (m := mΩ)
        (g := fun p : ℝ × Ω => ∑ i, ∑ j, Hs s X i j p.1.toNNReal p.2 ^ 2)
        (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
          ((Hs_prog h.Fm hX h.sm i j).measurable_uncurry h.Fle).pow_const 2) (NNReal.coe_nonneg t))
        (C := (d * d * K0 ^ 2) * t) fun ω => abs_integral_le_mul (fun u => ?_) (NNReal.coe_nonneg t)
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)]
      calc _ ≤ ∑ i : Fin d, ∑ j : Fin d, K0 ^ 2 := Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => hb2 _ (Hs_bdd h.sC i j _ ω)
        _ = d * d * K0 ^ 2 := by simp; ring
    · refine (le_abs_self _).trans (abs_integral_le_mul (fun u => ?_) (NNReal.coe_nonneg t))
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)]
      calc _ ≤ ∑ i : Fin d, ∑ j : Fin d, K0 ^ 2 := Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => hb2 _ (Hs_bdd h.sC i j _ ω)
        _ = d * d * K0 ^ 2 := by simp; ring
  · refine integral_le_of_le ?_ fun ω => ?_
    · refine integrable_of_bdd (measurable_intervalIntegral (m := mΩ)
        (g := fun p : ℝ × Ω => ∑ i, Hb b X i p.1.toNNReal p.2 ^ 2)
        (Finset.measurable_sum _ fun i _ =>
          ((Hb_prog h.Fm hX h.bm i).measurable_uncurry h.Fle).pow_const 2) (NNReal.coe_nonneg t))
        (C := (d * K0 ^ 2) * t) fun ω => abs_integral_le_mul (fun u => ?_) (NNReal.coe_nonneg t)
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      calc _ ≤ ∑ i : Fin d, K0 ^ 2 := Finset.sum_le_sum fun i _ => hb2 _ (Hb_bdd h.bC i _ ω)
        _ = d * K0 ^ 2 := by simp
    · refine (le_abs_self _).trans (abs_integral_le_mul (fun u => ?_) (NNReal.coe_nonneg t))
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      calc _ ≤ ∑ i : Fin d, K0 ^ 2 := Finset.sum_le_sum fun i _ => hb2 _ (Hb_bdd h.bC i _ ω)
        _ = d * K0 ^ 2 := by simp


theorem PicHyp.rep1_L2 {X Y : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (hY : CA F Y) (t : ℝ≥0) :
    (∀ i, MemLp (fun ω => (step P F W ξ s b X t ω - step P F W ξ s b Y t ω) i) 2 P) ∧
    Integrable (fun ω => ‖step P F W ξ s b X t ω - step P F W ξ s b Y t ω‖ ^ 2) P ∧
    ∫ ω, ‖step P F W ξ s b X t ω - step P F W ξ s b Y t ω‖ ^ 2 ∂P ≤
      (d + 1) * (∫ ω, (∫ u in (0:ℝ)..t, ∑ i, ∑ j, (1 * Hs s X i j u.toNNReal ω +
        (-1) * Hs s Y i j u.toNNReal ω) ^ 2) ∂P +
        t * ∫ ω, (∫ u in (0:ℝ)..t, ∑ i, (Hb b X i u.toNNReal ω - Hb b Y i u.toNNReal ω) ^ 2) ∂P) :=
  rep_L2 (v := fun t ω => step P F W ξ s b X t ω - step P F W ξ s b Y t ω) h.Fle h.W
    (by linarith [h.hK0] : (0:ℝ) ≤ 2 * K0)
    (fun i j => h.progD hX hY i j) (fun i j => h.bddD i j) (fun i j => h.itoD hX hY i j)
    (fun i => h.progDb hX hY i) (fun i => h.bddDb i) (fun t ω i => h.rep1 hX hY t ω i) t

theorem PicHyp.sumQ_eq {X Y : ℝ≥0 → Ω → SDEState d} (u : ℝ≥0) (ω : Ω) :
    ∑ i, ∑ j, (1 * Hs s X i j u ω + (-1) * Hs s Y i j u ω) ^ 2 =
      ‖s (u, X u ω) - s (u, Y u ω)‖ ^ 2 := by
  rw [norm_sq_diff]
  simp [Hs, sub_eq_add_neg]

theorem PicHyp.sumG_eq {X Y : ℝ≥0 → Ω → SDEState d} (u : ℝ≥0) (ω : Ω) :
    ∑ i, (Hb b X i u ω - Hb b Y i u ω) ^ 2 = ‖b (u, X u ω) - b (u, Y u ω)‖ ^ 2 := by
  rw [norm_sq_state]
  simp [Hb]

theorem PicHyp.rep1_lip {X Y : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (hY : CA F Y) (t : ℝ≥0)
    (hZ : ∀ u : ℝ, Integrable (fun ω => ‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2) P)
    (hφ : IntervalIntegrable (fun u : ℝ => ∫ ω, ‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2 ∂P) volume 0 t) :
    ∫ ω, ‖step P F W ξ s b X t ω - step P F W ξ s b Y t ω‖ ^ 2 ∂P ≤
      (d + 1) * L ^ 2 * (1 + t) *
        ∫ u in (0:ℝ)..t, (∫ ω, ‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2 ∂P) := by
  obtain ⟨-, -, h3⟩ := h.rep1_L2 hX hY t
  have hsq : ∀ x : ℝ, |x| ≤ 2 * K0 → x ^ 2 ≤ (2 * K0) ^ 2 := fun x hx => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hQm : Measurable (fun p : ℝ × Ω => ∑ i, ∑ j, (1 * Hs s X i j p.1.toNNReal p.2 +
      (-1) * Hs s Y i j p.1.toNNReal p.2) ^ 2) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      ((h.progD hX hY i j).measurable_uncurry h.Fle).pow_const 2
  have hGm : Measurable (fun p : ℝ × Ω => ∑ i, (Hb b X i p.1.toNNReal p.2 -
      Hb b Y i p.1.toNNReal p.2) ^ 2) :=
    Finset.measurable_sum _ fun i _ => ((h.progDb hX hY i).measurable_uncurry h.Fle).pow_const 2
  have hQ := swap_le (P := P) hQm (C := ∑ i : Fin d, ∑ j : Fin d, (2 * K0) ^ 2) (fun p => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsq _ (h.bddD i j _ _))
    hZ (K := L ^ 2) (fun u ω => by
      simp only
      rw [h.sumQ_eq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h.sL _ _ _) 2) (NNReal.coe_nonneg t) hφ
  have hG := swap_le (P := P) hGm (C := ∑ i : Fin d, (2 * K0) ^ 2) (fun p => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact Finset.sum_le_sum fun i _ => hsq _ (h.bddDb i _ _))
    hZ (K := L ^ 2) (fun u ω => by
      simp only
      rw [h.sumG_eq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h.bL _ _ _) 2) (NNReal.coe_nonneg t) hφ
  have hI0 : 0 ≤ ∫ u in (0:ℝ)..t, (∫ ω, ‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2 ∂P) :=
    intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun u _ =>
      integral_nonneg fun ω => sq_nonneg _
  refine h3.trans ?_
  have ht0 := NNReal.coe_nonneg t
  set I := ∫ u in (0:ℝ)..t, (∫ ω, ‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2 ∂P)
  have := mul_le_mul_of_nonneg_left (add_le_add hQ (mul_le_mul_of_nonneg_left hG ht0))
    (by positivity : (0:ℝ) ≤ d + 1)
  refine this.trans (le_of_eq ?_)
  ring

end Picard

end SXI
-- ===== K =====

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false

namespace SXI
open EthierKurtz

theorem geom_cauchy_limit' {E : Type*} [MetricSpace E] [CompleteSpace E] [Nonempty E] {F : ℕ → ℝ≥0 → E}
    (hF : ∀ k, Continuous (F k))
    (hK : ∀ T : ℕ, ∃ K, ∀ k ≥ K, ∀ t ≤ (T : ℝ≥0), dist (F (k + 1) t) (F k t) ≤ (1 / 2 : ℝ) ^ k) :
    (∀ t, CauchySeq fun k => F k t) ∧
    (∀ T : ℕ, ∃ K, ∀ m ≥ K, ∀ t ≤ (T : ℝ≥0),
      dist (F m t) (limUnder atTop (fun k => F k t)) ≤ 2 * (1 / 2 : ℝ) ^ m) ∧
    Continuous (fun t => limUnder atTop fun k => F k t) := by
  have hstep : ∀ (T : ℕ) (K : ℕ), (∀ k ≥ K, ∀ t ≤ (T : ℝ≥0), dist (F (k + 1) t) (F k t) ≤
      (1 / 2 : ℝ) ^ k) → ∀ (t : ℝ≥0) (m : ℕ), K ≤ m → t ≤ T → ∀ n : ℕ,
      dist (F (n + m) t) (F (n + 1 + m) t) ≤ 2 * (1 / 2 : ℝ) ^ m / 2 / 2 ^ n := by
    intro T K hKT t m hKm htm n
    rw [dist_comm, show n + 1 + m = n + m + 1 by omega]
    have h1 := hKT (n + m) (by omega) t htm
    have h2 : (1 / 2 : ℝ) ^ (n + m) = 2 * (1 / 2 : ℝ) ^ m / 2 / 2 ^ n := by
      rw [pow_add, div_pow, one_pow]; field_simp
    linarith
  have hcau : ∀ t, CauchySeq fun k => F k t := by
    intro t
    obtain ⟨K, hK'⟩ := hK ⌈t⌉₊
    exact (cauchySeq_shift K).1 (cauchySeq_of_le_geometric_two (C := 2 * (1 / 2 : ℝ) ^ K)
      (hstep _ K hK' t K le_rfl (Nat.le_ceil t)))
  have hbd : ∀ T : ℕ, ∃ K, ∀ m ≥ K, ∀ t ≤ (T : ℝ≥0),
      dist (F m t) (limUnder atTop (fun k => F k t)) ≤ 2 * (1 / 2 : ℝ) ^ m := by
    intro T
    obtain ⟨K, hK'⟩ := hK T
    refine ⟨K, fun m hm t ht => ?_⟩
    have hlim : Tendsto (fun n => F (n + m) t) atTop (𝓝 (limUnder atTop fun k => F k t)) :=
      (hcau t).tendsto_limUnder.comp (tendsto_add_atTop_nat m)
    have := dist_le_of_le_geometric_two_of_tendsto (C := 2 * (1 / 2 : ℝ) ^ m)
      (hstep T K hK' t m hm ht) hlim 0
    simpa using this
  refine ⟨hcau, hbd, ?_⟩
  refine continuous_iff_continuousAt.2 fun t0 => ?_
  refine continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨K, hK'⟩ := hbd (⌈t0⌉₊ + 1)
  set m := max K n0
  refine ⟨{t | t < ((⌈t0⌉₊ + 1 : ℕ) : ℝ≥0)}, ?_, F m, (hF m).continuousAt, fun y hy => ?_⟩
  · refine (isOpen_lt continuous_id continuous_const).mem_nhds ?_
    show t0 < ((⌈t0⌉₊ + 1 : ℕ) : ℝ≥0)
    exact (Nat.le_ceil t0).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  · apply hεu
    have h1 := hK' m (le_max_left _ _) y (le_of_lt hy)
    have h2 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ n0 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
    rw [dist_comm]
    linarith


theorem iI_of_bdd_on {f : ℝ → ℝ} (hf : Measurable f) {C t : ℝ} (ht : 0 ≤ t)
    (hC : ∀ u, 0 ≤ u → u ≤ t → |f u| ≤ C) : IntervalIntegrable f volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  refine Measure.integrableOn_of_bounded (M := C) (by simp) hf.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun u hu => by rw [Real.norm_eq_abs]; exact hC u hu.1.le hu.2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

/-- the a-priori `L²` bound for `step X - ξ`. -/
noncomputable def G0 (d : ℕ) (K0 : ℝ) (t : ℝ) : ℝ := (d + 1) * (d * d * K0 ^ 2 * t + t * (d * K0 ^ 2 * t))

theorem G0_mono {K0 t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) : G0 d K0 t ≤ G0 d K0 T := by
  have hT : 0 ≤ T := ht.trans htT
  unfold G0; gcongr

theorem G0_nonneg {K0 t : ℝ} (ht : 0 ≤ t) : 0 ≤ G0 d K0 t := by unfold G0; positivity

theorem dct2 {P : Measure Ω} [IsProbabilityMeasure P] {g : ℕ → ℝ × Ω → ℝ}
    (hg : ∀ n, Measurable (g n)) {C : ℝ} (hC : ∀ n p, |g n p| ≤ C)
    (hlim : ∀ᵐ ω ∂P, ∀ u, Tendsto (fun n => g n (u, ω)) atTop (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ ω, (∫ u in (0:ℝ)..t, g n (u, ω)) ∂P) atTop (𝓝 0) := by
  have inner : ∀ᵐ ω ∂P, Tendsto (fun n => ∫ u in (0:ℝ)..t, g n (u, ω)) atTop (𝓝 0) := by
    filter_upwards [hlim] with ω hω
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (a := 0) (b := t) (l := atTop) (F := fun n u => g n (u, ω)) (f := fun _ => (0:ℝ))
      (fun _ => C)
      (Eventually.of_forall fun n =>
        ((hg n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun u _ => by
        rw [Real.norm_eq_abs]; exact hC n _)
      intervalIntegrable_const (ae_of_all _ fun u _ => hω u)
    simpa using this
  have := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n ω => ∫ u in (0:ℝ)..t, g n (u, ω)) (f := fun _ => (0:ℝ)) (fun _ => C * t)
    (fun n => (measurable_intervalIntegral (m := mΩ) (hg n) ht).aestronglyMeasurable)
    (integrable_const _)
    (fun n => ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact abs_integral_le_mul (fun u => hC n (u, ω)) ht) inner
  simpa using this

section PicLim

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → MeasurableSpace Ω}
  {W : ℝ≥0 → Ω → SDEState d} {ξ : Ω → SDEState d}
  {s : ℝ≥0 × SDEState d → SDEDiffusion d} {b : ℝ≥0 × SDEState d → SDEState d} {K0 L : ℝ}

variable (h : PicHyp P F W ξ s b K0 L)
include h

theorem PicHyp.picξ_L2 (n : ℕ) (t : ℝ≥0) :
    Integrable (fun ω => ‖pic P F W ξ s b n t ω - ξ ω‖ ^ 2) P ∧
    ∫ ω, ‖pic P F W ξ s b n t ω - ξ ω‖ ^ 2 ∂P ≤ G0 d K0 t := by
  cases n with
  | zero => simp [pic]; exact G0_nonneg (NNReal.coe_nonneg t)
  | succ n =>
    obtain ⟨-, h2, h3⟩ := h.rep0_L2 (h.pic_CA n) t
    exact ⟨h2, h3⟩

theorem PicHyp.D_L2 (n : ℕ) (t : ℝ≥0) :
    Integrable (fun ω => ‖pic P F W ξ s b (n + 1) t ω - pic P F W ξ s b n t ω‖ ^ 2) P ∧
    ∫ ω, ‖pic P F W ξ s b (n + 1) t ω - pic P F W ξ s b n t ω‖ ^ 2 ∂P ≤ 4 * G0 d K0 t := by
  obtain ⟨ia, ba⟩ := h.picξ_L2 (n + 1) t
  obtain ⟨ib, bb⟩ := h.picξ_L2 n t
  have hle : ∀ ω, ‖pic P F W ξ s b (n + 1) t ω - pic P F W ξ s b n t ω‖ ^ 2 ≤
      2 * ‖pic P F W ξ s b (n + 1) t ω - ξ ω‖ ^ 2 + 2 * ‖pic P F W ξ s b n t ω - ξ ω‖ ^ 2 := by
    intro ω
    have e : pic P F W ξ s b (n + 1) t ω - pic P F W ξ s b n t ω =
        (pic P F W ξ s b (n + 1) t ω - ξ ω) - (pic P F W ξ s b n t ω - ξ ω) := by abel
    rw [e]
    have := norm_sub_le (pic P F W ξ s b (n + 1) t ω - ξ ω) (pic P F W ξ s b n t ω - ξ ω)
    have h0 := norm_nonneg (pic P F W ξ s b (n + 1) t ω - ξ ω - (pic P F W ξ s b n t ω - ξ ω))
    nlinarith [sq_nonneg (‖pic P F W ξ s b (n + 1) t ω - ξ ω‖ - ‖pic P F W ξ s b n t ω - ξ ω‖)]
  have hm : Measurable (fun ω => ‖pic P F W ξ s b (n + 1) t ω - pic P F W ξ s b n t ω‖ ^ 2) :=
    ((h.measurable_of_CA (h.pic_CA (n + 1)) t).sub (h.measurable_of_CA (h.pic_CA n) t)).norm.pow_const 2
  have iD : Integrable (fun ω => ‖pic P F W ξ s b (n + 1) t ω - pic P F W ξ s b n t ω‖ ^ 2) P :=
    ((ia.const_mul 2).add (ib.const_mul 2)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle ω)
  refine ⟨iD, (integral_mono iD ((ia.const_mul 2).add (ib.const_mul 2)) hle).trans ?_⟩
  show ∫ ω, (2 * ‖pic P F W ξ s b (n + 1) t ω - ξ ω‖ ^ 2 + 2 * ‖pic P F W ξ s b n t ω - ξ ω‖ ^ 2) ∂P ≤ _
  rw [integral_add (ia.const_mul 2) (ib.const_mul 2), integral_const_mul, integral_const_mul]
  linarith

/-- the `L²` distance of consecutive iterates, as a function of real time. -/
noncomputable def fD (P : Measure Ω) (F : ℝ≥0 → MeasurableSpace Ω) (W : ℝ≥0 → Ω → SDEState d)
    (ξ : Ω → SDEState d) (s : ℝ≥0 × SDEState d → SDEDiffusion d)
    (b : ℝ≥0 × SDEState d → SDEState d) (n : ℕ) (u : ℝ) : ℝ :=
  ∫ ω, ‖pic P F W ξ s b (n + 1) u.toNNReal ω - pic P F W ξ s b n u.toNNReal ω‖ ^ 2 ∂P

omit h in
theorem fD_nonneg (n : ℕ) (u : ℝ) : 0 ≤ fD P F W ξ s b n u :=
  integral_nonneg fun ω => sq_nonneg _

theorem PicHyp.fD_meas (n : ℕ) : Measurable (fD P F W ξ s b n) := by
  have h1 := measurable_uncurry_CA (h.pic_CA (n + 1)).cont (h.measurable_of_CA (h.pic_CA (n + 1)))
  have h2 := measurable_uncurry_CA (h.pic_CA n).cont (h.measurable_of_CA (h.pic_CA n))
  exact measurable_integral_right (P := P) (g := fun p : ℝ × Ω =>
    ‖pic P F W ξ s b (n + 1) p.1.toNNReal p.2 - pic P F W ξ s b n p.1.toNNReal p.2‖ ^ 2)
    ((h1.sub h2).norm.pow_const 2)

theorem PicHyp.fD_le (n : ℕ) {u T : ℝ} (hu : 0 ≤ u) (huT : u ≤ T) :
    fD P F W ξ s b n u ≤ 4 * G0 d K0 T := by
  refine (h.D_L2 n u.toNNReal).2.trans ?_
  have := G0_mono (d := d) (K0 := K0) (NNReal.coe_nonneg u.toNNReal)
    (show (u.toNNReal : ℝ) ≤ T by rw [Real.coe_toNNReal _ hu]; exact huT)
  linarith

theorem PicHyp.fD_ii (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fD P F W ξ s b n) volume 0 t :=
  iI_of_bdd_on (h.fD_meas n) ht fun u hu hut => by
    rw [abs_of_nonneg (fD_nonneg n u)]; exact h.fD_le n hu hut

theorem PicHyp.fD_step (n : ℕ) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    fD P F W ξ s b (n + 1) t ≤ 0 + (d + 1) * L ^ 2 * (1 + T) * ∫ u in (0:ℝ)..t, fD P F W ξ s b n u := by
  have := h.rep1_lip (h.pic_CA (n + 1)) (h.pic_CA n) t.toNNReal (fun u => (h.D_L2 n _).1)
    (by rw [Real.coe_toNNReal _ ht]; exact h.fD_ii n ht)
  rw [Real.coe_toNNReal _ ht] at this
  have hI : 0 ≤ ∫ u in (0:ℝ)..t, fD P F W ξ s b n u :=
    intervalIntegral.integral_nonneg ht fun u _ => fD_nonneg n u
  refine this.trans ?_
  rw [zero_add]
  have hL := h.hL0
  refine mul_le_mul_of_nonneg_right ?_ hI
  gcongr

theorem PicHyp.fD_bound (n : ℕ) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    fD P F W ξ s b n t ≤ 4 * G0 d K0 T * ((d + 1) * L ^ 2 * (1 + T) * T) ^ n / (n.factorial : ℝ) := by
  have hT : 0 ≤ T := ht.trans htT
  have hC : (0:ℝ) ≤ (d + 1) * L ^ 2 * (1 + T) := by positivity
  have := iter_bound (f := fD P F W ξ s b) (T := T) (a := 0) (C := (d + 1) * L ^ 2 * (1 + T))
    (B := 4 * G0 d K0 T) le_rfl hC (fun n => h.fD_meas n)
    (fun n => ⟨4 * G0 d K0 T, fun u hu huT => by
      rw [abs_of_nonneg (fD_nonneg n u)]; exact h.fD_le n hu huT⟩)
    (fun u hu huT => by simpa using h.fD_le 0 hu huT)
    (fun n u hu huT => h.fD_step n hu huT) n t ht htT
  refine this.trans ?_
  rw [zero_mul, zero_add]
  have hB : 0 ≤ 4 * G0 d K0 T := by have := G0_nonneg (d := d) (K0 := K0) hT; linarith
  gcongr

theorem PicHyp.phi_meas {X Y : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (hY : CA F Y) :
    Measurable (fun u : ℝ => ∫ ω, ‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2 ∂P) := by
  have h1 := measurable_uncurry_CA hX.cont (h.measurable_of_CA hX)
  have h2 := measurable_uncurry_CA hY.cont (h.measurable_of_CA hY)
  exact measurable_integral_right (P := P) (g := fun p : ℝ × Ω =>
    ‖X p.1.toNNReal p.2 - Y p.1.toNNReal p.2‖ ^ 2) ((h1.sub h2).norm.pow_const 2)

/-- maximal probability estimate for the difference of two Picard images. -/
theorem PicHyp.prob_step {X Y : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (hY : CA F Y) (T : ℝ≥0)
    {δ c' a : ℝ} (hδ : 0 < δ) (hc' : 0 < c')
    (hZ : ∀ u : ℝ, Integrable (fun ω => ‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2) P)
    (ha : ∀ u : ℝ, 0 ≤ u → u ≤ T → ∫ ω, ‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2 ∂P ≤ a) :
    P {ω | ∃ t ≤ T, δ < ‖step P F W ξ s b X t ω - step P F W ξ s b Y t ω‖} ≤
      ENNReal.ofReal (((d : ℝ) ^ 2 + 1) / δ * (∑ i : Fin d, ∑ j : Fin d,
        ((L ^ 2 * (T * a)) / c' + c') / 2 + d * L / 2 * (T * (a / c' + c')))) := by
  have hT := NNReal.coe_nonneg T
  have hφ : IntervalIntegrable (fun u : ℝ => ∫ ω, ‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2 ∂P)
      volume 0 T := iI_of_bdd_on (h.phi_meas hX hY) hT fun u hu huT => by
    rw [abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)]; exact ha u hu huT
  have hIa : ∫ u in (0:ℝ)..T, (∫ ω, ‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2 ∂P) ≤ T * a := by
    have := intervalIntegral.integral_mono_on hT hφ intervalIntegrable_const
      (fun u hu => ha u hu.1 hu.2)
    simpa using this
  refine (rep_prob (v := fun t ω => step P F W ξ s b X t ω - step P F W ξ s b Y t ω) h.Fle h.W
    (by linarith [h.hK0] : (0:ℝ) ≤ 2 * K0)
    (fun i j => h.progD hX hY i j) (fun i j => h.bddD i j) (fun i j => h.itoD hX hY i j)
    (fun i => h.progDb hX hY i) (fun i => h.bddDb i) (fun t ω i => h.rep1 hX hY t ω i) T hδ
    hc').trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hiso := (h.itoD hX hY i j).isometry (h.W j) (h.progD hX hY i j)
      (by linarith [h.hK0] : (0:ℝ) ≤ 2 * K0) (h.bddD i j) T
    have hsq : ∀ x : ℝ, |x| ≤ 2 * K0 → x ^ 2 ≤ (2 * K0) ^ 2 := fun x hx => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hgm : Measurable (fun p : ℝ × Ω => (1 * Hs s X i j p.1.toNNReal p.2 +
        (-1) * Hs s Y i j p.1.toNNReal p.2) ^ 2) :=
      ((h.progD hX hY i j).measurable_uncurry h.Fle).pow_const 2
    have hQ := swap_le (P := P) hgm (C := (2 * K0) ^ 2) (fun p => by
        rw [abs_of_nonneg (sq_nonneg _)]; exact hsq _ (h.bddD i j _ _))
      hZ (K := L ^ 2) (fun u ω => by
        simp only
        have e1 : (1 * Hs s X i j u.toNNReal ω + (-1) * Hs s Y i j u.toNNReal ω) ^ 2 ≤
            ∑ i, ∑ j, (1 * Hs s X i j u.toNNReal ω + (-1) * Hs s Y i j u.toNNReal ω) ^ 2 := by
          refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j,
            (1 * Hs s X i j u.toNNReal ω + (-1) * Hs s Y i j u.toNNReal ω) ^ 2)
            (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i))
          exact Finset.single_le_sum (f := fun j =>
            (1 * Hs s X i j u.toNNReal ω + (-1) * Hs s Y i j u.toNNReal ω) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ j)
        refine e1.trans ?_
        rw [h.sumQ_eq, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (h.sL _ _ _) 2) hT hφ
    have hN : ∫ ω, (1 * ito P F W j (Hs s X i j) T ω + (-1) * ito P F W j (Hs s Y i j) T ω) ^ 2 ∂P
        ≤ L ^ 2 * (T * a) := by
      rw [hiso]; exact hQ.trans (mul_le_mul_of_nonneg_left hIa (sq_nonneg L))
    have : ((∫ ω, (1 * ito P F W j (Hs s X i j) T ω + (-1) * ito P F W j (Hs s Y i j) T ω) ^ 2 ∂P)
        / c' + c') ≤ (L ^ 2 * (T * a)) / c' + c' := by gcongr
    linarith
  · have hgm : Measurable (fun p : ℝ × Ω => ∑ i, |Hb b X i p.1.toNNReal p.2 -
        Hb b Y i p.1.toNNReal p.2|) :=
      Finset.measurable_sum _ fun i _ => ((h.progDb hX hY i).measurable_uncurry h.Fle).abs
    have hZ' : ∀ u : ℝ, Integrable (fun ω => ‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2 / c' + c') P :=
      fun u => ((hZ u).div_const c').add (integrable_const c')
    have hEZ : ∀ u : ℝ, ∫ ω, (‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2 / c' + c') ∂P =
        (∫ ω, ‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2 ∂P) / c' + c' := fun u => by
      rw [integral_add ((hZ u).div_const c') (integrable_const c'), integral_div, integral_const,
        probReal_univ, one_smul]
    have hφ' : IntervalIntegrable (fun u : ℝ => ∫ ω, (‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2 / c' + c') ∂P)
        volume 0 T := by
      simp_rw [hEZ]; exact (hφ.div_const c').add intervalIntegrable_const
    have hG := swap_le (P := P) hgm (C := ∑ i : Fin d, 2 * K0) (fun p => by
        rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
        exact Finset.sum_le_sum fun i _ => h.bddDb i _ _)
      hZ' (K := d * L / 2) (fun u ω => by
        simp only
        have e1 : ∀ i, |Hb b X i u.toNNReal ω - Hb b Y i u.toNNReal ω| ≤
            L * ((‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2 / c' + c') / 2) := fun i => by
          have : Hb b X i u.toNNReal ω - Hb b Y i u.toNNReal ω =
              (b (u.toNNReal, X u.toNNReal ω) - b (u.toNNReal, Y u.toNNReal ω)) i := by
            simp [Hb]
          rw [this]
          refine (abs_coord_le _ i).trans ((h.bL _ _ _).trans ?_)
          refine mul_le_mul_of_nonneg_left ?_ h.hL0
          have := norm_le_sq_div ‖X u.toNNReal ω - Y u.toNNReal ω‖ c' hc'
          rwa [abs_of_nonneg (norm_nonneg _)] at this
        calc ∑ i, |Hb b X i u.toNNReal ω - Hb b Y i u.toNNReal ω|
            ≤ ∑ i : Fin d, L * ((‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2 / c' + c') / 2) :=
              Finset.sum_le_sum fun i _ => e1 i
          _ = d * L / 2 * (‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2 / c' + c') := by
              simp; ring) hT hφ'
    refine hG.trans (mul_le_mul_of_nonneg_left ?_ (by have := h.hL0; positivity))
    simp_rw [hEZ]
    have := intervalIntegral.integral_mono_on hT (hφ.div_const c' |>.add intervalIntegrable_const)
      (intervalIntegrable_const (c := a / c' + c'))
      (fun u hu => by have := ha u hu.1 hu.2; gcongr)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
    linarith [show (T : ℝ) * (a / c' + c') = T * a / c' + T * c' by ring]

theorem PicHyp.ae_geom (T : ℕ) : ∀ᵐ ω ∂P, ∃ K, ∀ k ≥ K, ∀ t ≤ (T : ℝ≥0),
    dist (pic P F W ξ s b (k + 2) t ω) (pic P F W ξ s b (k + 1) t ω) ≤ (1 / 2 : ℝ) ^ k := by
  set TT : ℝ := ((T : ℝ≥0) : ℝ) with hTT
  have hT : 0 ≤ TT := NNReal.coe_nonneg _
  set A : ℝ := 4 * G0 d K0 TT
  have hA : 0 ≤ A := by have := G0_nonneg (d := d) (K0 := K0) hT; positivity
  set C : ℝ := (d + 1) * L ^ 2 * (1 + TT)
  have hC : 0 ≤ C := by positivity
  set E : ℕ → Set Ω := fun k => {ω | ∃ t ≤ (T : ℝ≥0), (1 / 2 : ℝ) ^ k <
    ‖step P F W ξ s b (pic P F W ξ s b (k + 1)) t ω - step P F W ξ s b (pic P F W ξ s b k) t ω‖}
  set α : ℝ := ((d : ℝ) ^ 2 + 1) * A * ((d : ℝ) * d * L ^ 2 * TT / 2 + d * L / 2 * TT)
  set β : ℝ := ((d : ℝ) ^ 2 + 1) * ((d : ℝ) * d / 2 + d * L / 2 * TT)
  set r : ℕ → ℝ := fun k => α * (16 * C * TT) ^ k / (k.factorial : ℝ) + β * (1 / 4 : ℝ) ^ k
  have hL := h.hL0
  have hr0 : ∀ k, 0 ≤ r k := fun k => by positivity
  have hrs : Summable r :=
    ((Real.summable_pow_div_factorial (16 * C * TT)).mul_left α |>.congr fun k => by
      ring).add ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left β)
  have hPE : ∀ k, P (E k) ≤ ENNReal.ofReal (r k) := by
    intro k
    have hb := h.prob_step (h.pic_CA (k + 1)) (h.pic_CA k) (T : ℝ≥0)
      (δ := (1 / 2 : ℝ) ^ k) (c' := (1 / 8 : ℝ) ^ k) (a := A * (C * TT) ^ k / (k.factorial : ℝ))
      (by positivity) (by positivity) (fun u => (h.D_L2 k _).1)
      (fun u hu huT => by
        have := h.fD_bound k hu huT
        simp only [fD] at this
        refine this.trans (le_of_eq ?_)
        simp only [A, C]; ring)
    refine hb.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    set q : ℝ := (2 : ℝ) ^ k
    have hq : 0 < q := by positivity
    have h1 : (1 / 2 : ℝ) ^ k = 1 / q := by rw [one_div_pow]
    have h2 : (1 / 8 : ℝ) ^ k = 1 / q ^ 3 := by
      rw [one_div_pow, show (8:ℝ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
    have h3 : (1 / 4 : ℝ) ^ k = 1 / q ^ 2 := by
      rw [one_div_pow, show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
    have h4 : (16 * C * TT) ^ k = q ^ 4 * (C * TT) ^ k := by
      rw [show 16 * C * TT = 2 ^ 4 * (C * TT) by ring, mul_pow, ← pow_mul, ← pow_mul, mul_comm 4 k]
    simp only [r, h1, h2, h3, h4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      α, β]
    have hk : (0:ℝ) < k.factorial := by positivity
    field_simp
    ring
  have hsum : (∑' k, P (E k)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' k, ENNReal.ofReal (r k)) ?_ (ENNReal.tsum_le_tsum hPE)
    rw [← ENNReal.ofReal_tsum_of_nonneg hr0 hrs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hω
  refine ⟨K, fun k hk t ht => ?_⟩
  have := hK k hk
  simp only [E, Set.mem_setOf_eq, not_exists, not_and, not_lt] at this
  rw [dist_eq_norm]
  exact this t ht

/-- the Picard iterates converge a.s., locally uniformly, to a continuous adapted process. -/
theorem PicHyp.limit : ∃ X : ℝ≥0 → Ω → SDEState d, CA F X ∧
    ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => pic P F W ξ s b k t ω) atTop (𝓝 (X t ω)) := by
  classical
  have hall : ∀ᵐ ω ∂P, ∀ T : ℕ, ∃ K, ∀ k ≥ K, ∀ t ≤ (T : ℝ≥0),
      dist (pic P F W ξ s b (k + 2) t ω) (pic P F W ξ s b (k + 1) t ω) ≤ (1 / 2 : ℝ) ^ k :=
    ae_all_iff.2 fun T => h.ae_geom T
  set S : Set Ω := {ω | ¬ ∀ T : ℕ, ∃ K, ∀ k ≥ K, ∀ t ≤ (T : ℝ≥0),
      dist (pic P F W ξ s b (k + 2) t ω) (pic P F W ξ s b (k + 1) t ω) ≤ (1 / 2 : ℝ) ^ k}
  have hPS : P S = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hall] with ω hω
    simp only [S, Set.mem_setOf_eq, not_not]; exact hω
  set N : Set Ω := toMeasurable P S with hN
  have hNmeas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hPN : P N = 0 := by rw [hN, measure_toMeasurable]; exact hPS
  have hN0 : MeasurableSet[F 0] N := h.null N hNmeas hPN
  have hgood : ∀ ω, ω ∉ N →
      (∀ t, CauchySeq fun k => pic P F W ξ s b (k + 1) t ω) ∧
      Continuous (fun t => limUnder atTop fun k => pic P F W ξ s b (k + 1) t ω) := by
    intro ω hω
    have hωS : ω ∉ S := fun hh => hω (subset_toMeasurable _ _ hh)
    simp only [S, Set.mem_setOf_eq, not_not] at hωS
    have := geom_cauchy_limit' (F := fun k t => pic P F W ξ s b (k + 1) t ω)
      (fun k => (h.pic_CA (k + 1)).cont ω) hωS
    exact ⟨this.1, this.2.2⟩
  let X : ℝ≥0 → Ω → SDEState d := fun t ω =>
    if ω ∈ N then 0 else limUnder atTop fun k => pic P F W ξ s b (k + 1) t ω
  have hXlim : ∀ t ω, Tendsto (fun k => if ω ∈ N then 0 else pic P F W ξ s b (k + 1) t ω) atTop
      (𝓝 (X t ω)) := by
    intro t ω
    by_cases hω : ω ∈ N
    · simp only [X, hω, if_true]; exact tendsto_const_nhds
    · simp only [X, hω, if_false]; exact ((hgood ω hω).1 t).tendsto_limUnder
  refine ⟨X, ⟨fun ω => ?_, fun t => ?_⟩, ?_⟩
  · by_cases hω : ω ∈ N
    · simp only [X, hω, if_true]; exact continuous_const
    · simp only [X, hω, if_false]; exact (hgood ω hω).2
  · have hNt : MeasurableSet[F t] N := h.Fm bot_le N hN0
    have hpk : ∀ k, Measurable[F t] (pic P F W ξ s b (k + 1) t) := fun k => (h.pic_CA (k + 1)).adapted t
    letI := F t
    refine measurable_of_tendsto_metrizable (fun k => ?_) (tendsto_pi_nhds.2 (hXlim t))
    exact Measurable.ite hNt measurable_const (hpk k)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hPN] with ω hω t
    have := hXlim t ω
    simp only [hω, if_false] at this
    exact (tendsto_add_atTop_iff_nat 1).1 this

theorem PicHyp.fixed {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X)
    (hconv : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => pic P F W ξ s b k t ω) atTop (𝓝 (X t ω))) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = step P F W ξ s b X t ω := by
  refine ae_forall_of_cont hX.cont (h.step_CA hX).cont fun t => ?_
  set Y := pic P F W ξ s b
  have hY := h.pic_CA
  have hsq : ∀ x : ℝ, |x| ≤ 2 * K0 → x ^ 2 ≤ (2 * K0) ^ 2 := fun x hx => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hconv' : ∀ᵐ ω ∂P, ∀ u : ℝ, Tendsto (fun k => ‖Y k u.toNNReal ω - X u.toNNReal ω‖ ^ 2)
      atTop (𝓝 0) := by
    filter_upwards [hconv] with ω hω u
    have := ((tendsto_iff_norm_sub_tendsto_zero.1 (hω u.toNNReal)).pow 2)
    simpa using this
  have hQ := dct2 (P := P) (g := fun k p => ∑ i, ∑ j, (1 * Hs s (Y k) i j p.1.toNNReal p.2 +
      (-1) * Hs s X i j p.1.toNNReal p.2) ^ 2)
    (fun k => Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      ((h.progD (hY k) hX i j).measurable_uncurry h.Fle).pow_const 2)
    (C := ∑ i : Fin d, ∑ j : Fin d, (2 * K0) ^ 2) (fun k p => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsq _ (h.bddD i j _ _))
    (by
      filter_upwards [hconv'] with ω hω u
      refine squeeze_zero (fun k => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        sq_nonneg _) (fun k => ?_) (by simpa using (hω u).const_mul (L ^ 2))
      rw [h.sumQ_eq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h.sL _ _ _) 2) (NNReal.coe_nonneg t)
  have hG := dct2 (P := P) (g := fun k p => ∑ i, (Hb b (Y k) i p.1.toNNReal p.2 -
      Hb b X i p.1.toNNReal p.2) ^ 2)
    (fun k => Finset.measurable_sum _ fun i _ =>
      ((h.progDb (hY k) hX i).measurable_uncurry h.Fle).pow_const 2)
    (C := ∑ i : Fin d, (2 * K0) ^ 2) (fun k p => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact Finset.sum_le_sum fun i _ => hsq _ (h.bddDb i _ _))
    (by
      filter_upwards [hconv'] with ω hω u
      refine squeeze_zero (fun k => Finset.sum_nonneg fun i _ => sq_nonneg _) (fun k => ?_)
        (by simpa using (hω u).const_mul (L ^ 2))
      rw [h.sumG_eq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h.bL _ _ _) 2) (NNReal.coe_nonneg t)
  have hL2 : Tendsto (fun k => ∫ ω, ‖step P F W ξ s b (Y k) t ω - step P F W ξ s b X t ω‖ ^ 2 ∂P)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun k => integral_nonneg fun ω => sq_nonneg _)
      (fun k => (h.rep1_L2 (hY k) hX t).2.2) ?_
    have := (hQ.add (hG.const_mul (t : ℝ))).const_mul ((d : ℝ) + 1)
    simpa using this
  have hmeas : TendstoInMeasure P (fun k ω => ‖step P F W ξ s b (Y k) t ω - step P F W ξ s b X t ω‖)
      atTop (fun _ => 0) :=
    tendstoInMeasure_of_sq (fun k => by simpa using (h.rep1_L2 (hY k) hX t).2.1)
      (by simpa using hL2)
  obtain ⟨ns, hns, hns'⟩ := hmeas.exists_seq_tendsto_ae
  filter_upwards [hconv, hns'] with ω hω hω'
  have h1 : Tendsto (fun i => Y (ns i + 1) t ω) atTop (𝓝 (X t ω)) :=
    (hω t).comp (tendsto_add_atTop_nat 1 |>.comp hns.tendsto_atTop)
  have h2 : Tendsto (fun i => Y (ns i + 1) t ω) atTop (𝓝 (step P F W ξ s b X t ω)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 hω'
  exact tendsto_nhds_unique h1 h2

end PicLim

end SXI
-- ===== L =====

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false

namespace SXI
open EthierKurtz

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

/-- the event that the path stayed in the closed ball of radius `R` up to time `u`. -/
def runA (X : ℝ≥0 → Ω → SDEState d) (R : ℝ) (u : ℝ≥0) : Set Ω := {ω | ∀ v ≤ u, ‖X v ω‖ ≤ R}

/-- its indicator, as a process. -/
noncomputable def th (X : ℝ≥0 → Ω → SDEState d) (R : ℝ) : ℝ≥0 → Ω → ℝ :=
  fun u ω => ind (runA X R u) ω

theorem runA_anti {X : ℝ≥0 → Ω → SDEState d} {R : ℝ} {u u' : ℝ≥0} (h : u ≤ u') :
    runA X R u' ⊆ runA X R u := fun _ hω v hv => hω v (hv.trans h)

theorem runA_eq {X : ℝ≥0 → Ω → SDEState d} (hc : ∀ ω, Continuous fun t => X t ω) {R : ℝ}
    {S : Set ℝ≥0} (hS : Dense S) (u : ℝ≥0) :
    runA X R u = {ω | ‖X u ω‖ ≤ R} ∩ ⋂ q ∈ S, {ω | q ≤ u → ‖X q ω‖ ≤ R} := by
  ext ω
  simp only [runA, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · intro h; exact ⟨h u le_rfl, fun q _ hq => h q hq⟩
  · rintro ⟨hu, hq⟩ v hv
    rcases eq_or_lt_of_le hv with rfl | hvu
    · exact hu
    · have hC : IsClosed {w : ℝ≥0 | ‖X w ω‖ ≤ R} :=
        isClosed_le (continuous_norm.comp (hc ω)) continuous_const
      have h1 : Set.Ioo v u ∩ S ⊆ {w : ℝ≥0 | ‖X w ω‖ ≤ R} := fun w hw =>
        hq w hw.2 hw.1.2.le
      have h2 : closure (Set.Ioo v u) ⊆ {w : ℝ≥0 | ‖X w ω‖ ≤ R} :=
        closure_minimal ((hS.open_subset_closure_inter isOpen_Ioo).trans
          (closure_minimal h1 hC)) hC
      rw [closure_Ioo hvu.ne] at h2
      exact h2 ⟨le_rfl, hvu.le⟩

theorem runA_meas {F : ℝ≥0 → MeasurableSpace Ω} (hFm : Monotone F) {X : ℝ≥0 → Ω → SDEState d}
    (hX : CA F X) (R : ℝ) (u : ℝ≥0) : MeasurableSet[F u] (runA X R u) := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  rw [runA_eq hX.cont hSd u]
  have hXu : Measurable[F u] (X u) := hX.adapted u
  have hXq : ∀ q ≤ u, Measurable[F u] (X q) := fun q hq => (hX.adapted q).mono (hFm hq) le_rfl
  letI := F u
  refine (measurableSet_le hXu.norm measurable_const).inter (MeasurableSet.biInter hSc fun q _ => ?_)
  by_cases hq : q ≤ u
  · simp only [hq, true_implies]
    exact measurableSet_le (hXq q hq).norm measurable_const
  · simp only [hq, false_implies, Set.setOf_true, MeasurableSet.univ]

theorem th_prog {F : ℝ≥0 → MeasurableSpace Ω} (hFm : Monotone F) {X : ℝ≥0 → Ω → SDEState d}
    (hX : CA F X) (R : ℝ) : IsProg F (th X R) := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  intro t
  have hN : IsProg F (fun u ω => ‖X u ω‖) :=
    isProg_comp (g := fun z : ℝ≥0 × SDEState d => ‖z.2‖) hFm hX.cont hX.adapted
      (measurable_snd.norm)
  have hNt := hN t
  have hXq : ∀ q ≤ t, Measurable[F t] (X q) := fun q hq => (hX.adapted q).mono (hFm hq) le_rfl
  letI := F t
  have hm : Measurable (fun p : ℝ × Ω => min p.1.toNNReal t) :=
    (measurable_real_toNNReal.comp measurable_fst).min measurable_const
  set B : Set (ℝ × Ω) := {p | ‖X (min p.1.toNNReal t) p.2‖ ≤ R} ∩
    ⋂ q ∈ S, {p | min p.1.toNNReal t < q ∨ (q ≤ t ∧ ‖X q p.2‖ ≤ R)} with hB
  have hBm : MeasurableSet B := by
    refine (measurableSet_le hNt measurable_const).inter (MeasurableSet.biInter hSc fun q _ => ?_)
    refine (measurableSet_lt hm measurable_const).union ?_
    by_cases hq : q ≤ t
    · simp only [hq, true_and]
      exact measurableSet_le ((hXq q hq).norm.comp measurable_snd) measurable_const
    · simp only [hq, false_and]; exact MeasurableSet.empty
  have heq : (fun p : ℝ × Ω => th X R (min p.1.toNNReal t) p.2) = B.indicator (fun _ => (1:ℝ)) := by
    funext p
    have hiff : p.2 ∈ runA X R (min p.1.toNNReal t) ↔ p ∈ B := by
      rw [runA_eq hX.cont hSd]
      simp only [hB, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter]
      refine and_congr Iff.rfl (forall_congr' fun q => forall_congr' fun _ => ?_)
      constructor
      · intro h
        by_cases hq : q ≤ min p.1.toNNReal t
        · exact Or.inr ⟨hq.trans (min_le_right _ _), h hq⟩
        · exact Or.inl (not_le.1 hq)
      · rintro (h | ⟨_, h⟩) hq
        · exact absurd hq (not_le.2 h)
        · exact h
    by_cases hp : p ∈ B
    · simp [th, ind, Set.indicator, hp, hiff.2 hp]
    · simp [th, ind, Set.indicator, hp, (not_congr hiff).2 hp]
  rw [heq]
  exact measurable_const.indicator hBm

theorem th_nonneg (X : ℝ≥0 → Ω → SDEState d) (R : ℝ) (u : ℝ≥0) (ω : Ω) : 0 ≤ th X R u ω :=
  ind_nonneg _ _

theorem th_le_one (X : ℝ≥0 → Ω → SDEState d) (R : ℝ) (u : ℝ≥0) (ω : Ω) : th X R u ω ≤ 1 :=
  ind_le_one _ _

theorem abs_th_le (X : ℝ≥0 → Ω → SDEState d) (R : ℝ) (u : ℝ≥0) (ω : Ω) : |th X R u ω| ≤ 1 :=
  abs_ind_le _ _

end SXI
-- ===== M =====

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false

namespace SXI
open EthierKurtz

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

theorem IsProg.mul {F : ℝ≥0 → MeasurableSpace Ω} {H₁ H₂ : ℝ≥0 → Ω → ℝ} (h₁ : IsProg F H₁)
    (h₂ : IsProg F H₂) : IsProg F (fun u ω => H₁ u ω * H₂ u ω) := fun t => (h₁ t).mul (h₂ t)

/-- localized diffusion integrand `θ_u σ(u, X_u)_{ij}`. -/
noncomputable def Hθ (s : ℝ≥0 × SDEState d → SDEDiffusion d) (X : ℝ≥0 → Ω → SDEState d) (R : ℝ)
    (i j : Fin d) : ℝ≥0 → Ω → ℝ := fun u ω => th X R u ω * Hs s X i j u ω

/-- localized drift integrand `θ_u b(u, X_u)_i`. -/
noncomputable def Gθ (b : ℝ≥0 × SDEState d → SDEState d) (X : ℝ≥0 → Ω → SDEState d) (R : ℝ)
    (i : Fin d) : ℝ≥0 → Ω → ℝ := fun u ω => th X R u ω * Hb b X i u ω

/-- the process stopped (in its integrands) at the exit time of the ball of radius `R`:
`Z_t = ξ + ∫_0^t θ σ(X) dW + ∫_0^t θ b(X) du`. -/
noncomputable def Zp (P : Measure Ω) (F : ℝ≥0 → MeasurableSpace Ω) (W : ℝ≥0 → Ω → SDEState d)
    (ξ : Ω → SDEState d) (s : ℝ≥0 × SDEState d → SDEDiffusion d)
    (b : ℝ≥0 × SDEState d → SDEState d) (X : ℝ≥0 → Ω → SDEState d) (R : ℝ) :
    ℝ≥0 → Ω → SDEState d := fun t ω =>
  WithLp.toLp 2 (fun i => ξ ω i + ∑ j, ito P F W j (Hθ s X R i j) t ω +
    ∫ u in (0:ℝ)..t, Gθ b X R i u.toNNReal ω)

/-- the growth constant in the non-explosion estimate. -/
noncomputable def Γd (d : ℕ) (K T E : ℝ) : ℝ := (1 + 2 * E) * Real.exp ((2 * d + 2) * K * T)

section Loc

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → MeasurableSpace Ω}
  {W : ℝ≥0 → Ω → SDEState d} {ξ : Ω → SDEState d}
  {s : ℝ≥0 × SDEState d → SDEDiffusion d} {b : ℝ≥0 × SDEState d → SDEState d} {K0 L : ℝ}

variable (h : PicHyp P F W ξ s b K0 L)
include h

theorem PicHyp.Hθ_prog {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (R : ℝ) (i j : Fin d) :
    IsProg F (Hθ s X R i j) := (th_prog h.Fm hX R).mul (Hs_prog h.Fm hX h.sm i j)

theorem PicHyp.Gθ_prog {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (R : ℝ) (i : Fin d) :
    IsProg F (Gθ b X R i) := (th_prog h.Fm hX R).mul (Hb_prog h.Fm hX h.bm i)

theorem PicHyp.Hθ_bdd (X : ℝ≥0 → Ω → SDEState d) (R : ℝ) (i j : Fin d) (u : ℝ≥0) (ω : Ω) :
    |Hθ s X R i j u ω| ≤ K0 := by
  unfold Hθ
  rw [abs_mul]
  have := Hs_bdd (X := X) h.sC i j u ω
  have h1 := abs_th_le X R u ω
  nlinarith [abs_nonneg (th X R u ω), abs_nonneg (Hs s X i j u ω)]

theorem PicHyp.Gθ_bdd (X : ℝ≥0 → Ω → SDEState d) (R : ℝ) (i : Fin d) (u : ℝ≥0) (ω : Ω) :
    |Gθ b X R i u ω| ≤ K0 := by
  unfold Gθ
  rw [abs_mul]
  have := Hb_bdd (X := X) h.bC i u ω
  have h1 := abs_th_le X R u ω
  nlinarith [abs_nonneg (th X R u ω), abs_nonneg (Hb b X i u ω)]

theorem PicHyp.itoθ {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (R : ℝ) (i j : Fin d) :
    IsIto P F (Wc W j) (Hθ s X R i j) (ito P F W j (Hθ s X R i j)) :=
  ito_spec h.W h.null (h.Hθ_prog hX R i j) h.hK0 (h.Hθ_bdd X R i j)

theorem PicHyp.Zp_CA {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (R : ℝ) :
    CA F (Zp P F W ξ s b X R) := by
  refine ⟨fun ω => ?_, fun t => ?_⟩
  · refine continuous_vec fun i => ?_
    refine (continuous_const.add (continuous_finsetSum _ fun j _ => (h.itoθ hX R i j).cont ω)).add ?_
    exact continuous_primitive_nnreal ((h.Gθ_prog hX R i).measurable_path h.Fle ω)
      (fun u => h.Gθ_bdd X R i _ ω)
  · refine measurable_vec fun i => ?_
    refine ((measurable_coord (h.ξm.mono (h.Fm bot_le) le_rfl) i).add
      (Finset.measurable_sum _ fun j _ => (h.itoθ hX R i j).adapted t)).add ?_
    exact (h.Gθ_prog hX R i).adapted_integral t

/-- coordinates of `Z_t - ξ`. -/
theorem PicHyp.Zp_rep (X : ℝ≥0 → Ω → SDEState d) (R : ℝ) (t : ℝ≥0) (ω : Ω) (i : Fin d) :
    (Zp P F W ξ s b X R t ω - ξ ω) i =
      ∑ j, ito P F W j (Hθ s X R i j) t ω + ∫ u in (0:ℝ)..t, Gθ b X R i u.toNNReal ω := by
  simp only [Zp, PiLp.sub_apply]
  ring

/-- **`Z = X` before the exit time**: on `runA X R t`, `Z_t = X_t` a.s. -/
theorem PicHyp.Zp_eq {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X)
    (hXf : ∀ᵐ ω ∂P, ∀ t, X t ω = step P F W ξ s b X t ω) (R : ℝ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ω ∈ runA X R t → Zp P F W ξ s b X R t ω = X t ω := by
  have hA : MeasurableSet (runA X R t) := h.Fle t _ (runA_meas h.Fm hX R t)
  have hloc : ∀ i j, ∀ᵐ ω ∂P, ω ∈ runA X R t →
      ito P F W j (Hθ s X R i j) t ω = ito P F W j (Hs s X i j) t ω := fun i j =>
    (h.itoθ hX R i j).local (h.W j) (h.itoS hX i j) (h.Hθ_prog hX R i j) (Hs_prog h.Fm hX h.sm i j)
      h.hK0 h.hK0 (h.Hθ_bdd X R i j) (Hs_bdd h.sC i j) hA fun ω hω u hu => by
        simp only [Hθ, th, ind_mem (runA_anti hu hω), one_mul]
  have hloc' : ∀ᵐ ω ∂P, ∀ i j, ω ∈ runA X R t →
      ito P F W j (Hθ s X R i j) t ω = ito P F W j (Hs s X i j) t ω := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact hloc i
  filter_upwards [hloc', hXf] with ω hω hXω hωA
  rw [hXω t]
  ext i
  simp only [Zp, step]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun j _ => hω i j hωA
  · refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hu
    have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
    simp only [Gθ, th, ind_mem (runA_anti hut hωA), one_mul]

end Loc

end SXI
-- ===== U =====

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false

namespace SXI
open EthierKurtz

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

section U

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → MeasurableSpace Ω}
  {W : ℝ≥0 → Ω → SDEState d} {ξ : Ω → SDEState d}

/-- localized diffusion difference. -/
noncomputable def U_Q (s₂ : ℝ≥0 × SDEState d → SDEDiffusion d) (X Y : ℝ≥0 → Ω → SDEState d)
    (R : ℝ) (i j : Fin d) : ℝ≥0 → Ω → ℝ :=
  fun u ω => th X R u ω * (1 * Hs s₂ X i j u ω + (-1) * Hs s₂ Y i j u ω)

/-- localized drift difference. -/
noncomputable def U_G (b₂ : ℝ≥0 × SDEState d → SDEState d) (X Y : ℝ≥0 → Ω → SDEState d)
    (R : ℝ) (i : Fin d) : ℝ≥0 → Ω → ℝ :=
  fun u ω => th X R u ω * (Hb b₂ X i u ω - Hb b₂ Y i u ω)

/-- the localized difference process. -/
noncomputable def U_v (P : Measure Ω) (F : ℝ≥0 → MeasurableSpace Ω) (W : ℝ≥0 → Ω → SDEState d)
    (s₂ : ℝ≥0 × SDEState d → SDEDiffusion d) (b₂ : ℝ≥0 × SDEState d → SDEState d)
    (X Y : ℝ≥0 → Ω → SDEState d) (R : ℝ) : ℝ≥0 → Ω → SDEState d := fun t ω =>
  WithLp.toLp 2 (fun i => ∑ j, ito P F W j (U_Q s₂ X Y R i j) t ω +
    ∫ u in (0:ℝ)..t, U_G b₂ X Y R i u.toNNReal ω)

theorem U_int {s₁ s₂ : ℝ≥0 × SDEState d → SDEDiffusion d}
    {b₁ b₂ : ℝ≥0 × SDEState d → SDEState d} {K1 L1 K2 L2 : ℝ}
    (h₁ : PicHyp P F W ξ s₁ b₁ K1 L1) (h₂ : PicHyp P F W ξ s₂ b₂ K2 L2)
    {X Y : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (hY : CA F Y)
    (hXf : ∀ᵐ ω ∂P, ∀ t, X t ω = step P F W ξ s₁ b₁ X t ω)
    (hYf : ∀ᵐ ω ∂P, ∀ t, Y t ω = step P F W ξ s₂ b₂ Y t ω) (t : ℝ≥0) :
    Integrable (fun ω => ‖X t ω - Y t ω‖ ^ 2) P ∧
    ∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂P ≤ 2 * (G0 d K1 t + G0 d K2 t) := by
  obtain ⟨-, ia, ba⟩ := h₁.rep0_L2 hX t
  obtain ⟨-, ib, bb⟩ := h₂.rep0_L2 hY t
  have hle : ∀ᵐ ω ∂P, ‖X t ω - Y t ω‖ ^ 2 ≤
      2 * ‖step P F W ξ s₁ b₁ X t ω - ξ ω‖ ^ 2 + 2 * ‖step P F W ξ s₂ b₂ Y t ω - ξ ω‖ ^ 2 := by
    filter_upwards [hXf, hYf] with ω hXω hYω
    rw [hXω t, hYω t]
    have e : step P F W ξ s₁ b₁ X t ω - step P F W ξ s₂ b₂ Y t ω =
        (step P F W ξ s₁ b₁ X t ω - ξ ω) - (step P F W ξ s₂ b₂ Y t ω - ξ ω) := by abel
    rw [e]
    have := norm_sub_le (step P F W ξ s₁ b₁ X t ω - ξ ω) (step P F W ξ s₂ b₂ Y t ω - ξ ω)
    have h0 := norm_nonneg ((step P F W ξ s₁ b₁ X t ω - ξ ω) - (step P F W ξ s₂ b₂ Y t ω - ξ ω))
    nlinarith [sq_nonneg (‖step P F W ξ s₁ b₁ X t ω - ξ ω‖ - ‖step P F W ξ s₂ b₂ Y t ω - ξ ω‖)]
  have hm : Measurable (fun ω => ‖X t ω - Y t ω‖ ^ 2) :=
    ((h₁.measurable_of_CA hX t).sub (h₂.measurable_of_CA hY t)).norm.pow_const 2
  have iS := (ia.const_mul 2).add (ib.const_mul 2)
  have iD : Integrable (fun ω => ‖X t ω - Y t ω‖ ^ 2) P :=
    iS.mono' hm.aestronglyMeasurable (by
      filter_upwards [hle] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω)
  refine ⟨iD, (integral_mono_ae iD iS hle).trans ?_⟩
  show ∫ ω, (2 * ‖step P F W ξ s₁ b₁ X t ω - ξ ω‖ ^ 2 +
    2 * ‖step P F W ξ s₂ b₂ Y t ω - ξ ω‖ ^ 2) ∂P ≤ _
  rw [integral_add (ia.const_mul 2) (ib.const_mul 2), integral_const_mul, integral_const_mul]
  have e1 : G0 d K1 t = (d + 1) * (d * d * K1 ^ 2 * t + t * (d * K1 ^ 2 * t)) := rfl
  have e2 : G0 d K2 t = (d + 1) * (d * d * K2 ^ 2 * t + t * (d * K2 ^ 2 * t)) := rfl
  rw [e1, e2]
  linarith

theorem U_Q_prog {s₂ : ℝ≥0 × SDEState d → SDEDiffusion d} {b₂ : ℝ≥0 × SDEState d → SDEState d}
    {K2 L2 : ℝ} (h₂ : PicHyp P F W ξ s₂ b₂ K2 L2) {X Y : ℝ≥0 → Ω → SDEState d}
    (hX : CA F X) (hY : CA F Y) (R : ℝ) (i j : Fin d) : IsProg F (U_Q s₂ X Y R i j) :=
  (th_prog h₂.Fm hX R).mul (h₂.progD hX hY i j)

theorem U_G_prog {s₂ : ℝ≥0 × SDEState d → SDEDiffusion d} {b₂ : ℝ≥0 × SDEState d → SDEState d}
    {K2 L2 : ℝ} (h₂ : PicHyp P F W ξ s₂ b₂ K2 L2) {X Y : ℝ≥0 → Ω → SDEState d}
    (hX : CA F X) (hY : CA F Y) (R : ℝ) (i : Fin d) : IsProg F (U_G b₂ X Y R i) :=
  (th_prog h₂.Fm hX R).mul (h₂.progDb hX hY i)

theorem U_Q_bdd {s₂ : ℝ≥0 × SDEState d → SDEDiffusion d} {b₂ : ℝ≥0 × SDEState d → SDEState d}
    {K2 L2 : ℝ} (h₂ : PicHyp P F W ξ s₂ b₂ K2 L2) (X Y : ℝ≥0 → Ω → SDEState d) (R : ℝ)
    (i j : Fin d) (u : ℝ≥0) (ω : Ω) : |U_Q s₂ X Y R i j u ω| ≤ 2 * K2 := by
  unfold U_Q
  rw [abs_mul]
  have := h₂.bddD (X := X) (Y := Y) i j u ω
  have h1 := abs_th_le X R u ω
  nlinarith [abs_nonneg (th X R u ω), abs_nonneg (1 * Hs s₂ X i j u ω + (-1) * Hs s₂ Y i j u ω)]

theorem U_G_bdd {s₂ : ℝ≥0 × SDEState d → SDEDiffusion d} {b₂ : ℝ≥0 × SDEState d → SDEState d}
    {K2 L2 : ℝ} (h₂ : PicHyp P F W ξ s₂ b₂ K2 L2) (X Y : ℝ≥0 → Ω → SDEState d) (R : ℝ)
    (i : Fin d) (u : ℝ≥0) (ω : Ω) : |U_G b₂ X Y R i u ω| ≤ 2 * K2 := by
  unfold U_G
  rw [abs_mul]
  have := h₂.bddDb (X := X) (Y := Y) i u ω
  have h1 := abs_th_le X R u ω
  nlinarith [abs_nonneg (th X R u ω), abs_nonneg (Hb b₂ X i u ω - Hb b₂ Y i u ω)]

theorem U_eq {s₁ s₂ : ℝ≥0 × SDEState d → SDEDiffusion d}
    {b₁ b₂ : ℝ≥0 × SDEState d → SDEState d} {K1 L1 K2 L2 : ℝ}
    (h₁ : PicHyp P F W ξ s₁ b₁ K1 L1) (h₂ : PicHyp P F W ξ s₂ b₂ K2 L2)
    {X Y : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (hY : CA F Y)
    (hXf : ∀ᵐ ω ∂P, ∀ t, X t ω = step P F W ξ s₁ b₁ X t ω)
    (hYf : ∀ᵐ ω ∂P, ∀ t, Y t ω = step P F W ξ s₂ b₂ Y t ω)
    {R : ℝ} {T : ℝ≥0}
    (hag : ∀ u ≤ T, ∀ x : SDEState d, ‖x‖ ≤ R → s₁ (u, x) = s₂ (u, x) ∧ b₁ (u, x) = b₂ (u, x))
    (t : ℝ≥0) (ht : t ≤ T) :
    ∀ᵐ ω ∂P, ω ∈ runA X R t → X t ω - Y t ω = U_v P F W s₂ b₂ X Y R t ω := by
  have hA : MeasurableSet (runA X R t) := h₁.Fle t _ (runA_meas h₁.Fm hX R t)
  have hloc : ∀ i j, ∀ᵐ ω ∂P, ω ∈ runA X R t →
      1 * ito P F W j (Hs s₁ X i j) t ω + (-1) * ito P F W j (Hs s₂ Y i j) t ω =
        ito P F W j (U_Q s₂ X Y R i j) t ω := by
    intro i j
    have hL := (h₁.itoS hX i j).lin (h₂.W j) (h₂.itoS hY i j) (Hs_prog h₁.Fm hX h₁.sm i j)
      (Hs_prog h₂.Fm hY h₂.sm i j) h₁.hK0 h₂.hK0 (Hs_bdd h₁.sC i j) (Hs_bdd h₂.sC i j) 1 (-1)
    have hQ := ito_spec (j := j) h₂.W h₂.null (U_Q_prog h₂ hX hY R i j)
      (by linarith [h₂.hK0] : (0:ℝ) ≤ 2 * K2) (U_Q_bdd h₂ X Y R i j)
    refine hL.local (h₂.W j) hQ ((Hs_prog h₁.Fm hX h₁.sm i j).lin (Hs_prog h₂.Fm hY h₂.sm i j) 1 (-1))
      (U_Q_prog h₂ hX hY R i j) (by linarith [h₁.hK0, h₂.hK0] : (0:ℝ) ≤ K1 + K2)
      (by linarith [h₂.hK0] : (0:ℝ) ≤ 2 * K2) (fun u ω => ?_) (U_Q_bdd h₂ X Y R i j) hA
      (fun ω hω u hu => ?_)
    · have h1 := Hs_bdd (X := X) h₁.sC i j u ω
      have h2 := Hs_bdd (X := Y) h₂.sC i j u ω
      calc |1 * Hs s₁ X i j u ω + (-1) * Hs s₂ Y i j u ω|
          ≤ |1 * Hs s₁ X i j u ω| + |(-1) * Hs s₂ Y i j u ω| := abs_add_le _ _
        _ ≤ K1 + K2 := by simp only [one_mul, neg_one_mul, abs_neg]; linarith
    · have hθ : th X R u ω = 1 := ind_mem (runA_anti hu hω)
      have hs := (hag u (hu.trans ht) (X u ω) (hω u hu)).1
      simp only [U_Q, hθ, one_mul, Hs, hs]
  have hloc' : ∀ᵐ ω ∂P, ∀ i j, ω ∈ runA X R t →
      1 * ito P F W j (Hs s₁ X i j) t ω + (-1) * ito P F W j (Hs s₂ Y i j) t ω =
        ito P F W j (U_Q s₂ X Y R i j) t ω := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact hloc i
  filter_upwards [hloc', hXf, hYf] with ω hω hXω hYω hωA
  rw [hXω t, hYω t]
  ext i
  have e1 : ∑ j, ito P F W j (U_Q s₂ X Y R i j) t ω =
      ∑ j, ito P F W j (Hs s₁ X i j) t ω - ∑ j, ito P F W j (Hs s₂ Y i j) t ω := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hω i j hωA]; ring
  have ii1 := intervalIntegrable_of_bdd ((Hb_prog h₁.Fm hX h₁.bm i).measurable_path h₁.Fle ω)
    (fun u => Hb_bdd h₁.bC i _ ω) 0 t
  have ii2 := intervalIntegrable_of_bdd ((Hb_prog h₂.Fm hY h₂.bm i).measurable_path h₂.Fle ω)
    (fun u => Hb_bdd h₂.bC i _ ω) 0 t
  have e2 : ∫ u in (0:ℝ)..t, U_G b₂ X Y R i u.toNNReal ω =
      (∫ u in (0:ℝ)..t, Hb b₁ X i u.toNNReal ω) - ∫ u in (0:ℝ)..t, Hb b₂ Y i u.toNNReal ω := by
    rw [← intervalIntegral.integral_sub ii1 ii2]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hu
    have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
    have hθ : th X R u.toNNReal ω = 1 := ind_mem (runA_anti hut hωA)
    have hb := (hag u.toNNReal (hut.trans ht) (X u.toNNReal ω) (hωA _ hut)).2
    simp only [U_G, hθ, one_mul, Hb, hb]
  simp only [step, U_v, PiLp.sub_apply]
  rw [e1, e2]
  ring

theorem U_rec {s₁ s₂ : ℝ≥0 × SDEState d → SDEDiffusion d}
    {b₁ b₂ : ℝ≥0 × SDEState d → SDEState d} {K1 L1 K2 L2 : ℝ}
    (h₁ : PicHyp P F W ξ s₁ b₁ K1 L1) (h₂ : PicHyp P F W ξ s₂ b₂ K2 L2)
    {X Y : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (hY : CA F Y)
    (hXf : ∀ᵐ ω ∂P, ∀ t, X t ω = step P F W ξ s₁ b₁ X t ω)
    (hYf : ∀ᵐ ω ∂P, ∀ t, Y t ω = step P F W ξ s₂ b₂ Y t ω)
    {R : ℝ} {T : ℝ≥0}
    (hag : ∀ u ≤ T, ∀ x : SDEState d, ‖x‖ ≤ R → s₁ (u, x) = s₂ (u, x) ∧ b₁ (u, x) = b₂ (u, x))
    (t : ℝ≥0) (ht : t ≤ T) :
    Integrable (fun ω => th X R t ω * ‖X t ω - Y t ω‖ ^ 2) P ∧
    ∫ ω, th X R t ω * ‖X t ω - Y t ω‖ ^ 2 ∂P ≤ (d + 1) * L2 ^ 2 * (1 + t) *
      ∫ u in (0:ℝ)..t, (∫ ω, th X R u.toNNReal ω * ‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2 ∂P) := by
  have ht0 := NNReal.coe_nonneg t
  have hθm : ∀ u, Measurable (th X R u) := fun u =>
    measurable_ind (h₁.Fle u _ (runA_meas h₁.Fm hX R u))
  have hZ : ∀ u : ℝ≥0, Integrable (fun ω => th X R u ω * ‖X u ω - Y u ω‖ ^ 2) P := fun u =>
    (U_int h₁ h₂ hX hY hXf hYf u).1.mono'
      ((hθm u).mul (((h₁.measurable_of_CA hX u).sub (h₂.measurable_of_CA hY u)).norm.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖X u ω - Y u ω‖)]
        have := abs_th_le X R u ω
        exact mul_le_of_le_one_left (sq_nonneg _) this)
  have hgm : Measurable (fun p : ℝ × Ω =>
      th X R p.1.toNNReal p.2 * ‖X p.1.toNNReal p.2 - Y p.1.toNNReal p.2‖ ^ 2) :=
    ((th_prog h₁.Fm hX R).measurable_uncurry h₁.Fle).mul
      (((measurable_uncurry_CA hX.cont (h₁.measurable_of_CA hX)).sub
        (measurable_uncurry_CA hY.cont (h₂.measurable_of_CA hY))).norm.pow_const 2)
  have hfm := measurable_integral_right (P := P) hgm
  have hf_le : ∀ u : ℝ, 0 ≤ u → u ≤ t →
      |∫ ω, th X R u.toNNReal ω * ‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2 ∂P| ≤
        2 * (G0 d K1 t + G0 d K2 t) := by
    intro u hu hut
    rw [abs_of_nonneg (integral_nonneg fun ω => mul_nonneg (th_nonneg _ _ _ _) (sq_nonneg _))]
    have hu' : (u.toNNReal : ℝ) ≤ t := by rw [Real.coe_toNNReal _ hu]; exact hut
    refine (integral_mono (hZ _) (U_int h₁ h₂ hX hY hXf hYf u.toNNReal).1 fun ω =>
      mul_le_of_le_one_left (sq_nonneg _) (th_le_one _ _ _ _)).trans
      ((U_int h₁ h₂ hX hY hXf hYf u.toNNReal).2.trans ?_)
    have := G0_mono (d := d) (K0 := K1) (NNReal.coe_nonneg _) hu'
    have := G0_mono (d := d) (K0 := K2) (NNReal.coe_nonneg _) hu'
    linarith
  have hφ := iI_of_bdd_on hfm ht0 hf_le
  set I := ∫ u in (0:ℝ)..t, (∫ ω, th X R u.toNNReal ω * ‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2 ∂P)
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg ht0 fun u _ =>
    integral_nonneg fun ω => mul_nonneg (th_nonneg _ _ _ _) (sq_nonneg _)
  have hK2 : (0:ℝ) ≤ 2 * K2 := by linarith [h₂.hK0]
  obtain ⟨-, iv, bv⟩ := rep_L2 (v := U_v P F W s₂ b₂ X Y R) h₂.Fle h₂.W hK2
    (fun i j => U_Q_prog h₂ hX hY R i j) (fun i j => U_Q_bdd h₂ X Y R i j)
    (fun i j => ito_spec (j := j) h₂.W h₂.null (U_Q_prog h₂ hX hY R i j) hK2 (U_Q_bdd h₂ X Y R i j))
    (fun i => U_G_prog h₂ hX hY R i) (fun i => U_G_bdd h₂ X Y R i) (fun t ω i => rfl) t
  have hle : ∀ᵐ ω ∂P, th X R t ω * ‖X t ω - Y t ω‖ ^ 2 ≤ ‖U_v P F W s₂ b₂ X Y R t ω‖ ^ 2 := by
    filter_upwards [U_eq h₁ h₂ hX hY hXf hYf hag t ht] with ω hω
    by_cases hA : ω ∈ runA X R t
    · rw [show th X R t ω = 1 from ind_mem hA, one_mul, hω hA]
    · rw [show th X R t ω = 0 from ind_not_mem hA, zero_mul]; exact sq_nonneg _
  refine ⟨hZ t, (integral_mono_ae (hZ t) iv hle).trans (bv.trans ?_)⟩
  have hsq : ∀ x : ℝ, |x| ≤ 2 * K2 → x ^ 2 ≤ (2 * K2) ^ 2 := fun x hx => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hZ' : ∀ u : ℝ, Integrable (fun ω => th X R u.toNNReal ω *
      ‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2) P := fun u => hZ _
  have hθsq : ∀ u ω, th X R u ω ^ 2 = th X R u ω := fun u ω => ind_sq _ _
  have hQ := swap_le (P := P) (g := fun p : ℝ × Ω => ∑ i, ∑ j, U_Q s₂ X Y R i j p.1.toNNReal p.2 ^ 2)
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      ((U_Q_prog h₂ hX hY R i j).measurable_uncurry h₂.Fle).pow_const 2)
    (C := ∑ i : Fin d, ∑ j : Fin d, (2 * K2) ^ 2) (fun p => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsq _ (U_Q_bdd h₂ X Y R i j _ _))
    hZ' (K := L2 ^ 2) (fun u ω => by
      have e : ∑ i, ∑ j, U_Q s₂ X Y R i j u.toNNReal ω ^ 2 =
          th X R u.toNNReal ω ^ 2 * ∑ i, ∑ j, (1 * Hs s₂ X i j u.toNNReal ω +
            (-1) * Hs s₂ Y i j u.toNNReal ω) ^ 2 := by
        simp only [U_Q, mul_pow, Finset.mul_sum]
      simp only
      rw [e, h₂.sumQ_eq, hθsq]
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h₂.sL u.toNNReal
        (X u.toNNReal ω) (Y u.toNNReal ω)) 2) (th_nonneg X R u.toNNReal ω)
      rw [mul_pow] at this
      linarith) ht0 hφ
  have hG := swap_le (P := P) (g := fun p : ℝ × Ω => ∑ i, U_G b₂ X Y R i p.1.toNNReal p.2 ^ 2)
    (Finset.measurable_sum _ fun i _ =>
      ((U_G_prog h₂ hX hY R i).measurable_uncurry h₂.Fle).pow_const 2)
    (C := ∑ i : Fin d, (2 * K2) ^ 2) (fun p => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact Finset.sum_le_sum fun i _ => hsq _ (U_G_bdd h₂ X Y R i _ _))
    hZ' (K := L2 ^ 2) (fun u ω => by
      have e : ∑ i, U_G b₂ X Y R i u.toNNReal ω ^ 2 =
          th X R u.toNNReal ω ^ 2 * ∑ i, (Hb b₂ X i u.toNNReal ω - Hb b₂ Y i u.toNNReal ω) ^ 2 := by
        simp only [U_G, mul_pow, Finset.mul_sum]
      simp only
      rw [e, h₂.sumG_eq, hθsq]
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h₂.bL u.toNNReal
        (X u.toNNReal ω) (Y u.toNNReal ω)) 2) (th_nonneg X R u.toNNReal ω)
      rw [mul_pow] at this
      linarith) ht0 hφ
  have := mul_le_mul_of_nonneg_left (add_le_add hQ (mul_le_mul_of_nonneg_left hG ht0))
    (by positivity : (0:ℝ) ≤ d + 1)
  refine this.trans (le_of_eq ?_)
  ring

/-- **consistency / pathwise uniqueness up to the exit time.** -/
theorem consist {s₁ s₂ : ℝ≥0 × SDEState d → SDEDiffusion d}
    {b₁ b₂ : ℝ≥0 × SDEState d → SDEState d} {K1 L1 K2 L2 : ℝ}
    (h₁ : PicHyp P F W ξ s₁ b₁ K1 L1) (h₂ : PicHyp P F W ξ s₂ b₂ K2 L2)
    {X Y : ℝ≥0 → Ω → SDEState d} (hX : CA F X) (hY : CA F Y)
    (hXf : ∀ᵐ ω ∂P, ∀ t, X t ω = step P F W ξ s₁ b₁ X t ω)
    (hYf : ∀ᵐ ω ∂P, ∀ t, Y t ω = step P F W ξ s₂ b₂ Y t ω)
    {R : ℝ} {T : ℝ≥0}
    (hag : ∀ u ≤ T, ∀ x : SDEState d, ‖x‖ ≤ R → s₁ (u, x) = s₂ (u, x) ∧ b₁ (u, x) = b₂ (u, x)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, (∀ u ≤ t, ‖X u ω‖ ≤ R) → X t ω = Y t ω := by
  classical
  set C : ℝ := (d + 1) * L2 ^ 2 * (1 + T) with hCdef
  have hT0 := NNReal.coe_nonneg T
  have hC : 0 ≤ C := by positivity
  let f : ℝ → ℝ := fun u =>
    ∫ ω, th X R u.toNNReal ω * ‖X u.toNNReal ω - Y u.toNNReal ω‖ ^ 2 ∂P
  have hgm : Measurable (fun p : ℝ × Ω =>
      th X R p.1.toNNReal p.2 * ‖X p.1.toNNReal p.2 - Y p.1.toNNReal p.2‖ ^ 2) :=
    ((th_prog h₁.Fm hX R).measurable_uncurry h₁.Fle).mul
      (((measurable_uncurry_CA hX.cont (h₁.measurable_of_CA hX)).sub
        (measurable_uncurry_CA hY.cont (h₂.measurable_of_CA hY))).norm.pow_const 2)
  have hfm : Measurable f := measurable_integral_right (P := P) hgm
  have hf0 : ∀ u, 0 ≤ f u := fun u =>
    integral_nonneg fun ω => mul_nonneg (th_nonneg _ _ _ _) (sq_nonneg _)
  have hfb : ∀ u, 0 ≤ u → u ≤ (T : ℝ) → |f u| ≤ 2 * (G0 d K1 T + G0 d K2 T) := by
    intro u hu huT
    rw [abs_of_nonneg (hf0 u)]
    have hu' : (u.toNNReal : ℝ) ≤ T := by rw [Real.coe_toNNReal _ hu]; exact huT
    have hint := (U_int h₁ h₂ hX hY hXf hYf u.toNNReal)
    refine (integral_mono (U_rec h₁ h₂ hX hY hXf hYf hag u.toNNReal
      (Real.toNNReal_le_iff_le_coe.2 huT)).1 hint.1 fun ω =>
      mul_le_of_le_one_left (sq_nonneg _) (th_le_one _ _ _ _)).trans (hint.2.trans ?_)
    have := G0_mono (d := d) (K0 := K1) (NNReal.coe_nonneg _) hu'
    have := G0_mono (d := d) (K0 := K2) (NNReal.coe_nonneg _) hu'
    linarith
  have hrec : ∀ u, 0 ≤ u → u ≤ (T : ℝ) → f u ≤ 0 + C * ∫ v in (0:ℝ)..u, f v := by
    intro u hu huT
    have hut : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 huT
    have := (U_rec h₁ h₂ hX hY hXf hYf hag u.toNNReal hut).2
    rw [Real.coe_toNNReal _ hu] at this
    refine this.trans ?_
    rw [zero_add, hCdef]
    have hL := sq_nonneg L2
    refine mul_le_mul_of_nonneg_right ?_ (intervalIntegral.integral_nonneg hu fun v _ => hf0 v)
    gcongr
  have hg := gronwall (le_refl 0) hC hfm hfb hrec
  have hzero : ∀ t ≤ T, ∀ᵐ ω ∂P, ω ∈ runA X R t → X t ω = Y t ω := by
    intro t ht
    have h1 := hg t (NNReal.coe_nonneg t) ht
    simp only [f, Real.toNNReal_coe, zero_mul] at h1
    have hint := (U_rec h₁ h₂ hX hY hXf hYf hag t ht).1
    have h0 : ∫ ω, th X R t ω * ‖X t ω - Y t ω‖ ^ 2 ∂P = 0 :=
      le_antisymm h1 (integral_nonneg fun ω => mul_nonneg (th_nonneg _ _ _ _) (sq_nonneg _))
    have := (integral_eq_zero_iff_of_nonneg
      (fun ω => mul_nonneg (th_nonneg _ _ _ _) (sq_nonneg _)) hint).1 h0
    filter_upwards [this] with ω hω hA
    have e : th X R t ω * ‖X t ω - Y t ω‖ ^ 2 = 0 := hω
    rw [show th X R t ω = 1 from ind_mem hA, one_mul] at e
    exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 e))
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hS'c : (insert 0 S ∩ Set.Iic T).Countable := (hSc.insert 0).mono Set.inter_subset_left
  have hall : ∀ᵐ ω ∂P, ∀ q ∈ insert 0 S ∩ Set.Iic T, ω ∈ runA X R q → X q ω = Y q ω :=
    (ae_ball_iff hS'c).2 fun q hq => hzero q hq.2
  filter_upwards [hall] with ω hω t ht hA
  have hA' : ω ∈ runA X R t := hA
  rcases eq_zero_or_pos t with rfl | htpos
  · exact hω 0 ⟨Set.mem_insert _ _, show (0:ℝ≥0) ≤ T from bot_le⟩ hA'
  · have hCl : IsClosed {u : ℝ≥0 | X u ω = Y u ω} := isClosed_eq (hX.cont ω) (hY.cont ω)
    have h1 : Set.Iio t ∩ S ⊆ {u | X u ω = Y u ω} := fun q hq =>
      hω q ⟨Set.mem_insert_of_mem _ hq.2, (le_of_lt hq.1).trans ht⟩ (runA_anti (le_of_lt hq.1) hA')
    have h2 : closure (Set.Iio t) ⊆ {u | X u ω = Y u ω} :=
      closure_minimal ((hSd.open_subset_closure_inter isOpen_Iio).trans
        (closure_minimal h1 hCl)) hCl
    rw [closure_Iio' (a := t) ⟨(0:ℝ≥0), htpos⟩] at h2
    exact h2 (le_refl t)

end U

end SXI
-- ===== Ma =====

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false

namespace SXI
open EthierKurtz

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}


theorem Ma_sq_primitive {g : ℝ → ℝ} {t : ℝ} (hg : IntervalIntegrable g volume 0 t) :
    (∫ v in (0:ℝ)..t, g v) ^ 2 = 2 * ∫ v in (0:ℝ)..t, (∫ w in (0:ℝ)..v, g w) * g v := by
  have hac := hg.absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
  have h1 := hac.integral_deriv_mul_eq_sub hac
  have hd := hg.ae_hasDerivAt_integral
  have h2 : ∫ x in (0:ℝ)..t, (deriv (fun x => ∫ w in (0:ℝ)..x, g w) x *
      (∫ w in (0:ℝ)..x, g w) + (∫ w in (0:ℝ)..x, g w) *
        deriv (fun x => ∫ w in (0:ℝ)..x, g w) x) =
      ∫ x in (0:ℝ)..t, 2 * ((∫ w in (0:ℝ)..x, g w) * g x) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hd] with x hx hxI
    have := (hx (Set.uIoc_subset_uIcc hxI) 0 Set.left_mem_uIcc).deriv
    rw [this]; ring
  rw [h2, intervalIntegral.integral_const_mul] at h1
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at h1
  rw [sq, h1]

theorem Ma_prog_adapted {F : ℝ≥0 → MeasurableSpace Ω} {H : ℝ≥0 → Ω → ℝ} (hH : IsProg F H)
    (u : ℝ≥0) : Measurable[F u] (H u) := by
  have h := hH u
  letI := F u
  have hm : Measurable (fun ω : Ω => ((u : ℝ), ω)) := measurable_const.prodMk measurable_id
  have h2 := h.comp hm
  simpa [Function.comp_def] using h2

/-- the coordinate energy identity `E(Y_t + A_t)^2 = E Y_t^2 + 2 ∫_0^t E[(Y_u + A_u) G_u] du`. -/
theorem Ma_coord {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → MeasurableSpace Ω}
    (hFle : ∀ t, F t ≤ mΩ) {Y G : ℝ≥0 → Ω → ℝ} (hY2 : ∀ u, MemLp (Y u) 2 P)
    (hYm : ∀ u, Measurable (Y u)) (hG : IsProg F G) {c : ℝ} (hc : 0 ≤ c)
    (hGc : ∀ u ω, |G u ω| ≤ c) (t : ℝ≥0)
    (hmart : ∀ u ≤ t, ∫ ω, G u ω * Y t ω ∂P = ∫ ω, G u ω * Y u ω ∂P) :
    IntegrableOn (fun v : ℝ => ∫ ω, (Y v.toNNReal ω + ∫ w in (0:ℝ)..v.toNNReal, G w.toNNReal ω) *
        G v.toNNReal ω ∂P) (Set.Ioc 0 t) ∧
    ∫ ω, (Y t ω + ∫ v in (0:ℝ)..t, G v.toNNReal ω) ^ 2 ∂P =
      ∫ ω, Y t ω ^ 2 ∂P + 2 * ∫ v in Set.Ioc (0:ℝ) t,
        (∫ ω, (Y v.toNNReal ω + ∫ w in (0:ℝ)..v.toNNReal, G w.toNNReal ω) * G v.toNNReal ω ∂P) := by
  set A : ℝ≥0 → Ω → ℝ := fun u ω => ∫ v in (0:ℝ)..u, G v.toNNReal ω with hA
  have hGp : ∀ ω, Measurable (fun u : ℝ => G u.toNNReal ω) := fun ω => hG.measurable_path hFle ω
  have hGm : Measurable (fun p : ℝ × Ω => G p.1.toNNReal p.2) := hG.measurable_uncurry hFle
  have hAc : ∀ ω, Continuous (fun u => A u ω) := fun ω =>
    continuous_primitive_nnreal (hGp ω) (fun u => hGc _ ω)
  have hAm : ∀ u, Measurable (A u) := fun u => hG.integral_measurable hFle u
  have hAb : ∀ u ω, |A u ω| ≤ c * u := fun u ω =>
    abs_integral_le_mul (fun v => hGc _ ω) (NNReal.coe_nonneg u)
  set g : ℝ × Ω → ℝ := fun p => (Y t p.2 + A (min p.1.toNNReal t) p.2) * G p.1.toNNReal p.2 with hg
  have hAm2 : Measurable (fun p : ℝ × Ω => A (min p.1.toNNReal t) p.2) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun (v : ℝ) ω => A (min v.toNNReal t) ω)
      (fun ω => (hAc ω).comp (continuous_real_toNNReal.min continuous_const)) (fun v => hAm _)
  have hgm : Measurable g := (((hYm t).comp measurable_snd).add hAm2).mul hGm
  have hgb : ∀ p, |g p| ≤ c * |Y t p.2| + c * (c * t) := by
    intro p
    simp only [g]
    rw [abs_mul]
    have h1 := hAb (min p.1.toNNReal t) p.2
    have h2 : c * ((min p.1.toNNReal t : ℝ≥0) : ℝ) ≤ c * t :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right _ _) hc
    have h3 := hGc p.1.toNNReal p.2
    have h4 := abs_add_le (Y t p.2) (A (min p.1.toNNReal t) p.2)
    have h5 : |Y t p.2 + A (min p.1.toNNReal t) p.2| ≤ |Y t p.2| + c * t := by linarith
    calc |Y t p.2 + A (min p.1.toNNReal t) p.2| * |G p.1.toNNReal p.2|
        ≤ (|Y t p.2| + c * t) * c :=
          mul_le_mul h5 h3 (abs_nonneg _) (by positivity)
      _ = c * |Y t p.2| + c * (c * t) := by ring
  have hI1 : Integrable (fun p : ℝ × Ω => |Y t p.2|) (μT P t) := by
    have := (integrable_const (1:ℝ)).mul_prod (μ := volume.restrict (Set.Ioc (0:ℝ) t))
      ((hY2 t).integrable one_le_two).abs
    simpa [μT] using this
  have hint : Integrable g (μT P t) :=
    ((hI1.const_mul c).add (integrable_const _)).mono' hgm.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hgb p)
  unfold μT at hint
  have hpath : ∀ ω, (Y t ω + A t ω) ^ 2 = Y t ω ^ 2 + 2 * ∫ v in Set.Ioc (0:ℝ) t, g (v, ω) := by
    intro ω
    have hii : ∀ a b : ℝ, IntervalIntegrable (fun v : ℝ => G v.toNNReal ω) volume a b :=
      fun a b => intervalIntegrable_of_bdd (hGp ω) (fun v => hGc _ ω) _ _
    have hsq := Ma_sq_primitive (hii 0 t)
    have hΦc : Continuous fun v : ℝ => ∫ w in (0:ℝ)..v, G w.toNNReal ω :=
      intervalIntegral.continuous_primitive hii 0
    have e1 : ∫ v in Set.Ioc (0:ℝ) t, g (v, ω) = Y t ω * A t ω +
        ∫ v in (0:ℝ)..t, (∫ w in (0:ℝ)..v, G w.toNNReal ω) * G v.toNNReal ω := by
      rw [← intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
      have : ∫ v in (0:ℝ)..t, g (v, ω) = ∫ v in (0:ℝ)..t, (Y t ω * G v.toNNReal ω +
          (∫ w in (0:ℝ)..v, G w.toNNReal ω) * G v.toNNReal ω) := by
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hv
        have hvt : v.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hv.2
        simp only [g, A, min_eq_left hvt, Real.coe_toNNReal _ hv.1]
        ring
      rw [this, intervalIntegral.integral_add ((hii 0 t).const_mul _)
        ((hii 0 t).continuousOn_mul hΦc.continuousOn), intervalIntegral.integral_const_mul]
    rw [e1]
    simp only [A]
    rw [add_sq, hsq]
    ring
  have hIω : Integrable (fun ω => ∫ v in Set.Ioc (0:ℝ) t, g (v, ω)) P := hint.integral_prod_right
  have hswap : ∫ ω, (∫ v in Set.Ioc (0:ℝ) t, g (v, ω)) ∂P =
      ∫ v in Set.Ioc (0:ℝ) t, ∫ ω, g (v, ω) ∂P := by
    rw [← integral_prod_symm g hint, integral_prod g hint]
  have hcongr : ∀ v ∈ Set.Ioc (0:ℝ) t, ∫ ω, g (v, ω) ∂P =
      ∫ ω, (Y v.toNNReal ω + ∫ w in (0:ℝ)..v.toNNReal, G w.toNNReal ω) * G v.toNNReal ω ∂P := by
    intro v hv
    have hvt : v.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hv.2
    simp only [g, min_eq_left hvt]
    have iG : Measurable (G v.toNNReal) := (Ma_prog_adapted hG _).mono (hFle _) le_rfl
    have hG2 : MemLp (G v.toNNReal) 2 P := memLp_of_bdd iG (fun ω => hGc _ ω)
    have hA2 : MemLp (A v.toNNReal) 2 P := memLp_of_bdd (hAm _) (fun ω => hAb _ ω)
    have i1 : Integrable (fun ω => Y t ω * G v.toNNReal ω) P := (hY2 t).integrable_mul hG2
    have i2 : Integrable (fun ω => Y v.toNNReal ω * G v.toNNReal ω) P :=
      (hY2 _).integrable_mul hG2
    have i3 : Integrable (fun ω => A v.toNNReal ω * G v.toNNReal ω) P := hA2.integrable_mul hG2
    simp_rw [add_mul]
    rw [integral_add i1 i3, integral_add i2 i3]
    congr 1
    simp_rw [mul_comm (Y _ _)]
    exact hmart _ hvt
  refine ⟨?_, ?_⟩
  · have := hint.integral_prod_left
    refine this.congr ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hcongr)
  · calc ∫ ω, (Y t ω + A t ω) ^ 2 ∂P
        = ∫ ω, (Y t ω ^ 2 + 2 * ∫ v in Set.Ioc (0:ℝ) t, g (v, ω)) ∂P :=
          integral_congr_ae (Eventually.of_forall hpath)
      _ = ∫ ω, Y t ω ^ 2 ∂P + 2 * ∫ ω, (∫ v in Set.Ioc (0:ℝ) t, g (v, ω)) ∂P := by
          rw [integral_add (hY2 t).integrable_sq (hIω.const_mul 2), integral_const_mul]
      _ = _ := by rw [hswap, setIntegral_congr_fun measurableSet_Ioc hcongr]


/-- initial value plus martingale part of the `i`-th coordinate of `Zp`. -/
noncomputable def MaY (P : Measure Ω) (F : ℝ≥0 → MeasurableSpace Ω) (W : ℝ≥0 → Ω → SDEState d)
    (ξ : Ω → SDEState d) (s : ℝ≥0 × SDEState d → SDEDiffusion d) (X : ℝ≥0 → Ω → SDEState d)
    (R : ℝ) (i : Fin d) : ℝ≥0 → Ω → ℝ :=
  fun u ω => ξ ω i + ∑ j, ito P F W j (Hθ s X R i j) u ω

section Ma

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → MeasurableSpace Ω}
  {W : ℝ≥0 → Ω → SDEState d} {ξ : Ω → SDEState d}
  {s : ℝ≥0 × SDEState d → SDEDiffusion d} {b : ℝ≥0 × SDEState d → SDEState d} {K0 L : ℝ}


theorem Ma_ξ2 (h : PicHyp P F W ξ s b K0 L) (hξ2 : Integrable (fun ω => ‖ξ ω‖ ^ 2) P)
    (i : Fin d) : MemLp (fun ω => ξ ω i) 2 P := by
  have hξm : Measurable ξ := h.ξm.mono (h.Fle 0) le_rfl
  have hm := measurable_coord hξm i
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  refine hξ2.mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (ξ ω i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le (ξ ω) i) 2

theorem Ma_Y2 (h : PicHyp P F W ξ s b K0 L) {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X)
    (hξ2 : Integrable (fun ω => ‖ξ ω‖ ^ 2) P) (R : ℝ) (i : Fin d) (u : ℝ≥0) :
    MemLp (MaY P F W ξ s X R i u) 2 P :=
  (Ma_ξ2 h hξ2 i).add (memLp_finsetSum _ fun j _ => (h.itoθ hX R i j).memLp u)

theorem Ma_Ym (h : PicHyp P F W ξ s b K0 L) {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X)
    (R : ℝ) (i : Fin d) (u : ℝ≥0) : Measurable (MaY P F W ξ s X R i u) :=
  (measurable_coord (h.ξm.mono (h.Fle 0) le_rfl) i).add
    (Finset.measurable_sum _ fun j _ => ((h.itoθ hX R i j).adapted u).mono (h.Fle u) le_rfl)

theorem Ma_mart (h : PicHyp P F W ξ s b K0 L) {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X)
    (hξ2 : Integrable (fun ω => ‖ξ ω‖ ^ 2) P) (R : ℝ) (i : Fin d) (t u : ℝ≥0) (hut : u ≤ t) :
    ∫ ω, Gθ b X R i u ω * MaY P F W ξ s X R i t ω ∂P =
      ∫ ω, Gθ b X R i u ω * MaY P F W ξ s X R i u ω ∂P := by
  have hGu : Measurable[F u] (Gθ b X R i u) := Ma_prog_adapted (h.Gθ_prog hX R i) u
  have hG2 : MemLp (Gθ b X R i u) 2 P := memLp_of_bdd (hGu.mono (h.Fle u) le_rfl) (h.Gθ_bdd X R i u)
  have hm : ∀ j, ∫ ω, Gθ b X R i u ω * (ito P F W j (Hθ s X R i j) t ω -
      ito P F W j (Hθ s X R i j) u ω) ∂P = 0 := fun j =>
    (h.itoθ hX R i j).mart (h.W j) (h.Hθ_prog hX R i j) h.hK0 (h.Hθ_bdd X R i j) hut hGu hG2
  have i1 : Integrable (fun ω => Gθ b X R i u ω * MaY P F W ξ s X R i t ω) P :=
    hG2.integrable_mul (Ma_Y2 h hX hξ2 R i t)
  have i2 : Integrable (fun ω => Gθ b X R i u ω * MaY P F W ξ s X R i u ω) P :=
    hG2.integrable_mul (Ma_Y2 h hX hξ2 R i u)
  rw [← sub_eq_zero, ← integral_sub i1 i2]
  have e : (fun ω => Gθ b X R i u ω * MaY P F W ξ s X R i t ω -
      Gθ b X R i u ω * MaY P F W ξ s X R i u ω) = fun ω => ∑ j, Gθ b X R i u ω *
        (ito P F W j (Hθ s X R i j) t ω - ito P F W j (Hθ s X R i j) u ω) := by
    funext ω
    simp only [MaY]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  have hij : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable (fun ω => Gθ b X R i u ω *
      (ito P F W j (Hθ s X R i j) t ω - ito P F W j (Hθ s X R i j) u ω)) P := fun j _ =>
    hG2.integrable_mul (((h.itoθ hX R i j).memLp t).sub ((h.itoθ hX R i j).memLp u))
  rw [e, integral_finsetSum _ hij]
  exact Finset.sum_eq_zero fun j _ => hm j

omit [IsProbabilityMeasure P] in
theorem Ma_Zi (X : ℝ≥0 → Ω → SDEState d) (R : ℝ) (u : ℝ≥0) (ω : Ω) (i : Fin d) :
    (Zp P F W ξ s b X R u ω) i =
      MaY P F W ξ s X R i u ω + ∫ v in (0:ℝ)..u, Gθ b X R i v.toNNReal ω := by
  simp [Zp, MaY]

theorem Ma_Z2 (h : PicHyp P F W ξ s b K0 L) {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X)
    (hξ2 : Integrable (fun ω => ‖ξ ω‖ ^ 2) P) (R : ℝ) (u : ℝ≥0) (i : Fin d) :
    MemLp (fun ω => (Zp P F W ξ s b X R u ω) i) 2 P := by
  have := (Ma_Y2 h hX hξ2 R i u).add (memLp_of_bdd ((h.Gθ_prog hX R i).integral_measurable h.Fle u)
    (fun ω => abs_integral_le_mul (fun v => h.Gθ_bdd X R i _ ω) (NNReal.coe_nonneg u)))
  convert this using 1
  funext ω
  rw [Pi.add_apply, Ma_Zi]

theorem Ma_Zint (h : PicHyp P F W ξ s b K0 L) {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X)
    (hξ2 : Integrable (fun ω => ‖ξ ω‖ ^ 2) P) (R : ℝ) (u : ℝ≥0) :
    Integrable (fun ω => ‖Zp P F W ξ s b X R u ω‖ ^ 2) P := by
  have := integrable_finsetSum (Finset.univ) fun i _ => (Ma_Z2 h hX hξ2 R u i).integrable_sq
  refine this.congr (Eventually.of_forall fun ω => ?_)
  simp only
  rw [norm_sq_state]


theorem Ma_Ybound (h : PicHyp P F W ξ s b K0 L) {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X)
    (hξ2 : Integrable (fun ω => ‖ξ ω‖ ^ 2) P) (R : ℝ) (t : ℝ≥0) :
    IntegrableOn (fun v : ℝ => ∫ ω, ∑ i, ∑ j, Hθ s X R i j v.toNNReal ω ^ 2 ∂P) (Set.Ioc 0 t) ∧
    ∑ i, ∫ ω, MaY P F W ξ s X R i t ω ^ 2 ∂P ≤ 2 * ∫ ω, ‖ξ ω‖ ^ 2 ∂P +
      2 * d * ∫ v in Set.Ioc (0:ℝ) t, (∫ ω, ∑ i, ∑ j, Hθ s X R i j v.toNNReal ω ^ 2 ∂P) := by
  have hN2 : ∀ i j, MemLp (ito P F W j (Hθ s X R i j) t) 2 P := fun i j =>
    (h.itoθ hX R i j).memLp t
  have hq : ∀ i j, Measurable (fun p : ℝ × Ω => Hθ s X R i j p.1.toNNReal p.2 ^ 2) := fun i j =>
    ((h.Hθ_prog hX R i j).measurable_uncurry h.Fle).pow_const 2
  have hqb : ∀ i j (p : ℝ × Ω), |Hθ s X R i j p.1.toNNReal p.2 ^ 2| ≤ K0 ^ 2 := by
    intro i j p
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.Hθ_bdd X R i j _ _) 2
  have hQm : Measurable (fun p : ℝ × Ω => ∑ i, ∑ j, Hθ s X R i j p.1.toNNReal p.2 ^ 2) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hq i j
  have hQi : Integrable (fun p : ℝ × Ω => ∑ i, ∑ j, Hθ s X R i j p.1.toNNReal p.2 ^ 2)
      (μT P t) :=
    integrable_of_bdd hQm (C := ∑ i : Fin d, ∑ j : Fin d, K0 ^ 2) fun p => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (le_abs_self _).trans (hqb i j p)
  have hQi' : Integrable (fun p : ℝ × Ω => ∑ i, ∑ j, Hθ s X R i j p.1.toNNReal p.2 ^ 2)
      ((volume.restrict (Set.Ioc (0:ℝ) t)).prod P) := hQi
  have hiso : ∀ i j, ∫ ω, ito P F W j (Hθ s X R i j) t ω ^ 2 ∂P =
      ∫ p, Hθ s X R i j p.1.toNNReal p.2 ^ 2 ∂(μT P t) := fun i j => by
    rw [(h.itoθ hX R i j).isometry (h.W j) (h.Hθ_prog hX R i j) h.hK0 (h.Hθ_bdd X R i j) t,
      integral_μT (NNReal.coe_nonneg t) (hq i j) (hqb i j)]
  have hkey : ∑ i, ∑ j, ∫ ω, ito P F W j (Hθ s X R i j) t ω ^ 2 ∂P =
      ∫ v in Set.Ioc (0:ℝ) t, (∫ ω, ∑ i, ∑ j, Hθ s X R i j v.toNNReal ω ^ 2 ∂P) := by
    have hqi : ∀ i j, Integrable (fun p : ℝ × Ω => Hθ s X R i j p.1.toNNReal p.2 ^ 2) (μT P t) :=
      fun i j => integrable_of_bdd (hq i j) (hqb i j)
    simp_rw [hiso]
    rw [← integral_prod _ hQi']
    change _ = ∫ z, ∑ i, ∑ j, Hθ s X R i j z.1.toNNReal z.2 ^ 2 ∂(μT P t)
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hqi i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hqi i j]
  refine ⟨hQi'.integral_prod_left, ?_⟩
  have hpt : ∀ ω, ∑ i, MaY P F W ξ s X R i t ω ^ 2 ≤ 2 * ‖ξ ω‖ ^ 2 +
      2 * d * ∑ i, ∑ j, ito P F W j (Hθ s X R i j) t ω ^ 2 := by
    intro ω
    rw [norm_sq_state, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun j => ito P F W j (Hθ s X R i j) t ω)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    simp only [MaY]
    nlinarith [sq_nonneg (ξ ω i - ∑ j, ito P F W j (Hθ s X R i j) t ω)]
  have hYi : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun ω => MaY P F W ξ s X R i t ω ^ 2) P :=
    fun i _ => (Ma_Y2 h hX hξ2 R i t).integrable_sq
  have hNi : ∀ i j, Integrable (fun ω => ito P F W j (Hθ s X R i j) t ω ^ 2) P :=
    fun i j => (hN2 i j).integrable_sq
  have hS : Integrable (fun ω => ∑ i, ∑ j, ito P F W j (Hθ s X R i j) t ω ^ 2) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hNi i j
  rw [← integral_finsetSum _ hYi]
  refine (integral_mono (integrable_finsetSum _ hYi) ((hξ2.const_mul 2).add (hS.const_mul _))
    hpt).trans (le_of_eq ?_)
  show ∫ ω, (2 * ‖ξ ω‖ ^ 2 + 2 * (d : ℝ) * ∑ i, ∑ j, ito P F W j (Hθ s X R i j) t ω ^ 2) ∂P = _
  rw [integral_add (hξ2.const_mul 2) (hS.const_mul _), integral_const_mul, integral_const_mul,
    ← hkey, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hNi i j]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hNi i j]

theorem Ma_psi_le (h : PicHyp P F W ξ s b K0 L) {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X)
    (hXf : ∀ᵐ ω ∂P, ∀ t, X t ω = step P F W ξ s b X t ω)
    (hξ2 : Integrable (fun ω => ‖ξ ω‖ ^ 2) P) {T : ℝ≥0} {R K : ℝ} (hK : 0 ≤ K)
    (hgs : ∀ u ≤ T, ∀ x : SDEState d, ‖x‖ ≤ R → ‖s (u, x)‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2))
    (u : ℝ≥0) (huT : u ≤ T) :
    ∫ ω, ∑ i, ∑ j, Hθ s X R i j u ω ^ 2 ∂P ≤
      K * (1 + ∫ ω, ‖Zp P F W ξ s b X R u ω‖ ^ 2 ∂P) := by
  have hZi := Ma_Zint h hX hξ2 R u
  have hlhs : Integrable (fun ω => ∑ i, ∑ j, Hθ s X R i j u ω ^ 2) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (memLp_of_bdd ((Ma_prog_adapted (h.Hθ_prog hX R i j) u).mono (h.Fle u) le_rfl)
        (h.Hθ_bdd X R i j u)).integrable_sq
  have hrhs : Integrable (fun ω => K * (1 + ‖Zp P F W ξ s b X R u ω‖ ^ 2)) P :=
    ((integrable_const 1).add hZi).const_mul K
  have hpt : ∀ᵐ ω ∂P, ∑ i, ∑ j, Hθ s X R i j u ω ^ 2 ≤
      K * (1 + ‖Zp P F W ξ s b X R u ω‖ ^ 2) := by
    filter_upwards [h.Zp_eq hX hXf R u] with ω hω
    by_cases hA : ω ∈ runA X R u
    · have e : ∑ i, ∑ j, Hθ s X R i j u ω ^ 2 = ‖s (u, X u ω)‖ ^ 2 := by
        rw [norm_sq_diff]; simp [Hθ, th, ind_mem hA, Hs]
      rw [e, hω hA]
      exact hgs u huT (X u ω) (hA u le_rfl)
    · have e : ∑ i, ∑ j, Hθ s X R i j u ω ^ 2 = 0 := by simp [Hθ, th, ind_not_mem hA]
      rw [e]; positivity
  refine (integral_mono_ae hlhs hrhs hpt).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (integrable_const 1) hZi]
  simp

theorem Ma_phi_le (h : PicHyp P F W ξ s b K0 L) {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X)
    (hXf : ∀ᵐ ω ∂P, ∀ t, X t ω = step P F W ξ s b X t ω)
    (hξ2 : Integrable (fun ω => ‖ξ ω‖ ^ 2) P) {T : ℝ≥0} {R K : ℝ} (hK : 0 ≤ K)
    (hgb : ∀ u ≤ T, ∀ x : SDEState d, ‖x‖ ≤ R → inner ℝ x (b (u, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (u : ℝ≥0) (huT : u ≤ T) :
    ∑ i, ∫ ω, (MaY P F W ξ s X R i u ω + ∫ w in (0:ℝ)..u, Gθ b X R i w.toNNReal ω) *
        Gθ b X R i u ω ∂P ≤ K * (1 + ∫ ω, ‖Zp P F W ξ s b X R u ω‖ ^ 2 ∂P) := by
  simp_rw [← Ma_Zi]
  have hZi := Ma_Zint h hX hξ2 R u
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun ω => (Zp P F W ξ s b X R u ω) i * Gθ b X R i u ω) P := fun i _ =>
    (Ma_Z2 h hX hξ2 R u i).integrable_mul (memLp_of_bdd ((Ma_prog_adapted (h.Gθ_prog hX R i) u).mono
      (h.Fle u) le_rfl) (h.Gθ_bdd X R i u))
  rw [← integral_finsetSum _ hi]
  have hrhs : Integrable (fun ω => K * (1 + ‖Zp P F W ξ s b X R u ω‖ ^ 2)) P :=
    ((integrable_const 1).add hZi).const_mul K
  have hpt : ∀ᵐ ω ∂P, ∑ i, (Zp P F W ξ s b X R u ω) i * Gθ b X R i u ω ≤
      K * (1 + ‖Zp P F W ξ s b X R u ω‖ ^ 2) := by
    filter_upwards [h.Zp_eq hX hXf R u] with ω hω
    by_cases hA : ω ∈ runA X R u
    · have e : ∑ i, (Zp P F W ξ s b X R u ω) i * Gθ b X R i u ω =
          inner ℝ (X u ω) (b (u, X u ω)) := by
        rw [hω hA]; simp [Gθ, th, ind_mem hA, Hb, PiLp.inner_apply, mul_comm]
      rw [e, hω hA]
      exact hgb u huT (X u ω) (hA u le_rfl)
    · have e : ∑ i, (Zp P F W ξ s b X R u ω) i * Gθ b X R i u ω = 0 := by
        simp [Gθ, th, ind_not_mem hA]
      rw [e]; positivity
  refine (integral_mono_ae (integrable_finsetSum _ hi) hrhs hpt).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (integrable_const 1) hZi]
  simp


theorem Ma_crude (h : PicHyp P F W ξ s b K0 L) {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X)
    (hξ2 : Integrable (fun ω => ‖ξ ω‖ ^ 2) P) (R : ℝ) (u : ℝ≥0) :
    ∫ ω, ‖Zp P F W ξ s b X R u ω‖ ^ 2 ∂P ≤
      4 * ∫ ω, ‖ξ ω‖ ^ 2 ∂P + 4 * d * (d * d * K0 ^ 2 * u) + 2 * d * (K0 * u) ^ 2 := by
  obtain ⟨hψi, hYb⟩ := Ma_Ybound h hX hξ2 R u
  have hu := NNReal.coe_nonneg u
  have hψle : ∫ v in Set.Ioc (0:ℝ) u, (∫ ω, ∑ i, ∑ j, Hθ s X R i j v.toNNReal ω ^ 2 ∂P) ≤
      d * d * K0 ^ 2 * u := by
    have hb : ∀ v : ℝ, ∫ ω, ∑ i, ∑ j, Hθ s X R i j v.toNNReal ω ^ 2 ∂P ≤ d * d * K0 ^ 2 := by
      intro v
      have hlhs : Integrable (fun ω => ∑ i, ∑ j, Hθ s X R i j v.toNNReal ω ^ 2) P :=
        integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          (memLp_of_bdd ((Ma_prog_adapted (h.Hθ_prog hX R i j) _).mono (h.Fle _) le_rfl)
            (h.Hθ_bdd X R i j _)).integrable_sq
      refine integral_le_of_le hlhs fun ω => ?_
      calc ∑ i, ∑ j, Hθ s X R i j v.toNNReal ω ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, K0 ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h.Hθ_bdd X R i j _ _) 2
        _ = d * d * K0 ^ 2 := by simp; ring
    refine (setIntegral_mono_on hψi (integrableOn_const (by simp)) measurableSet_Ioc
      (fun v _ => hb v)).trans (le_of_eq ?_)
    rw [setIntegral_const]
    simp [Real.volume_real_Ioc, hu]
    ring
  have hA : ∀ i ω, (∫ w in (0:ℝ)..u, Gθ b X R i w.toNNReal ω) ^ 2 ≤ (K0 * u) ^ 2 := by
    intro i ω
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_integral_le_mul (fun v => h.Gθ_bdd X R i _ ω) hu) 2
  have hpt : ∀ ω, ‖Zp P F W ξ s b X R u ω‖ ^ 2 ≤
      2 * ∑ i, MaY P F W ξ s X R i u ω ^ 2 + 2 * d * (K0 * u) ^ 2 := by
    intro ω
    rw [norm_sq_state, Finset.mul_sum]
    have : 2 * (d : ℝ) * (K0 * u) ^ 2 = ∑ i : Fin d, 2 * (K0 * u) ^ 2 := by simp; ring
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Ma_Zi]
    have := hA i ω
    nlinarith [sq_nonneg (MaY P F W ξ s X R i u ω - ∫ w in (0:ℝ)..u, Gθ b X R i w.toNNReal ω)]
  have hYi : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun ω => MaY P F W ξ s X R i u ω ^ 2) P :=
    fun i _ => (Ma_Y2 h hX hξ2 R i u).integrable_sq
  have hS := integrable_finsetSum _ hYi
  refine (integral_mono (Ma_Zint h hX hξ2 R u) ((hS.const_mul 2).add (integrable_const _))
    hpt).trans ?_
  show ∫ ω, (2 * ∑ i, MaY P F W ξ s X R i u ω ^ 2 + 2 * (d : ℝ) * (K0 * u) ^ 2) ∂P ≤ _
  rw [integral_add (hS.const_mul 2) (integrable_const _), integral_const_mul,
    integral_finsetSum _ hYi]
  simp only [integral_const, probReal_univ, one_smul]
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

/-- **energy estimate** for the localized process `Zp`. -/
theorem PicHyp.Zp_energy (h : PicHyp P F W ξ s b K0 L) {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X)
    (hXf : ∀ᵐ ω ∂P, ∀ t, X t ω = step P F W ξ s b X t ω)
    (hξ2 : Integrable (fun ω => ‖ξ ω‖ ^ 2) P) {T : ℝ≥0} {R K : ℝ} (hK : 0 ≤ K)
    (hgs : ∀ u ≤ T, ∀ x : SDEState d, ‖x‖ ≤ R → ‖s (u, x)‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2))
    (hgb : ∀ u ≤ T, ∀ x : SDEState d, ‖x‖ ≤ R → inner ℝ x (b (u, x)) ≤ K * (1 + ‖x‖ ^ 2))
    {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (fun ω => ‖Zp P F W ξ s b X R t ω‖ ^ 2) P ∧
    ∫ ω, ‖Zp P F W ξ s b X R t ω‖ ^ 2 ∂P ≤ Γd d K T (∫ ω, ‖ξ ω‖ ^ 2 ∂P) := by
  refine ⟨Ma_Zint h hX hξ2 R t, ?_⟩
  set E := ∫ ω, ‖ξ ω‖ ^ 2 ∂P with hE
  have hE0 : 0 ≤ E := integral_nonneg fun ω => sq_nonneg _
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hZc := h.Zp_CA hX R
  set f : ℝ → ℝ := fun v => ∫ ω, ‖Zp P F W ξ s b X R v.toNNReal ω‖ ^ 2 ∂P with hf
  have hfm : Measurable f :=
    measurable_integral_right (P := P)
      (g := fun p : ℝ × Ω => ‖Zp P F W ξ s b X R p.1.toNNReal p.2‖ ^ 2)
      ((measurable_uncurry_CA hZc.cont (h.measurable_of_CA hZc)).norm.pow_const 2)
  have hf0 : ∀ v, 0 ≤ f v := fun v => integral_nonneg fun ω => sq_nonneg _
  set D : ℝ := 4 * E + 4 * d * (d * d * K0 ^ 2 * T) + 2 * d * (K0 * T) ^ 2 with hD
  have hcrude : ∀ v : ℝ, 0 ≤ v → v ≤ (T : ℝ) → f v ≤ D := by
    intro v hv hvT
    have hvt : ((v.toNNReal : ℝ≥0) : ℝ) ≤ T := by rw [Real.coe_toNNReal _ hv]; exact hvT
    have hv0 := NNReal.coe_nonneg v.toNNReal
    refine (Ma_crude h hX hξ2 R v.toNNReal).trans ?_
    have hT0 : (0:ℝ) ≤ T := NNReal.coe_nonneg T
    have h1 : d * d * K0 ^ 2 * (v.toNNReal : ℝ) ≤ d * d * K0 ^ 2 * T :=
      mul_le_mul_of_nonneg_left hvt (by positivity)
    have h2 : (K0 * (v.toNNReal : ℝ)) ^ 2 ≤ (K0 * T) ^ 2 := by
      rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hvt 2) (sq_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 4 * d)
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2 * d)
    simp only [hD]
    linarith
  have hfii : ∀ t : ℝ, 0 ≤ t → t ≤ (T : ℝ) → IntervalIntegrable f volume 0 t := fun t ht htT =>
    iI_of_bdd_on hfm ht fun u hu hut => by
      rw [abs_of_nonneg (hf0 u)]; exact hcrude u hu (hut.trans htT)
  have hstep : ∀ t : ℝ, 0 ≤ t → t ≤ (T : ℝ) →
      1 + f t ≤ (1 + 2 * E) + (2 * d + 2) * K * ∫ v in (0:ℝ)..t, (1 + f v) := by
    intro t ht htT
    set tt := t.toNNReal with htt_def
    have htt : (tt : ℝ) = t := Real.coe_toNNReal _ ht
    have httT : tt ≤ T := Real.toNNReal_le_iff_le_coe.2 htT
    have hvT : ∀ v ∈ Set.Ioc (0:ℝ) tt, v.toNNReal ≤ T := fun v hv =>
      (Real.toNNReal_le_iff_le_coe.2 hv.2).trans httT
    have hc := fun i => Ma_coord h.Fle (Ma_Y2 h hX hξ2 R i) (Ma_Ym h hX R i) (h.Gθ_prog hX R i)
      h.hK0 (h.Gθ_bdd X R i) tt (fun u hu => Ma_mart h hX hξ2 R i tt u hu)
    have hZi2 : ∀ i ∈ (Finset.univ : Finset (Fin d)), Integrable (fun ω =>
        (MaY P F W ξ s X R i tt ω + ∫ v in (0:ℝ)..tt, Gθ b X R i v.toNNReal ω) ^ 2) P := by
      intro i _
      refine (Ma_Z2 h hX hξ2 R tt i).integrable_sq.congr (Eventually.of_forall fun ω => ?_)
      simp only; rw [Ma_Zi]
    have e1 : f t = ∑ i, ∫ ω, (MaY P F W ξ s X R i tt ω +
        ∫ v in (0:ℝ)..tt, Gθ b X R i v.toNNReal ω) ^ 2 ∂P := by
      rw [← integral_finsetSum _ hZi2]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only
      rw [norm_sq_state]
      exact Finset.sum_congr rfl fun i _ => by rw [Ma_Zi]
    have e2 : f t = ∑ i, ∫ ω, MaY P F W ξ s X R i tt ω ^ 2 ∂P + 2 * ∫ v in Set.Ioc (0:ℝ) tt,
        ∑ i, (∫ ω, (MaY P F W ξ s X R i v.toNNReal ω + ∫ w in (0:ℝ)..v.toNNReal,
          Gθ b X R i w.toNNReal ω) * Gθ b X R i v.toNNReal ω ∂P) := by
      rw [e1, Finset.sum_congr rfl fun i _ => (hc i).2, Finset.sum_add_distrib, ← Finset.mul_sum,
        integral_finsetSum _ fun i _ => (hc i).1]
    obtain ⟨hψi, hYb⟩ := Ma_Ybound h hX hξ2 R tt
    have hKi : IntegrableOn (fun v => K * (1 + f v)) (Set.Ioc 0 tt) := by
      rw [htt]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1
        ((intervalIntegrable_const.add (hfii t ht htT)).const_mul K)
    have hψle := setIntegral_mono_on hψi hKi measurableSet_Ioc fun v hv =>
      Ma_psi_le h hX hXf hξ2 hK hgs v.toNNReal (hvT v hv)
    have hφle := setIntegral_mono_on (integrable_finsetSum _ fun i _ => (hc i).1) hKi
      measurableSet_Ioc fun v hv => Ma_phi_le h hX hXf hξ2 hK hgb v.toNNReal (hvT v hv)
    have hconv : ∫ v in Set.Ioc (0:ℝ) tt, K * (1 + f v) = K * ∫ v in (0:ℝ)..t, (1 + f v) := by
      rw [htt, ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul]
    rw [hconv] at hψle hφle
    rw [e2]
    have := mul_le_mul_of_nonneg_left hψle (by positivity : (0:ℝ) ≤ 2 * d)
    nlinarith
  have hg := gronwall (f := fun v => 1 + f v) (T := T) (a := 1 + 2 * E) (C := (2 * d + 2) * K)
    (D := 1 + D) (by positivity) (by positivity) (measurable_const.add hfm)
    (fun v hv hvT => by
      rw [abs_of_nonneg (by linarith [hf0 v])]; linarith [hcrude v hv hvT]) hstep
  have h1 := hg t (NNReal.coe_nonneg t) (by exact_mod_cast ht)
  have hft : f t = ∫ ω, ‖Zp P F W ξ s b X R t ω‖ ^ 2 ∂P := by
    simp only [hf, Real.toNNReal_coe]
  rw [← hft]
  have h2 : Real.exp ((2 * d + 2) * K * t) ≤ Real.exp ((2 * d + 2) * K * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity))
  unfold Γd
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 1 + 2 * E)
  linarith

end Ma

end SXI
-- ===== Mb =====

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false

namespace SXI
open EthierKurtz

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

section Mb

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → MeasurableSpace Ω}
  {W : ℝ≥0 → Ω → SDEState d} {ξ : Ω → SDEState d}
  {s : ℝ≥0 × SDEState d → SDEDiffusion d} {b : ℝ≥0 × SDEState d → SDEState d} {K0 L : ℝ}

theorem Mb_X0 (h : PicHyp P F W ξ s b K0 L) {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X)
    (hXf : ∀ᵐ ω ∂P, ∀ t, X t ω = step P F W ξ s b X t ω) : ∀ᵐ ω ∂P, X 0 ω = ξ ω := by
  have h0 : ∀ᵐ ω ∂P, ∀ i j, ito P F W j (Hs s X i j) 0 ω = 0 := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    filter_upwards [(h.itoS hX i j).zero_ae] with ω hω
    simpa using hω
  filter_upwards [h0, hXf] with ω h0 hXω
  rw [hXω 0]
  ext i
  simp [step, h0]

theorem Mb_frozen (h : PicHyp P F W ξ s b K0 L) {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X)
    (R : ℝ) {a t : ℝ≥0} (hat : a ≤ t) :
    ∀ᵐ ω ∂P, ω ∉ runA X R a → Zp P F W ξ s b X R t ω = Zp P F W ξ s b X R a ω := by
  set A : Set Ω := (runA X R a)ᶜ with hAdef
  have hAF : MeasurableSet[F a] A := (runA_meas h.Fm hX R a).compl
  have hito : ∀ i j, ∀ᵐ ω ∂P, ω ∈ A →
      ito P F W j (Hθ s X R i j) t ω = ito P F W j (Hθ s X R i j) a ω := by
    intro i j
    have hM := h.itoθ hX R i j
    have hc := hM.cond_isometry (h.W j) (h.Hθ_prog hX R i j) h.hK0 (h.Hθ_bdd X R i j) hat hAF
    have hz : ∀ p : ℝ × Ω, (ind A p.2 * (if (a : ℝ) < p.1 then Hθ s X R i j p.1.toNNReal p.2
        else 0)) ^ 2 = 0 := by
      intro p
      by_cases hp : p.2 ∈ A
      · split_ifs with hlt
        · have hle : a ≤ p.1.toNNReal := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((NNReal.coe_nonneg a).trans hlt.le)]
            exact hlt.le
          have hn : p.2 ∉ runA X R p.1.toNNReal := fun hh => hp (runA_anti hle hh)
          simp [Hθ, th, ind_not_mem hn]
        · simp
      · simp [ind_not_mem hp]
    simp only [hz, integral_zero] at hc
    have hint : Integrable (fun ω => (ind A ω * (ito P F W j (Hθ s X R i j) t ω -
        ito P F W j (Hθ s X R i j) a ω)) ^ 2) P :=
      (memLp_ind_mul (h.Fle a _ hAF) ((hM.memLp t).sub (hM.memLp a))).integrable_sq
    have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint).1 hc
    filter_upwards [this] with ω hω hωA
    simp only [Pi.zero_apply, ind_mem hωA, one_mul] at hω
    exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hω)
  have hdrift : ∀ i ω, ω ∈ A → ∫ u in (0:ℝ)..t, Gθ b X R i u.toNNReal ω =
      ∫ u in (0:ℝ)..a, Gθ b X R i u.toNNReal ω := by
    intro i ω hω
    have hii : ∀ x y : ℝ, IntervalIntegrable (fun u : ℝ => Gθ b X R i u.toNNReal ω) volume x y :=
      fun x y => intervalIntegrable_of_bdd ((h.Gθ_prog hX R i).measurable_path h.Fle ω)
        (fun u => h.Gθ_bdd X R i _ ω) x y
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 a) (hii a t)]
    have h0 : ∫ u in (a:ℝ)..t, Gθ b X R i u.toNNReal ω = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun u hu => ?_).trans (by simp)
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 hat)] at hu
      have hle : a ≤ u.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((NNReal.coe_nonneg a).trans hu.1)]
        exact hu.1
      have hn : ω ∉ runA X R u.toNNReal := fun hh => hω (runA_anti hle hh)
      simp [Gθ, th, ind_not_mem hn]
    rw [h0, add_zero]
  have hall : ∀ᵐ ω ∂P, ∀ i j, ω ∈ A →
      ito P F W j (Hθ s X R i j) t ω = ito P F W j (Hθ s X R i j) a ω := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact hito i
  filter_upwards [hall] with ω hω hωA
  ext i
  simp only [Zp]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun j _ => hω i j hωA
  · exact hdrift i ω hωA

/-- **exit event**: if the path leaves the ball of radius `R` before `T`, then either it started
outside, or the localized (frozen) process ends on or outside the sphere. -/
theorem PicHyp.exit_sub (h : PicHyp P F W ξ s b K0 L) {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X)
    (hXf : ∀ᵐ ω ∂P, ∀ t, X t ω = step P F W ξ s b X t ω) (R : ℝ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ω ∉ runA X R T → R < ‖ξ ω‖ ∨ R ≤ ‖Zp P F W ξ s b X R T ω‖ := by
  classical
  obtain ⟨S0, hSc0, hSd0⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  set S : Set ℝ≥0 := insert 0 (insert T S0) with hSdef
  have hSc : S.Countable := (hSc0.insert T).insert 0
  have hSd : Dense S := hSd0.mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
  set Z := Zp P F W ξ s b X R with hZdef
  have hZ := h.Zp_CA hX R
  have hb : ∀ᵐ ω ∂P, ∀ q ∈ S, ω ∈ runA X R q → Z q ω = X q ω :=
    (ae_ball_iff hSc).2 fun q _ => h.Zp_eq hX hXf R q
  have hc : ∀ᵐ ω ∂P, ∀ q ∈ S, ∀ q' ∈ S, q ≤ q' → ω ∉ runA X R q → Z q' ω = Z q ω :=
    (ae_ball_iff hSc).2 fun q _ => (ae_ball_iff hSc).2 fun q' _ => by
      by_cases hqq : q ≤ q'
      · filter_upwards [Mb_frozen h hX R hqq] with ω hω _ h2 using hω h2
      · exact ae_of_all _ fun ω h1 => absurd h1 hqq
  filter_upwards [Mb_X0 h hX hXf, hb, hc] with ω h0 hbω hcω hωT
  by_cases hx0 : ‖X 0 ω‖ ≤ R
  swap
  · left; rw [← h0]; exact lt_of_not_ge hx0
  right
  set U : Set ℝ≥0 := {u | ω ∈ runA X R u} with hUdef
  have h0U : (0:ℝ≥0) ∈ U := fun v hv => by rw [nonpos_iff_eq_zero.1 hv]; exact hx0
  have hUT : ∀ u ∈ U, u < T := fun u hu => lt_of_not_ge fun hTu => hωT (runA_anti hTu hu)
  have hbdd : BddAbove U := ⟨T, fun u hu => (hUT u hu).le⟩
  set τ := sSup U with hτdef
  have hclosed : IsClosed {v : ℝ≥0 | ‖X v ω‖ ≤ R} :=
    isClosed_le (continuous_norm.comp (hX.cont ω)) continuous_const
  have hτU : τ ∈ U := by
    intro v hv
    rcases eq_or_lt_of_le hv with hvτ | hvτ
    · rw [hvτ]
      rcases eq_zero_or_pos τ with hτ0 | hτ0
      · rw [hτ0]; exact hx0
      · have hsub : Set.Iio τ ⊆ {v | ‖X v ω‖ ≤ R} := fun w hw => by
          obtain ⟨u, hu, hwu⟩ := exists_lt_of_lt_csSup ⟨0, h0U⟩ hw
          exact hu w hwu.le
        have := closure_minimal hsub hclosed
        rw [_root_.closure_Iio' (a := τ) ⟨0, hτ0⟩] at this
        exact this (le_refl τ)
    · obtain ⟨u, hu, hvu⟩ := exists_lt_of_lt_csSup ⟨0, h0U⟩ hvτ
      exact hu v hvu.le
  have hτT : τ < T := hUT τ hτU
  have hXτ : R ≤ ‖X τ ω‖ := by
    by_contra hlt
    have hlt' := not_le.1 hlt
    have hopen : IsOpen {v : ℝ≥0 | ‖X v ω‖ < R} :=
      isOpen_lt (continuous_norm.comp (hX.cont ω)) continuous_const
    obtain ⟨u, hτu, hsub⟩ := exists_Ico_subset_of_mem_nhds (hopen.mem_nhds hlt') ⟨T, hτT⟩
    obtain ⟨u', hτu', hu'u⟩ := exists_between hτu
    have hu'U : u' ∈ U := by
      intro v hv
      by_cases hvτ : v ≤ τ
      · exact hτU v hvτ
      · exact (hsub ⟨(not_le.1 hvτ).le, hv.trans_lt hu'u⟩).le
    exact absurd (le_csSup hbdd hu'U) (not_le.2 hτu')
  have hZXτ : Z τ ω = X τ ω := by
    rcases eq_zero_or_pos τ with hτ0 | hτ0
    · have h0A : ω ∈ runA X R 0 := by rw [← hτ0]; exact hτU
      rw [hτ0]; exact hbω 0 (Set.mem_insert _ _) h0A
    · have hcl : IsClosed {v : ℝ≥0 | Z v ω = X v ω} := isClosed_eq (hZ.cont ω) (hX.cont ω)
      have hsub : Set.Iio τ ∩ S ⊆ {v | Z v ω = X v ω} := fun q hq =>
        hbω q hq.2 (runA_anti hq.1.le hτU)
      have h1 : closure (Set.Iio τ) ⊆ {v | Z v ω = X v ω} :=
        closure_minimal ((hSd.open_subset_closure_inter isOpen_Iio).trans
          (closure_minimal hsub hcl)) hcl
      rw [_root_.closure_Iio' (a := τ) ⟨0, hτ0⟩] at h1
      exact h1 (le_refl τ)
  have hZT : Z T ω = Z τ ω := by
    have hTS : T ∈ S := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    have hcl : IsClosed {v : ℝ≥0 | Z v ω = Z T ω} := isClosed_eq (hZ.cont ω) continuous_const
    have hsub : Set.Ioo τ T ∩ S ⊆ {v | Z v ω = Z T ω} := fun q hq => by
      have hqU : ω ∉ runA X R q := fun hh =>
        not_le.2 hq.1.1 (le_csSup hbdd (show q ∈ U from hh))
      exact (hcω q hq.2 T hTS hq.1.2.le hqU).symm
    have h1 : closure (Set.Ioo τ T) ⊆ {v | Z v ω = Z T ω} :=
      closure_minimal ((hSd.open_subset_closure_inter isOpen_Ioo).trans
        (closure_minimal hsub hcl)) hcl
    rw [closure_Ioo hτT.ne] at h1
    exact (h1 ⟨le_refl τ, hτT.le⟩).symm
  rw [hZT, hZXτ]
  exact hXτ

end Mb

end SXI
-- ===== N =====

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false

namespace SXI
open EthierKurtz

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

/-- coordinatewise clamp to the cube `[-N, N]^d`. -/
noncomputable def clampN (N : ℝ) (x : SDEState d) : SDEState d :=
  WithLp.toLp 2 (fun i => max (-N) (min N (x i)))

/-- truncated diffusion coefficient. -/
noncomputable def sTr (σ : ℝ≥0 × SDEState d → SDEDiffusion d) (N : ℕ) :
    ℝ≥0 × SDEState d → SDEDiffusion d := fun z => σ (min z.1 (N : ℝ≥0), clampN N z.2)

/-- truncated drift coefficient. -/
noncomputable def bTr (b : ℝ≥0 × SDEState d → SDEState d) (N : ℕ) :
    ℝ≥0 × SDEState d → SDEState d := fun z => b (min z.1 (N : ℝ≥0), clampN N z.2)

theorem clampN_apply (N : ℝ) (x : SDEState d) (i : Fin d) :
    clampN N x i = max (-N) (min N (x i)) := by simp [clampN]

theorem N_clamp_coord_lip (N a b : ℝ) :
    |max (-N) (min N a) - max (-N) (min N b)| ≤ |a - b| := by
  have h1 := le_abs_self (a - b)
  have h2 := neg_abs_le (a - b)
  rw [abs_le]
  constructor <;> (simp only [max_def, min_def]; split_ifs <;> linarith)

theorem N_clamp_eq {N : ℝ} {x : SDEState d} (hx : ‖x‖ ≤ N) : clampN N x = x := by
  ext i
  rw [clampN_apply]
  have := (abs_coord_le x i).trans hx
  rw [abs_le] at this
  rw [min_eq_right this.2, max_eq_right this.1]

theorem N_abs_clamp_le {N : ℝ} (hN : 0 ≤ N) (x : SDEState d) (i : Fin d) : |clampN N x i| ≤ N := by
  rw [clampN_apply, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem N_norm_clamp_le {N : ℝ} (hN : 0 ≤ N) (x : SDEState d) : ‖clampN N x‖ ≤ d * N := by
  refine (norm_le_sum_abs _).trans ?_
  calc ∑ i, |clampN N x i| ≤ ∑ _i : Fin d, N := Finset.sum_le_sum fun i _ => N_abs_clamp_le hN x i
    _ = d * N := by simp

theorem N_clamp_lip (N : ℝ) (x y : SDEState d) : ‖clampN N x - clampN N y‖ ≤ ‖x - y‖ := by
  have hsq : ‖clampN N x - clampN N y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sq_state, norm_sq_state]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [PiLp.sub_apply, PiLp.sub_apply, clampN_apply, clampN_apply, sq_le_sq]
    exact N_clamp_coord_lip N (x i) (y i)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

theorem N_clamp_cont (N : ℝ) : Continuous (clampN (d := d) N) := by
  unfold clampN; fun_prop

theorem N_arg_meas (N : ℕ) :
    Measurable (fun z : ℝ≥0 × SDEState d => (min z.1 (N : ℝ≥0), clampN (N : ℝ) z.2)) :=
  (measurable_fst.min measurable_const).prodMk ((N_clamp_cont (N : ℝ)).measurable.comp measurable_snd)

theorem trunc_agree (σ : ℝ≥0 × SDEState d → SDEDiffusion d) (b : ℝ≥0 × SDEState d → SDEState d)
    (N : ℕ) {u : ℝ≥0} (hu : u ≤ N) {x : SDEState d} (hx : ‖x‖ ≤ N) :
    sTr σ N (u, x) = σ (u, x) ∧ bTr b N (u, x) = b (u, x) := by
  simp only [sTr, bTr, min_eq_left hu, N_clamp_eq hx, and_self]

theorem trunc_pic {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → MeasurableSpace Ω}
    {W : ℝ≥0 → Ω → SDEState d} {ξ : Ω → SDEState d}
    (hFm : Monotone F) (hFle : ∀ t, F t ≤ mΩ)
    (hnull : ∀ N, MeasurableSet N → P N = 0 → MeasurableSet[F 0] N)
    (hW : ∀ j, IsFBM P F (Wc W j)) (hξm : Measurable[F 0] ξ)
    {σ : ℝ≥0 × SDEState d → SDEDiffusion d} {b : ℝ≥0 × SDEState d → SDEState d}
    (hσmeas : Measurable σ) (hbmeas : Measurable b)
    (hlocal : ∀ K : Set (ℝ≥0 × SDEState d), IsCompact K →
      ∃ C : ℝ, ∀ z ∈ K, ‖σ z‖ ≤ C ∧ ‖b z‖ ≤ C)
    (hlip : ∀ T : ℝ≥0, 0 < T → ∀ n : ℕ, 1 ≤ n → ∃ K : ℝ,
      ∀ t : ℝ≥0, t ≤ T → ∀ x y : SDEState d,
        ‖x‖ ≤ n → ‖y‖ ≤ n →
        max ‖σ (t, x) - σ (t, y)‖ ‖b (t, x) - b (t, y)‖ ≤ K * ‖x - y‖)
    (N : ℕ) (hN : 1 ≤ N) : ∃ K0 L : ℝ, PicHyp P F W ξ (sTr σ N) (bTr b N) K0 L := by
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨C, hC⟩ := hlocal (Set.Icc 0 (N : ℝ≥0) ×ˢ Metric.closedBall 0 (d * N))
    (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hmem : ∀ z : ℝ≥0 × SDEState d, (min z.1 (N : ℝ≥0), clampN (N : ℝ) z.2) ∈
      Set.Icc 0 (N : ℝ≥0) ×ˢ Metric.closedBall 0 (d * N) := fun z =>
    ⟨⟨bot_le, min_le_right _ _⟩, mem_closedBall_zero_iff.2 (N_norm_clamp_le hN0 _)⟩
  have hNpos : (0 : ℝ≥0) < (N : ℝ≥0) := by exact_mod_cast hN
  obtain ⟨K, hK⟩ := hlip (N : ℝ≥0) hNpos (d * N + 1) (by omega)
  have hlip' : ∀ (t : ℝ≥0) (x y : SDEState d),
      max ‖σ (min t N, clampN N x) - σ (min t N, clampN N y)‖
        ‖b (min t N, clampN N x) - b (min t N, clampN N y)‖ ≤ max K 0 * ‖x - y‖ := by
    intro t x y
    have hb : ∀ z : SDEState d, ‖clampN (N : ℝ) z‖ ≤ ((d * N + 1 : ℕ) : ℝ) := fun z => by
      have := N_norm_clamp_le hN0 z
      push_cast; linarith
    refine (hK _ (min_le_right _ _) _ _ (hb x) (hb y)).trans ?_
    calc K * ‖clampN (N : ℝ) x - clampN N y‖ ≤ max K 0 * ‖clampN (N : ℝ) x - clampN N y‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max K 0 * ‖x - y‖ := mul_le_mul_of_nonneg_left (N_clamp_lip _ _ _) (le_max_right _ _)
  refine ⟨max C 0, max K 0, ⟨hFm, hFle, hnull, hW, hξm, hσmeas.comp (N_arg_meas N),
    hbmeas.comp (N_arg_meas N), le_max_right _ _, le_max_right _ _, fun z => ?_, fun z => ?_,
    fun t x y => ?_, fun t x y => ?_⟩⟩
  · exact ((hC _ (hmem z)).1).trans (le_max_left _ _)
  · exact ((hC _ (hmem z)).2).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (hlip' t x y)
  · exact (le_max_right _ _).trans (hlip' t x y)

end SXI
-- ===== Q =====

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false

namespace SXI
open EthierKurtz

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

/-- Markov's inequality for a square. -/
theorem Q_markov {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Integrable (fun ω => f ω ^ 2) P) {R : ℝ} (hR : 0 < R) :
    P {ω | R ≤ |f ω|} ≤ ENNReal.ofReal ((∫ ω, f ω ^ 2 ∂P) / R ^ 2) := by
  have hsub : {ω | R ≤ |f ω|} ⊆ {ω | R ^ 2 ≤ f ω ^ 2} := fun ω hω => by
    simp only [Set.mem_setOf_eq] at hω ⊢
    have := pow_le_pow_left₀ hR.le hω 2
    rwa [sq_abs] at this
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) hf _

/-- a.s. equality at each time on an antitone family of events upgrades to all times,
for processes with continuous paths. -/
theorem Q_ae_forall {β : Type*} [TopologicalSpace β] [T2Space β] {P : Measure Ω}
    {Y Z : ℝ≥0 → Ω → β} (hY : ∀ ω, Continuous fun t => Y t ω) (hZ : ∀ ω, Continuous fun t => Z t ω)
    {A : ℝ≥0 → Set Ω} (hA : ∀ s t, s ≤ t → A t ⊆ A s)
    (h : ∀ t, ∀ᵐ ω ∂P, ω ∈ A t → Y t ω = Z t ω) : ∀ᵐ ω ∂P, ∀ t, ω ∈ A t → Y t ω = Z t ω := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hS' : (insert 0 S).Countable := hSc.insert 0
  have : ∀ᵐ ω ∂P, ∀ q ∈ insert 0 S, ω ∈ A q → Y q ω = Z q ω := (ae_ball_iff hS').2 fun q _ => h q
  filter_upwards [this] with ω hω t ht
  rcases eq_zero_or_pos t with rfl | htp
  · exact hω 0 (Set.mem_insert _ _) ht
  · have hC : IsClosed {u : ℝ≥0 | Y u ω = Z u ω} := isClosed_eq (hY ω) (hZ ω)
    have h1 : Set.Iio t ∩ S ⊆ {u : ℝ≥0 | Y u ω = Z u ω} := fun u hu =>
      hω u (Set.mem_insert_of_mem _ hu.2) (hA u t hu.1.le ht)
    have h2 : closure (Set.Iio t) ⊆ {u : ℝ≥0 | Y u ω = Z u ω} :=
      closure_minimal ((hSd.open_subset_closure_inter isOpen_Iio).trans
        (closure_minimal h1 hC)) hC
    have hne : (Set.Iio t).Nonempty := ⟨0, htp⟩
    rw [closure_Iio' hne] at h2
    exact h2 (le_refl t)

section Glue

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- the glued process: the (eventually constant) limit of the levels, `0` on a null set. -/
noncomputable def glue (Xn : ℕ → ℝ≥0 → Ω → E) (Nul : Set Ω) : ℝ≥0 → Ω → E := by
  classical
  exact fun t ω => if ω ∈ Nul then 0 else limUnder atTop (fun M => Xn M t ω)

theorem glue_eq {Xn : ℕ → ℝ≥0 → Ω → E} {Nul : Set Ω} {t : ℝ≥0} {ω : Ω} (hω : ω ∉ Nul) {N0 : ℕ}
    (h : ∀ M ≥ N0, Xn M t ω = Xn N0 t ω) : glue Xn Nul t ω = Xn N0 t ω := by
  classical
  simp only [glue, hω, if_false]
  exact (tendsto_atTop_of_eventually_const h).limUnder_eq

open Classical in
theorem glue_tendsto {Xn : ℕ → ℝ≥0 → Ω → E} {Nul : Set Ω}
    (hev : ∀ ω ∉ Nul, ∀ T : ℕ, ∃ N0, ∀ M ≥ N0, ∀ t ≤ (T : ℝ≥0), Xn M t ω = Xn N0 t ω)
    (t : ℝ≥0) (ω : Ω) :
    Tendsto (fun M => if ω ∈ Nul then 0 else Xn M t ω) atTop (𝓝 (glue Xn Nul t ω)) := by
  classical
  by_cases hω : ω ∈ Nul
  · simp only [glue, hω, if_true]; exact tendsto_const_nhds
  · obtain ⟨N0, hN0⟩ := hev ω hω ⌈t⌉₊
    have h := fun M (hM : M ≥ N0) => hN0 M hM t (Nat.le_ceil t)
    rw [glue_eq hω h]
    simp only [hω, if_false]
    exact tendsto_atTop_of_eventually_const h

theorem glue_cont {Xn : ℕ → ℝ≥0 → Ω → E} {Nul : Set Ω}
    (hc : ∀ n ω, Continuous fun t => Xn n t ω)
    (hev : ∀ ω ∉ Nul, ∀ T : ℕ, ∃ N0, ∀ M ≥ N0, ∀ t ≤ (T : ℝ≥0), Xn M t ω = Xn N0 t ω)
    (ω : Ω) : Continuous fun t => glue Xn Nul t ω := by
  classical
  by_cases hω : ω ∈ Nul
  · simp only [glue, hω, if_true]; exact continuous_const
  · refine continuous_iff_continuousAt.2 fun t0 => ?_
    obtain ⟨N0, hN0⟩ := hev ω hω (⌈t0⌉₊ + 1)
    refine ((hc N0 ω).continuousAt).congr ?_
    have hnhds : {t : ℝ≥0 | t < ((⌈t0⌉₊ + 1 : ℕ) : ℝ≥0)} ∈ 𝓝 t0 := by
      refine (isOpen_lt continuous_id continuous_const).mem_nhds ?_
      show t0 < ((⌈t0⌉₊ + 1 : ℕ) : ℝ≥0)
      exact (Nat.le_ceil t0).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    filter_upwards [hnhds] with t ht
    exact (glue_eq hω fun M hM => hN0 M hM t (le_of_lt ht)).symm

theorem glue_meas {m : MeasurableSpace Ω} {Xn : ℕ → ℝ≥0 → Ω → E} {Nul : Set Ω}
    (hNul : MeasurableSet[m] Nul) {t : ℝ≥0} (hXn : ∀ n, Measurable[m] (Xn n t))
    (hev : ∀ ω ∉ Nul, ∀ T : ℕ, ∃ N0, ∀ M ≥ N0, ∀ t ≤ (T : ℝ≥0), Xn M t ω = Xn N0 t ω) :
    Measurable[m] (glue Xn Nul t) := by
  classical
  letI := m
  exact measurable_of_tendsto_metrizable
    (f := fun M ω => if ω ∈ Nul then 0 else Xn M t ω)
    (fun M => Measurable.ite hNul (measurable_const (a := (0:E))) (hXn M))
    (tendsto_pi_nhds.2 (glue_tendsto hev t))

end Glue

section NE

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ≥0 → MeasurableSpace Ω}
  {W : ℝ≥0 → Ω → SDEState d} {ξ : Ω → SDEState d}
  {s : ℝ≥0 × SDEState d → SDEDiffusion d} {b : ℝ≥0 × SDEState d → SDEState d} {K0 L : ℝ}

/-- **non-explosion estimate**. -/
theorem PicHyp.nonexp (h : PicHyp P F W ξ s b K0 L) {X : ℝ≥0 → Ω → SDEState d} (hX : CA F X)
    (hXf : ∀ᵐ ω ∂P, ∀ t, X t ω = step P F W ξ s b X t ω)
    (hξ2 : Integrable (fun ω => ‖ξ ω‖ ^ 2) P) {T : ℝ≥0} {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hgs : ∀ u ≤ T, ∀ x : SDEState d, ‖x‖ ≤ R → ‖s (u, x)‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2))
    (hgb : ∀ u ≤ T, ∀ x : SDEState d, ‖x‖ ≤ R → inner ℝ x (b (u, x)) ≤ K * (1 + ‖x‖ ^ 2)) :
    P (runA X R T)ᶜ ≤ ENNReal.ofReal ((∫ ω, ‖ξ ω‖ ^ 2 ∂P) / R ^ 2) +
      ENNReal.ofReal (Γd d K T (∫ ω, ‖ξ ω‖ ^ 2 ∂P) / R ^ 2) := by
  obtain ⟨hZi, hZb⟩ := h.Zp_energy hX hXf hξ2 hK hgs hgb (le_refl T)
  have hsub : (runA X R T)ᶜ ≤ᵐ[P] ({ω | R ≤ |‖ξ ω‖|} ∪ {ω | R ≤ |‖Zp P F W ξ s b X R T ω‖|} : Set Ω) := by
    filter_upwards [h.exit_sub hX hXf R T] with ω hω hmem
    rcases hω hmem with h1 | h1
    · exact Or.inl (by simp only [Set.mem_setOf_eq, abs_norm]; exact h1.le)
    · exact Or.inr (by simp only [Set.mem_setOf_eq, abs_norm]; exact h1)
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact Q_markov (f := fun ω => ‖ξ ω‖) hξ2 hR
  · refine (Q_markov (f := fun ω => ‖Zp P F W ξ s b X R T ω‖) hZi hR).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr

end NE

section Main

/-- the hypotheses of the strong existence theorem. -/
structure MainHyp (P : Measure Ω) (σ : ℝ≥0 × SDEState d → SDEDiffusion d)
    (b : ℝ≥0 × SDEState d → SDEState d) (W : ℝ≥0 → Ω → SDEState d) (ξ : Ω → SDEState d) :
    Prop where
  σm : Measurable σ
  bm : Measurable b
  loc : ∀ K : Set (ℝ≥0 × SDEState d), IsCompact K → ∃ C : ℝ, ∀ z ∈ K, ‖σ z‖ ≤ C ∧ ‖b z‖ ≤ C
  growth : ∀ T : ℝ≥0, 0 < T → ∃ K : ℝ, ∀ t : ℝ≥0, t ≤ T → ∀ x : SDEState d,
    ‖σ (t, x)‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2) ∧ inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2)
  lip : ∀ T : ℝ≥0, 0 < T → ∀ n : ℕ, 1 ≤ n → ∃ K : ℝ, ∀ t : ℝ≥0, t ≤ T → ∀ x y : SDEState d,
    ‖x‖ ≤ n → ‖y‖ ≤ n → max ‖σ (t, x) - σ (t, y)‖ ‖b (t, x) - b (t, y)‖ ≤ K * ‖x - y‖
  hW : IsStandardBrownian P W
  ξm : Measurable ξ
  indep : IndepFun ξ (fun ω t => W t ω) P
  sec : Integrable (fun ω => ‖ξ ω‖ ^ 2) P

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {σ : ℝ≥0 × SDEState d → SDEDiffusion d} {b : ℝ≥0 × SDEState d → SDEState d}
  {W : ℝ≥0 → Ω → SDEState d} {ξ : Ω → SDEState d}

theorem MainHyp.levels (H : MainHyp P σ b W ξ) :
    ∃ (Xn : ℕ → ℝ≥0 → Ω → SDEState d) (K0 Ln : ℕ → ℝ),
      (∀ N, PicHyp P (gSig P W ξ) W ξ (sTr σ (N + 1)) (bTr b (N + 1)) (K0 N) (Ln N)) ∧
      (∀ N, CA (gSig P W ξ) (Xn N)) ∧
      (∀ N, ∀ᵐ ω ∂P, ∀ t, Xn N t ω =
        step P (gSig P W ξ) W ξ (sTr σ (N + 1)) (bTr b (N + 1)) (Xn N) t ω) := by
  have hFm : Monotone (gSig P W ξ) := fun s t hst => gSig_mono P W ξ hst
  have hFle : ∀ t, gSig P W ξ t ≤ mΩ := gSig_le P H.hW.1 H.ξm
  have hnull : ∀ N, MeasurableSet N → P N = 0 → MeasurableSet[gSig P W ξ 0] N :=
    fun N hN h0 => null_measurable_gSig P W ξ 0 hN h0
  have hWF : ∀ j, IsFBM P (gSig P W ξ) (Wc W j) := fun j => isFBM_gSig H.hW H.ξm H.indep j
  have hξF : Measurable[gSig P W ξ 0] ξ := xi_measurable_gSig P W ξ 0
  have hex : ∀ N : ℕ, ∃ (K0 Ln : ℝ) (X : ℝ≥0 → Ω → SDEState d),
      PicHyp P (gSig P W ξ) W ξ (sTr σ (N + 1)) (bTr b (N + 1)) K0 Ln ∧
      CA (gSig P W ξ) X ∧
      ∀ᵐ ω ∂P, ∀ t, X t ω = step P (gSig P W ξ) W ξ (sTr σ (N + 1)) (bTr b (N + 1)) X t ω := by
    intro N
    obtain ⟨K0, Ln, hP⟩ := trunc_pic hFm hFle hnull hWF hξF H.σm H.bm H.loc H.lip (N + 1)
      (Nat.le_add_left 1 N)
    obtain ⟨X, hX, hconv⟩ := hP.limit
    exact ⟨K0, Ln, X, hP, hX, hP.fixed hX hconv⟩
  choose K0 Ln Xn hP hX hfix using hex
  exact ⟨Xn, K0, Ln, hP, hX, hfix⟩

/-- consistency of the levels up to the exit time of the ball of radius `N + 1`. -/
theorem Q_consist {Xn : ℕ → ℝ≥0 → Ω → SDEState d} {K0 Ln : ℕ → ℝ}
    (hP : ∀ N, PicHyp P (gSig P W ξ) W ξ (sTr σ (N + 1)) (bTr b (N + 1)) (K0 N) (Ln N))
    (hX : ∀ N, CA (gSig P W ξ) (Xn N))
    (hfix : ∀ N, ∀ᵐ ω ∂P, ∀ t, Xn N t ω =
      step P (gSig P W ξ) W ξ (sTr σ (N + 1)) (bTr b (N + 1)) (Xn N) t ω)
    {N M : ℕ} (hNM : N ≤ M) :
    ∀ᵐ ω ∂P, ∀ t ≤ ((N + 1 : ℕ) : ℝ≥0), (∀ u ≤ t, ‖Xn N u ω‖ ≤ ((N + 1 : ℕ) : ℝ)) →
      Xn N t ω = Xn M t ω := by
  refine consist (hP N) (hP M) (hX N) (hX M) (hfix N) (hfix M) fun u hu x hx => ?_
  have hNM' : ((N + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hNM
  have hNM'' : ((N + 1 : ℕ) : ℝ≥0) ≤ ((M + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.succ_le_succ hNM
  obtain ⟨h1, h2⟩ := trunc_agree σ b (N + 1) hu hx
  obtain ⟨h3, h4⟩ := trunc_agree σ b (M + 1) (hu.trans hNM'') (hx.trans hNM')
  exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩

/-- non-explosion of the levels. -/
theorem Q_nonexp (H : MainHyp P σ b W ξ) {Xn : ℕ → ℝ≥0 → Ω → SDEState d} {K0 Ln : ℕ → ℝ}
    (hP : ∀ N, PicHyp P (gSig P W ξ) W ξ (sTr σ (N + 1)) (bTr b (N + 1)) (K0 N) (Ln N))
    (hX : ∀ N, CA (gSig P W ξ) (Xn N))
    (hfix : ∀ N, ∀ᵐ ω ∂P, ∀ t, Xn N t ω =
      step P (gSig P W ξ) W ξ (sTr σ (N + 1)) (bTr b (N + 1)) (Xn N) t ω) (T : ℕ) :
    Tendsto (fun N => P (runA (Xn N) ((N + 1 : ℕ) : ℝ) (T : ℝ≥0))ᶜ) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := H.growth (max (T : ℝ≥0) 1) (lt_max_of_lt_right one_pos)
  have hK0 : 0 ≤ K := by
    have := (hK 0 bot_le 0).1
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_one] at this
    exact (sq_nonneg _).trans this
  set E : ℝ := ∫ ω, ‖ξ ω‖ ^ 2 ∂P
  set G : ℝ := Γd d K (T : ℝ≥0) E
  have hbound : ∀ N ≥ T, P (runA (Xn N) ((N + 1 : ℕ) : ℝ) (T : ℝ≥0))ᶜ ≤
      ENNReal.ofReal (E / ((N + 1 : ℕ) : ℝ) ^ 2) + ENNReal.ofReal (G / ((N + 1 : ℕ) : ℝ) ^ 2) := by
    intro N hN
    have hTN : (T : ℝ≥0) ≤ ((N + 1 : ℕ) : ℝ≥0) := by exact_mod_cast hN.trans (Nat.le_succ N)
    refine (hP N).nonexp (hX N) (hfix N) H.sec (by positivity) hK0 (fun u hu x hx => ?_)
      (fun u hu x hx => ?_)
    · rw [(trunc_agree σ b (N + 1) (hu.trans hTN) hx).1]
      exact (hK u (hu.trans (le_max_left _ _)) x).1
    · rw [(trunc_agree σ b (N + 1) (hu.trans hTN) hx).2]
      exact (hK u (hu.trans (le_max_left _ _)) x).2
  have hlim : ∀ c : ℝ, Tendsto (fun N : ℕ => ENNReal.ofReal (c / ((N + 1 : ℕ) : ℝ) ^ 2)) atTop
      (𝓝 0) := by
    intro c
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact h1.const_div_atTop c |>.congr fun N => rfl
  have := (hlim E).add (hlim G)
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this
    (Eventually.of_forall fun N => bot_le) (eventually_atTop.2 ⟨T, hbound⟩)

theorem Q_path_bdd (H : MainHyp P σ b W ξ) {x : ℝ≥0 → SDEState d} (hx : Continuous x) (T : ℝ≥0) :
    ∃ C : ℝ, ∀ u ≤ T, ‖σ (u, x u)‖ ≤ C ∧ ‖b (u, x u)‖ ≤ C := by
  obtain ⟨C, hC⟩ := H.loc ((fun u => (u, x u)) '' Set.Icc 0 T)
    (isCompact_Icc.image (continuous_id.prodMk hx))
  exact ⟨C, fun u hu => hC _ ⟨u, ⟨bot_le, hu⟩, rfl⟩⟩

theorem measurable_vec2 {m : MeasurableSpace Ω} {f : Fin d × Fin d → Ω → ℝ}
    (hf : ∀ p, Measurable[m] (f p)) :
    Measurable[m] (fun ω => (WithLp.toLp 2 (fun p => f p ω) : SDEDiffusion d)) := by
  letI := m
  exact (MeasurableEquiv.toLp 2 (Fin d × Fin d → ℝ)).measurable.comp (measurable_pi_lambda _ hf)

theorem continuous_vec2 {f : Fin d × Fin d → ℝ≥0 → ℝ} (hf : ∀ p, Continuous (f p)) :
    Continuous (fun t => (WithLp.toLp 2 (fun p => f p t) : SDEDiffusion d)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi hf)

section Good

variable (P W ξ σ b)

/-- the Itô integrals of the levels. -/
noncomputable def itoN (Xn : ℕ → ℝ≥0 → Ω → SDEState d) (N : ℕ) (i j : Fin d) : ℝ≥0 → Ω → ℝ :=
  ito P (gSig P W ξ) W j (Hs (sTr σ (N + 1)) (Xn N) i j)

/-- the good event of the gluing construction. -/
def Good (Xn : ℕ → ℝ≥0 → Ω → SDEState d) (ω : Ω) : Prop :=
  (∀ N M, N ≤ M → ∀ t ≤ ((N + 1 : ℕ) : ℝ≥0), (∀ u ≤ t, ‖Xn N u ω‖ ≤ ((N + 1 : ℕ) : ℝ)) →
    Xn N t ω = Xn M t ω) ∧
  (∀ T : ℕ, ∃ N ≥ T, ω ∈ runA (Xn N) ((N + 1 : ℕ) : ℝ) (T : ℝ≥0)) ∧
  (∀ N M, N ≤ M → ∀ (i j : Fin d) (t : ℝ≥0), t ≤ ((N + 1 : ℕ) : ℝ≥0) →
    ω ∈ runA (Xn N) ((N + 1 : ℕ) : ℝ) t → itoN P σ W ξ Xn M i j t ω = itoN P σ W ξ Xn N i j t ω) ∧
  (∀ N t, Xn N t ω = step P (gSig P W ξ) W ξ (sTr σ (N + 1)) (bTr b (N + 1)) (Xn N) t ω) ∧
  (∀ N (i j : Fin d), itoN P σ W ξ Xn N i j 0 ω = 0)

variable {P W ξ σ b}

theorem Q_good (H : MainHyp P σ b W ξ) {Xn : ℕ → ℝ≥0 → Ω → SDEState d} {K0 Ln : ℕ → ℝ}
    (hP : ∀ N, PicHyp P (gSig P W ξ) W ξ (sTr σ (N + 1)) (bTr b (N + 1)) (K0 N) (Ln N))
    (hX : ∀ N, CA (gSig P W ξ) (Xn N))
    (hfix : ∀ N, ∀ᵐ ω ∂P, ∀ t, Xn N t ω =
      step P (gSig P W ξ) W ξ (sTr σ (N + 1)) (bTr b (N + 1)) (Xn N) t ω) :
    ∀ᵐ ω ∂P, Good P σ b W ξ Xn ω := by
  set G1 : Ω → Prop := fun ω => ∀ N M, N ≤ M → ∀ t ≤ ((N + 1 : ℕ) : ℝ≥0),
    (∀ u ≤ t, ‖Xn N u ω‖ ≤ ((N + 1 : ℕ) : ℝ)) → Xn N t ω = Xn M t ω with hG1
  have g1 : ∀ᵐ ω ∂P, G1 ω := by
    rw [hG1, ae_all_iff]; intro N; rw [ae_all_iff]; intro M
    by_cases hNM : N ≤ M
    · filter_upwards [Q_consist hP hX hfix hNM] with ω hω _
      exact hω
    · exact Eventually.of_forall fun ω h => absurd h hNM
  have g2 : ∀ᵐ ω ∂P, ∀ T : ℕ, ∃ N ≥ T, ω ∈ runA (Xn N) ((N + 1 : ℕ) : ℝ) (T : ℝ≥0) := by
    rw [ae_all_iff]; intro T
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto (Q_nonexp H hP hX hfix T)
      (eventually_atTop.2 ⟨T, fun N hN => measure_mono fun ω hω h => hω ⟨N, hN, h⟩⟩)) bot_le
  set B1 : Set Ω := (toMeasurable P {ω | ¬ G1 ω})ᶜ with hB1
  have hB1m : MeasurableSet B1 := (measurableSet_toMeasurable _ _).compl
  have hB1a : ∀ᵐ ω ∂P, ω ∈ B1 := by
    rw [hB1]
    have : P (toMeasurable P {ω | ¬ G1 ω}) = 0 := by
      rw [measure_toMeasurable]; exact ae_iff.1 g1
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with ω hω using hω
  have hB1g : ∀ ω ∈ B1, G1 ω := fun ω hω => by
    by_contra hc; exact hω (subset_toMeasurable _ _ hc)
  have g3 : ∀ᵐ ω ∂P, ∀ N M, N ≤ M → ∀ (i j : Fin d) (t : ℝ≥0), t ≤ ((N + 1 : ℕ) : ℝ≥0) →
      ω ∈ runA (Xn N) ((N + 1 : ℕ) : ℝ) t →
        itoN P σ W ξ Xn M i j t ω = itoN P σ W ξ Xn N i j t ω := by
    rw [ae_all_iff]; intro N; rw [ae_all_iff]; intro M
    by_cases hNM : N ≤ M
    swap
    · exact Eventually.of_forall fun ω h => absurd h hNM
    have hNM' : ((N + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hNM
    have hNM'' : ((N + 1 : ℕ) : ℝ≥0) ≤ ((M + 1 : ℕ) : ℝ≥0) := by
      exact_mod_cast Nat.succ_le_succ hNM
    have hij : ∀ i j : Fin d, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ω ∈ {ω | t ≤ ((N + 1 : ℕ) : ℝ≥0)} ∩ runA (Xn N) ((N + 1 : ℕ) : ℝ) t ∩ B1 →
        itoN P σ W ξ Xn M i j t ω = itoN P σ W ξ Xn N i j t ω := by
      intro i j
      refine Q_ae_forall ((hP M).itoS (hX M) i j).cont ((hP N).itoS (hX N) i j).cont
        (fun s t hst ω hω => ⟨⟨hst.trans hω.1.1, runA_anti hst hω.1.2⟩, hω.2⟩) fun t => ?_
      have hA : MeasurableSet ({ω | t ≤ ((N + 1 : ℕ) : ℝ≥0)} ∩ runA (Xn N) ((N + 1 : ℕ) : ℝ) t ∩ B1) :=
        ((MeasurableSet.const _).inter ((hP N).Fle t _ (runA_meas (hP N).Fm (hX N) _ t))).inter hB1m
      refine ((hP M).itoS (hX M) i j).local ((hP M).W j) ((hP N).itoS (hX N) i j)
        (Hs_prog (hP M).Fm (hX M) (hP M).sm i j) (Hs_prog (hP N).Fm (hX N) (hP N).sm i j)
        (hP M).hK0 (hP N).hK0 (Hs_bdd (hP M).sC i j) (Hs_bdd (hP N).sC i j) hA ?_
      intro ω hω u hu
      obtain ⟨⟨htN, hωA⟩, hωB⟩ := hω
      have htN' : t ≤ ((N + 1 : ℕ) : ℝ≥0) := htN
      have e1 : Xn N u ω = Xn M u ω :=
        hB1g ω hωB N M hNM u (hu.trans htN') fun v hv => hωA v (hv.trans hu)
      have hxN : ‖Xn N u ω‖ ≤ ((N + 1 : ℕ) : ℝ) := hωA u hu
      simp only [Hs]
      rw [← e1, (trunc_agree σ b (M + 1) ((hu.trans htN').trans hNM'') (hxN.trans hNM')).1,
        (trunc_agree σ b (N + 1) (hu.trans htN') hxN).1]
    have hall : ∀ᵐ ω ∂P, ∀ i j : Fin d, ∀ t : ℝ≥0,
        ω ∈ {ω | t ≤ ((N + 1 : ℕ) : ℝ≥0)} ∩ runA (Xn N) ((N + 1 : ℕ) : ℝ) t ∩ B1 →
        itoN P σ W ξ Xn M i j t ω = itoN P σ W ξ Xn N i j t ω := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact hij i
    filter_upwards [hall, hB1a] with ω hω hωB _ i j t htN hωA
    exact hω i j t ⟨⟨htN, hωA⟩, hωB⟩
  have g4 : ∀ᵐ ω ∂P, ∀ N t, Xn N t ω =
      step P (gSig P W ξ) W ξ (sTr σ (N + 1)) (bTr b (N + 1)) (Xn N) t ω := ae_all_iff.2 hfix
  have g5 : ∀ᵐ ω ∂P, ∀ N (i j : Fin d), itoN P σ W ξ Xn N i j 0 ω = 0 := by
    rw [ae_all_iff]; intro N; rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    filter_upwards [((hP N).itoS (hX N) i j).zero_ae] with ω hω
    exact hω
  filter_upwards [g1, g2, g3, g4, g5] with ω h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

theorem Good.ev {Xn : ℕ → ℝ≥0 → Ω → SDEState d} {ω : Ω} (hg : Good P σ b W ξ Xn ω) (T : ℕ) :
    ∃ N0 ≥ T, ω ∈ runA (Xn N0) ((N0 + 1 : ℕ) : ℝ) (T : ℝ≥0) ∧
      (∀ M ≥ N0, ∀ t ≤ (T : ℝ≥0), Xn M t ω = Xn N0 t ω) ∧
      (∀ M ≥ N0, ∀ (i j : Fin d), ∀ t ≤ (T : ℝ≥0),
        itoN P σ W ξ Xn M i j t ω = itoN P σ W ξ Xn N0 i j t ω) := by
  obtain ⟨N0, hN0, hωA⟩ := hg.2.1 T
  have hTN : (T : ℝ≥0) ≤ ((N0 + 1 : ℕ) : ℝ≥0) := by exact_mod_cast hN0.trans (Nat.le_succ N0)
  refine ⟨N0, hN0, hωA, fun M hM t ht => ?_, fun M hM i j t ht => ?_⟩
  · exact (hg.1 N0 M hM t (ht.trans hTN) fun u hu => hωA u (hu.trans ht)).symm
  · exact hg.2.2.1 N0 M hM i j t (ht.trans hTN) (runA_anti ht hωA)

theorem Good.X0 {Xn : ℕ → ℝ≥0 → Ω → SDEState d} {ω : Ω} (hg : Good P σ b W ξ Xn ω) (N : ℕ) :
    Xn N 0 ω = ξ ω := by
  rw [hg.2.2.2.1 N 0]
  ext i
  have h5 := hg.2.2.2.2 N i
  simp only [itoN] at h5
  simp [step, h5]

end Good

/-- **strong existence**. -/
theorem MainHyp.exists_sol (H : MainHyp P σ b W ξ) : ∃ X, SolvesBrownianSDE P σ b W ξ X := by
  classical
  obtain ⟨Xn, K0, Ln, hP, hX, hfix⟩ := H.levels
  have hgood := Q_good H hP hX hfix
  set Nul : Set Ω := toMeasurable P {ω | ¬ Good P σ b W ξ Xn ω} with hNul
  have hNm : MeasurableSet Nul := measurableSet_toMeasurable _ _
  have hPN : P Nul = 0 := by rw [hNul, measure_toMeasurable]; exact ae_iff.1 hgood
  have hNg : ∀ ω ∉ Nul, Good P σ b W ξ Xn ω := fun ω hω => by
    by_contra hc; exact hω (subset_toMeasurable _ _ hc)
  have hNF : ∀ t, MeasurableSet[gSig P W ξ t] Nul := fun t => null_measurable_gSig P W ξ t hNm hPN
  have hFle : ∀ t, gSig P W ξ t ≤ mΩ := gSig_le P H.hW.1 H.ξm
  have hevX : ∀ ω ∉ Nul, ∀ T : ℕ, ∃ N0, ∀ M ≥ N0, ∀ t ≤ (T : ℝ≥0), Xn M t ω = Xn N0 t ω :=
    fun ω hω T => by
      obtain ⟨N0, -, -, h, -⟩ := (hNg ω hω).ev T
      exact ⟨N0, h⟩
  have hevJ : ∀ p : Fin d × Fin d, ∀ ω ∉ Nul, ∀ T : ℕ, ∃ N0, ∀ M ≥ N0, ∀ t ≤ (T : ℝ≥0),
      itoN P σ W ξ Xn M p.1 p.2 t ω = itoN P σ W ξ Xn N0 p.1 p.2 t ω := fun p ω hω T => by
    obtain ⟨N0, -, -, -, h⟩ := (hNg ω hω).ev T
    exact ⟨N0, fun M hM t ht => h M hM p.1 p.2 t ht⟩
  set X : ℝ≥0 → Ω → SDEState d := glue Xn Nul with hXdef
  set Jc : Fin d × Fin d → ℝ≥0 → Ω → ℝ := fun p => glue (fun M => itoN P σ W ξ Xn M p.1 p.2) Nul
  set J : ℝ≥0 → Ω → SDEDiffusion d := fun t ω => WithLp.toLp 2 (fun p => Jc p t ω) with hJdef
  have hXc : ∀ ω, Continuous fun t => X t ω := glue_cont (fun n ω => (hX n).cont ω) hevX
  have hXF : ∀ t, Measurable[gSig P W ξ t] (X t) := fun t =>
    glue_meas (hNF t) (fun n => (hX n).adapted t) hevX
  have hXm : ∀ t, Measurable (X t) := fun t => (hXF t).mono (hFle t) le_rfl
  have hJcc : ∀ p ω, Continuous fun t => Jc p t ω := fun p ω =>
    glue_cont (fun n ω => ((hP n).itoS (hX n) p.1 p.2).cont ω) (hevJ p) ω
  have hJcF : ∀ p t, Measurable[gSig P W ξ t] (Jc p t) := fun p t =>
    glue_meas (hNF t) (fun n => ((hP n).itoS (hX n) p.1 p.2).adapted t) (hevJ p)
  -- pathwise identification on the good set
  have hXeq : ∀ ω ∉ Nul, ∀ N : ℕ, ∀ t ≤ ((N + 1 : ℕ) : ℝ≥0),
      ω ∈ runA (Xn N) ((N + 1 : ℕ) : ℝ) t → ∀ u ≤ t, X u ω = Xn N u ω := by
    intro ω hω N t htN hωA u hu
    exact glue_eq hω fun M hM =>
      ((hNg ω hω).1 N M hM u (hu.trans htN) fun v hv => hωA v (hv.trans hu)).symm
  have hJeq : ∀ ω ∉ Nul, ∀ N : ℕ, ∀ t ≤ ((N + 1 : ℕ) : ℝ≥0),
      ω ∈ runA (Xn N) ((N + 1 : ℕ) : ℝ) t → ∀ i j, Jc (i, j) t ω = itoN P σ W ξ Xn N i j t ω := by
    intro ω hω N t htN hωA i j
    exact glue_eq hω fun M hM => (hNg ω hω).2.2.1 N M hM i j t htN hωA
  have hX0 : ∀ ω ∉ Nul, X 0 ω = ξ ω := by
    intro ω hω
    obtain ⟨N0, -, hωA, -, -⟩ := (hNg ω hω).ev 0
    rw [hXeq ω hω N0 0 bot_le (by simpa using hωA) 0 le_rfl, (hNg ω hω).X0 N0]
  -- integrability along paths
  have hpath : ∀ ω, Measurable (fun u : ℝ => (u.toNNReal, X u.toNNReal ω)) := fun ω =>
    measurable_real_toNNReal.prodMk ((hXc ω).measurable.comp measurable_real_toNNReal)
  have hbint : ∀ (t : ℝ≥0) ω i, IntervalIntegrable (fun u : ℝ => b (u.toNNReal, X u.toNNReal ω) i)
      volume 0 t.val := by
    intro t ω i
    obtain ⟨C, hC⟩ := Q_path_bdd H (hXc ω) t
    have hc : Measurable fun z : SDEState d => z i := by fun_prop
    refine iI_of_bdd_on (hc.comp (H.bm.comp (hpath ω))) (NNReal.coe_nonneg t) (C := C) fun u hu0 hut => ?_
    exact (abs_coord_le _ i).trans (hC _ (Real.toNNReal_le_iff_le_coe.2 hut)).2
  -- the Itô integrals
  have hito : ∀ i j, HasBrownianItoIntegral P (completedBrownianPast P W ξ)
      (fun t ω => W t ω j) (fun t ω => σ (t, X t ω) (i, j)) (fun t ω => J t ω (i, j)) := by
    intro i j
    have hc : Measurable fun z : SDEDiffusion d => z (i, j) := by fun_prop
    refine ⟨fun t ω => ?_, fun t => ?_⟩
    · obtain ⟨C, hC⟩ := Q_path_bdd H (hXc ω) t
      refine iI_of_bdd_on ((hc.comp (H.σm.comp (hpath ω))).pow_const 2) (NNReal.coe_nonneg t)
        (C := C ^ 2) fun u hu0 hut => ?_
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_coord_le' _ i j).trans (hC _ (Real.toNNReal_le_iff_le_coe.2 hut)).1) 2
    · have hHm : Measurable (fun p : ℝ × Ω => σ (p.1.toNNReal, X p.1.toNNReal p.2) (i, j)) :=
        hc.comp (H.σm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk
          (measurable_uncurry_CA hXc hXm)))
      set E : ℕ → Set Ω := fun N => {ω | ω ∉ Nul ∧ t ≤ ((N + 1 : ℕ) : ℝ≥0) ∧
        ω ∈ runA (Xn N) ((N + 1 : ℕ) : ℝ) t}
      have hE : Tendsto (fun N => P (E N)ᶜ) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (Q_nonexp H hP hX hfix ⌈t⌉₊) (Eventually.of_forall fun N => bot_le)
          (eventually_atTop.2 ⟨⌈t⌉₊, fun N hN => ?_⟩)
        have htN : t ≤ ((N + 1 : ℕ) : ℝ≥0) :=
          (Nat.le_ceil t).trans (by exact_mod_cast hN.trans (Nat.le_succ N))
        have hsub : (E N)ᶜ ⊆ Nul ∪ (runA (Xn N) ((N + 1 : ℕ) : ℝ) (⌈t⌉₊ : ℝ≥0))ᶜ := by
          intro ω hω
          by_contra hc'
          simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hc'
          exact hω ⟨hc'.1, htN, runA_anti (Nat.le_ceil t) hc'.2⟩
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
        rw [hPN, zero_add]
      have := hasBrownianIto_local (P := P) (F := gSig P W ξ) (ℱ := completedBrownianPast P W ξ)
        (gSig_le_completed P W ξ) ((hP 0).W j) (H := fun u ω => σ (u, X u ω) (i, j))
        (J := fun t ω => J t ω (i, j)) hHm (Hn := fun n => Hs (sTr σ (n + 1)) (Xn n) i j)
        (Mn := fun n => itoN P σ W ξ Xn n i j)
        (fun n => Hs_prog (hP n).Fm (hX n) (hP n).sm i j) (Cn := K0) (fun n => (hP n).hK0)
        (fun n => Hs_bdd (hP n).sC i j) (fun n => (hP n).itoS (hX n) i j) t (E := E) hE
        (fun N n hn ω hω u hu => ?_) (fun N => Eventually.of_forall fun ω hω => ?_)
      · exact this
      · obtain ⟨hωN, htN, hωA⟩ := hω
        have hg := hNg ω hωN
        have e1 : Xn N u ω = Xn n u ω :=
          hg.1 N n hn u (hu.trans htN) fun v hv => hωA v (hv.trans hu)
        have hxN : ‖Xn N u ω‖ ≤ ((N + 1 : ℕ) : ℝ) := hωA u hu
        have hNn' : ((N + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
        have hNn'' : ((N + 1 : ℕ) : ℝ≥0) ≤ ((n + 1 : ℕ) : ℝ≥0) := by
          exact_mod_cast Nat.succ_le_succ hn
        simp only [Hs]
        rw [← e1, hXeq ω hωN N t htN hωA u hu,
          (trunc_agree σ b (n + 1) ((hu.trans htN).trans hNn'') (hxN.trans hNn')).1]
      · obtain ⟨hωN, htN, hωA⟩ := hω
        simp only [hJdef, PiLp.toLp_apply]
        exact hJeq ω hωN N t htN hωA i j
  refine ⟨X, hXm, hXc, fun t => (hXF t).mono (gSig_le_completed P W ξ t) le_rfl, ?_, J,
    fun ω => continuous_vec2 fun p => hJcc p ω,
    fun t => (measurable_vec2 (m := gSig P W ξ t) fun p => hJcF p t).mono
      (gSig_le_completed P W ξ t) le_rfl, hito, hbint, ?_⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hPN] with ω hω
    exact hX0 ω hω
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hPN] with ω hω t i
    have hg := hNg ω hω
    obtain ⟨N0, hN0, hωA, -, -⟩ := hg.ev ⌈t⌉₊
    have htT : t ≤ (⌈t⌉₊ : ℝ≥0) := Nat.le_ceil t
    have hTN : (⌈t⌉₊ : ℝ≥0) ≤ ((N0 + 1 : ℕ) : ℝ≥0) := by
      exact_mod_cast hN0.trans (Nat.le_succ N0)
    have hωAt : ω ∈ runA (Xn N0) ((N0 + 1 : ℕ) : ℝ) t := runA_anti htT hωA
    have htN : t ≤ ((N0 + 1 : ℕ) : ℝ≥0) := htT.trans hTN
    have e1 : X t ω = Xn N0 t ω := hXeq ω hω N0 t htN hωAt t le_rfl
    have e2 : ∀ j, J t ω (i, j) = itoN P σ W ξ Xn N0 i j t ω := fun j => by
      simp only [hJdef, PiLp.toLp_apply]; exact hJeq ω hω N0 t htN hωAt i j
    have e3 : ∫ u in (0:ℝ)..t.val, b (u.toNNReal, X u.toNNReal ω) i =
        ∫ u in (0:ℝ)..t, Hb (bTr b (N0 + 1)) (Xn N0) i u.toNNReal ω := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hu2 : u ≤ (t : ℝ) := by
        rcases Set.mem_uIcc.1 hu with h | h
        exacts [h.2, h.2.trans (NNReal.coe_nonneg t)]
      have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu2
      simp only [Hb]
      rw [hXeq ω hω N0 t htN hωAt _ hut,
        (trunc_agree σ b (N0 + 1) (hut.trans htN) (hωAt _ hut)).2]
    have e4 := congrArg (fun x : SDEState d => x i) (hg.2.2.2.1 N0 t)
    simp only [step, PiLp.toLp_apply] at e4
    rw [e1, e3, hX0 ω hω, e4]
    simp only [e2, itoN]

end Main

end SXI

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

theorem solution {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (σ : ℝ≥0 × EthierKurtz.SDEState d → EthierKurtz.SDEDiffusion d)
    (b : ℝ≥0 × EthierKurtz.SDEState d → EthierKurtz.SDEState d)
    (hσmeas : Measurable σ) (hbmeas : Measurable b)
    (hlocal : ∀ K : Set (ℝ≥0 × EthierKurtz.SDEState d), IsCompact K →
      ∃ C : ℝ, ∀ z ∈ K, ‖σ z‖ ≤ C ∧ ‖b z‖ ≤ C)
    (hgrowth : ∀ T : ℝ≥0, 0 < T → ∃ K : ℝ, ∀ t : ℝ≥0, t ≤ T →
      ∀ x : EthierKurtz.SDEState d, ‖σ (t, x)‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2) ∧
        inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (hlip : ∀ T : ℝ≥0, 0 < T → ∀ n : ℕ, 1 ≤ n → ∃ K : ℝ,
      ∀ t : ℝ≥0, t ≤ T → ∀ x y : EthierKurtz.SDEState d,
        ‖x‖ ≤ n → ‖y‖ ≤ n →
        max ‖σ (t, x) - σ (t, y)‖ ‖b (t, x) - b (t, y)‖ ≤ K * ‖x - y‖)
    (W : ℝ≥0 → Ω → EthierKurtz.SDEState d) (hW : EthierKurtz.IsStandardBrownian P W)
    (ξ : Ω → EthierKurtz.SDEState d) (hξmeas : Measurable ξ)
    (hindep : IndepFun ξ (fun ω t => W t ω) P)
    (hsecond : Integrable (fun ω => ‖ξ ω‖ ^ 2) P) :
    ∃ X : ℝ≥0 → Ω → EthierKurtz.SDEState d, EthierKurtz.SolvesBrownianSDE P σ b W ξ X :=
  SXI.MainHyp.exists_sol ⟨hσmeas, hbmeas, hlocal, hgrowth, hlip, hW, hξmeas, hindep, hsecond⟩

