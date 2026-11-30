-- Prove2me | solution 1 for CaiZhuInfo.Matrix.protocol_cost_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:04:31.362648+00:00
-- url     : https://prove2.me/submissions/667730c8-7413-439d-b905-c49fda91c253

import Mathlib
import Definitions.hex_30.hex_8e.Def_CaiZhuInfo_Matrix_protocolKernel

open MeasureTheory
open scoped Classical ENNReal

set_option linter.unusedSectionVars false

namespace CZ_COST
open CaiZhuInfo.Matrix

theorem xlogb_bound (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : |x * Real.logb 2 x| ≤ 2 := by
  rcases h0.eq_or_lt with h | h
  · subst h; simp
  have hl := Real.abs_log_mul_self_lt x h h1
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  unfold Real.logb
  rw [show x * (Real.log x / Real.log 2) = (Real.log x * x) / Real.log 2 by ring, abs_div,
    abs_of_pos (by linarith : (0:ℝ) < Real.log 2), div_le_iff₀ (by linarith)]
  linarith

theorem entropy_bound {H : Type} [Fintype H] (v : H → ℝ) (h0 : ∀ h, 0 ≤ v h)
    (h1 : ∀ h, v h ≤ 1) : |FuchsVdGraaf.entropy v| ≤ 2 * Fintype.card H := by
  unfold FuchsVdGraaf.entropy
  rw [abs_neg]
  calc |∑ x, v x * Real.logb 2 (v x)| ≤ ∑ x, |v x * Real.logb 2 (v x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : H, (2 : ℝ) := Finset.sum_le_sum fun x _ => xlogb_bound _ (h0 x) (h1 x)
    _ = 2 * Fintype.card H := by simp; ring

theorem entropy_measurable {Ω H : Type} [MeasurableSpace Ω] [Fintype H] (v : Ω → H → ℝ)
    (hv : ∀ h, Measurable fun ω => v ω h) :
    Measurable fun ω => FuchsVdGraaf.entropy (v ω) := by
  unfold FuchsVdGraaf.entropy
  refine Measurable.neg ?_
  refine Finset.measurable_sum _ fun h _ => ?_
  exact (hv h).mul ((hv h).log.div_const _)

variable {W S E H B : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
  [MeasurableSpace S] [MeasurableSpace E] [Fintype H]
  [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]

theorem integral_split (μ : PMF W) (ν : Measure S) [IsProbabilityMeasure ν]
    (ρ : Measure E) [IsProbabilityMeasure ρ] (F : W × (S × E) → ℝ)
    (hF : Measurable F) (C : ℝ) (hC : ∀ ω, |F ω| ≤ C) :
    ∫ ω, F ω ∂(μ.toMeasure.prod (ν.prod ρ)) =
      ∫ r, (∑ w, (μ w).toReal * ∫ e, F (w, (r, e)) ∂ρ) ∂ν := by
  have hint : Integrable F (μ.toMeasure.prod (ν.prod ρ)) :=
    Integrable.of_bound hF.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC ω)
  have hint2 : ∀ w, Integrable (fun c : S × E => F (w, c)) (ν.prod ρ) := fun w =>
    Integrable.of_bound (hF.comp measurable_prodMk_left).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun c => by simpa [Real.norm_eq_abs] using hC (w, c))
  rw [integral_prod F hint, PMF.integral_eq_sum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_eq_mul, integral_const_mul, integral_prod _ (hint2 w)]
  · intro w _
    exact ((hint2 w).integral_prod_left).const_mul _

/-- kernel -/
noncomputable def Kf (ρ : Measure E) (A : W × (S × E) → H) (r : S) (w : W) (h : H) : ℝ :=
  (ρ {e | A (w, (r, e)) = h}).toReal

noncomputable def gθ (μ : PMF W) (ρ : Measure E) (A : W × (S × E) → H) (θ : W → B) (b : B)
    (r : S) (h : H) : ℝ :=
  (∑ w, if θ w = b then (μ w).toReal * Kf ρ A r w h else 0) /
    (∑ w, if θ w = b then (μ w).toReal else 0)

theorem Kf_nonneg (ρ : Measure E) (A : W × (S × E) → H) (r w h) : 0 ≤ Kf ρ A r w h :=
  ENNReal.toReal_nonneg

theorem Kf_le_one (ρ : Measure E) [IsProbabilityMeasure ρ] (A : W × (S × E) → H) (r w h) :
    Kf ρ A r w h ≤ 1 := by
  unfold Kf
  have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ρ) (s := {e | A (w, (r, e)) = h}))
  simpa using this

theorem Kf_measurable (ρ : Measure E) [IsProbabilityMeasure ρ] (A : W × (S × E) → H)
    (hA : ∀ h, MeasurableSet {ω | A ω = h}) (w h) : Measurable fun r => Kf ρ A r w h := by
  unfold Kf
  have hs : MeasurableSet {p : S × E | A (w, p) = h} :=
    (hA h).preimage measurable_prodMk_left
  exact (measurable_measure_prodMk_left hs).ennreal_toReal

theorem gθ_nonneg (μ : PMF W) (ρ : Measure E) (A : W × (S × E) → H) (θ : W → B) (b r h) :
    0 ≤ gθ μ ρ A θ b r h := by
  unfold gθ
  apply div_nonneg
  · exact Finset.sum_nonneg fun w _ => by
      split_ifs
      · exact mul_nonneg ENNReal.toReal_nonneg (Kf_nonneg _ _ _ _ _)
      · exact le_rfl
  · exact Finset.sum_nonneg fun w _ => by split_ifs <;> simp

theorem gθ_le_one (μ : PMF W) (ρ : Measure E) [IsProbabilityMeasure ρ] (A : W × (S × E) → H)
    (θ : W → B) (b r h) : gθ μ ρ A θ b r h ≤ 1 := by
  unfold gθ
  apply div_le_one_of_le₀
  · refine Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Kf_le_one _ _ _ _ _)
    · exact le_rfl
  · exact Finset.sum_nonneg fun w _ => by split_ifs <;> simp

theorem gθ_measurable (μ : PMF W) (ρ : Measure E) [IsProbabilityMeasure ρ]
    (A : W × (S × E) → H) (hA : ∀ h, MeasurableSet {ω | A ω = h}) (θ : W → B) (h : H) :
    Measurable fun p : B × S => gθ μ ρ A θ p.1 p.2 h := by
  apply measurable_from_prod_countable_right
  intro b
  unfold gθ
  dsimp only
  have : Measurable fun r => (∑ w, if θ w = b then (μ w).toReal * Kf ρ A r w h else 0) := by
    refine Finset.measurable_sum _ fun w _ => ?_
    split_ifs
    · exact (Kf_measurable ρ A hA w h).const_mul _
    · exact measurable_const
  convert this.div_const (∑ w, if θ w = b then (μ w).toReal else 0) using 1

theorem sum_fiber (θ : W → B) (f : W → ℝ) (φ : B → ℝ) :
    ∑ w, f w * φ (θ w) = ∑ b, φ b * ∑ w, (if θ w = b then f w else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [mul_comm]

theorem fiber_avg (θ : W → B) (m : W → ℝ) (hm : ∀ w, 0 ≤ m w) (c : B → ℝ) (K : W → ℝ) :
    ∑ w, m w * (c (θ w) * ((∑ v, if θ v = θ w then m v * K v else 0) /
      (∑ v, if θ v = θ w then m v else 0))) = ∑ w, m w * (c (θ w) * K w) := by
  have h1 := sum_fiber θ m (fun b => c b * ((∑ v, if θ v = b then m v * K v else 0) /
      (∑ v, if θ v = b then m v else 0)))
  have h2 := sum_fiber θ (fun w => m w * K w) c
  simp only at h1 h2
  rw [h1]
  have h2' : ∑ w, m w * (c (θ w) * K w) = ∑ w, m w * K w * c (θ w) :=
    Finset.sum_congr rfl fun w _ => by ring
  rw [h2', h2]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hD : (∑ v, if θ v = b then m v else 0) = 0
  · have hz : ∀ v, (if θ v = b then m v else 0) = 0 := by
      intro v
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => by
        split_ifs <;> simp [hm v])).1 hD v (Finset.mem_univ v)
      exact this
    have hN : (∑ v, if θ v = b then m v * K v else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      have := hz v
      split_ifs at this ⊢ with hv
      · rw [this, zero_mul]
      · rfl
    rw [hD, hN]; simp
  · field_simp


section CE
variable (μ : PMF W) (ν : Measure S) [IsProbabilityMeasure ν] (ρ : Measure E)
  [IsProbabilityMeasure ρ] (A : W × (S × E) → H) (hA : ∀ h, MeasurableSet {ω | A ω = h})
  (θ : W → B)
include hA

theorem V_measurable : Measurable (fun ω : W × (S × E) => (θ ω.1, ω.2.1)) :=
  ((measurable_of_countable θ).comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)

theorem ce (h : H) :
    (fun ω : W × (S × E) => gθ μ ρ A θ (θ ω.1) ω.2.1 h) =ᵐ[μ.toMeasure.prod (ν.prod ρ)]
      (μ.toMeasure.prod (ν.prod ρ))[Set.indicator {ω | A ω = h} (fun _ => (1 : ℝ)) |
        MeasurableSpace.comap (fun ω : W × (S × E) => (θ ω.1, ω.2.1)) inferInstance] := by
  have hV := V_measurable (S := S) (E := E) A hA θ
  have hm : MeasurableSpace.comap (fun ω : W × (S × E) => (θ ω.1, ω.2.1)) inferInstance ≤
      (inferInstance : MeasurableSpace (W × (S × E))) := measurable_iff_comap_le.1 hV
  have hg := gθ_measurable μ ρ A hA θ h
  have hgV : Measurable fun ω : W × (S × E) => gθ μ ρ A θ (θ ω.1) ω.2.1 h := hg.comp hV
  have hgb : ∀ ω : W × (S × E), |gθ μ ρ A θ (θ ω.1) ω.2.1 h| ≤ 1 := fun ω => by
    rw [abs_le]; constructor
    · linarith [gθ_nonneg μ ρ A θ (θ ω.1) ω.2.1 h]
    · exact gθ_le_one μ ρ A θ _ _ _
  apply ae_eq_condExp_of_forall_setIntegral_eq hm
  · exact (integrable_const (1 : ℝ)).indicator (hA h)
  · intro s _ _
    exact (Integrable.of_bound hgV.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hgb ω)).integrableOn
  · intro s hs _
    obtain ⟨T, hT, rfl⟩ := hs
    have hVT : MeasurableSet ((fun ω : W × (S × E) => (θ ω.1, ω.2.1)) ⁻¹' T) := hV hT
    rw [← integral_indicator hVT, ← integral_indicator hVT]
    rw [integral_split μ ν ρ _ ((hgV.indicator hVT)) 1 (fun ω => by
        unfold Set.indicator; split_ifs
        · exact hgb ω
        · simp)]
    rw [integral_split μ ν ρ _ (((measurable_const.indicator (hA h))).indicator hVT) 1
      (fun ω => by unfold Set.indicator; split_ifs <;> simp)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    have e1 : ∀ w, ∫ e, ((fun ω : W × (S × E) => (θ ω.1, ω.2.1)) ⁻¹' T).indicator
        (fun ω => gθ μ ρ A θ (θ ω.1) ω.2.1 h) (w, (r, e)) ∂ρ =
        (if (θ w, r) ∈ T then 1 else 0) * gθ μ ρ A θ (θ w) r h := by
      intro w
      by_cases hw : (θ w, r) ∈ T
      · simp [Set.indicator, hw]
      · simp [Set.indicator, hw]
    have e2 : ∀ w, ∫ e, ((fun ω : W × (S × E) => (θ ω.1, ω.2.1)) ⁻¹' T).indicator
        (Set.indicator {ω | A ω = h} fun _ => (1 : ℝ)) (w, (r, e)) ∂ρ =
        (if (θ w, r) ∈ T then 1 else 0) * Kf ρ A r w h := by
      intro w
      have hme : MeasurableSet {e : E | A (w, (r, e)) = h} :=
        (hA h).preimage (measurable_prodMk_left.comp measurable_prodMk_left)
      by_cases hw : (θ w, r) ∈ T
      · have : (fun e => ((fun ω : W × (S × E) => (θ ω.1, ω.2.1)) ⁻¹' T).indicator
            (Set.indicator {ω | A ω = h} fun _ => (1 : ℝ)) (w, (r, e))) =
            {e : E | A (w, (r, e)) = h}.indicator 1 := by
          funext e; simp [Set.indicator, hw]
        rw [this, integral_indicator_one hme]
        simp [hw, Kf, measureReal_def]
      · simp [Set.indicator, hw]
    simp only [e1, e2]
    exact fiber_avg θ (fun w => (μ w).toReal) (fun w => ENNReal.toReal_nonneg)
      (fun b => if (b, r) ∈ T then 1 else 0) (fun w => Kf ρ A r w h)
  · exact (hg.comp (comap_measurable _)).aestronglyMeasurable

theorem entropyGiven_eq :
    entropyGiven (μ.toMeasure.prod (ν.prod ρ)) A
      (MeasurableSpace.comap (fun ω : W × (S × E) => (θ ω.1, ω.2.1)) inferInstance) =
      ∫ r, (∑ w, (μ w).toReal *
        FuchsVdGraaf.entropy (fun h => gθ μ ρ A θ (θ w) r h)) ∂ν := by
  have hV := V_measurable (S := S) (E := E) A hA θ
  unfold entropyGiven conditionalMass
  have hae : ∀ᵐ ω ∂(μ.toMeasure.prod (ν.prod ρ)), ∀ h,
      (μ.toMeasure.prod (ν.prod ρ))[Set.indicator {ω | A ω = h} (fun _ => (1 : ℝ)) |
        MeasurableSpace.comap (fun ω : W × (S × E) => (θ ω.1, ω.2.1)) inferInstance] ω =
        gθ μ ρ A θ (θ ω.1) ω.2.1 h :=
    ae_all_iff.2 fun h => (ce μ ν ρ A hA θ h).mono fun ω hω => hω.symm
  have hcongr : (fun ω : W × (S × E) => FuchsVdGraaf.entropy (fun a =>
      (μ.toMeasure.prod (ν.prod ρ))[Set.indicator {ω | A ω = a} (fun _ => (1 : ℝ)) |
        MeasurableSpace.comap (fun ω : W × (S × E) => (θ ω.1, ω.2.1)) inferInstance] ω)) =ᵐ[μ.toMeasure.prod (ν.prod ρ)]
      fun ω => FuchsVdGraaf.entropy (fun h => gθ μ ρ A θ (θ ω.1) ω.2.1 h) :=
    hae.mono fun ω hω => by simp only [hω]
  rw [integral_congr_ae hcongr]
  have hm : Measurable fun ω : W × (S × E) =>
      FuchsVdGraaf.entropy (fun h => gθ μ ρ A θ (θ ω.1) ω.2.1 h) :=
    entropy_measurable _ fun h => (gθ_measurable μ ρ A hA θ h).comp hV
  rw [integral_split μ ν ρ _ hm (2 * Fintype.card H) (fun ω => entropy_bound _
    (fun h => gθ_nonneg μ ρ A θ _ _ _) (fun h => gθ_le_one μ ρ A θ _ _ _))]
  simp

end CE


theorem exec_meas {Ω : Type} [MeasurableSpace Ω] (tree : CommunicationTree)
    (a b : Ω → List Bool → Bool) (ha : ∀ l, Measurable fun ω => a ω l)
    (hb : ∀ l, Measurable fun ω => b ω l) :
    ∀ (hist : List Bool) (o : tree.Outcome),
      MeasurableSet {ω | tree.executeOutcome (a ω) (b ω) hist = o} := by
  induction tree with
  | leaf =>
    intro hist o
    convert MeasurableSet.univ
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Subsingleton.elim (α := Unit) _ _
  | alice zero one ih0 ih1 =>
    intro hist o
    rcases o with o | o
    · have : {ω | (CommunicationTree.alice zero one).executeOutcome (a ω) (b ω) hist = Sum.inl o}
          = {ω | a ω hist = false} ∩
            {ω | zero.executeOutcome (a ω) (b ω) (hist ++ [false]) = o} := by
        ext ω
        simp only [CommunicationTree.executeOutcome, Set.mem_ofPred_eq, Set.mem_inter_iff]
        rcases Bool.eq_false_or_eq_true (a ω hist) with h | h <;> simp [h] <;>
          first | exact Sum.inl_injective.eq_iff | exact Sum.inr_injective.eq_iff
      rw [this]; exact ((ha hist) (measurableSet_singleton false)).inter (ih0 _ _)
    · have : {ω | (CommunicationTree.alice zero one).executeOutcome (a ω) (b ω) hist = Sum.inr o}
          = {ω | a ω hist = true} ∩
            {ω | one.executeOutcome (a ω) (b ω) (hist ++ [true]) = o} := by
        ext ω
        simp only [CommunicationTree.executeOutcome, Set.mem_ofPred_eq, Set.mem_inter_iff]
        rcases Bool.eq_false_or_eq_true (a ω hist) with h | h <;> simp [h] <;>
          first | exact Sum.inl_injective.eq_iff | exact Sum.inr_injective.eq_iff
      rw [this]; exact ((ha hist) (measurableSet_singleton true)).inter (ih1 _ _)
  | bob zero one ih0 ih1 =>
    intro hist o
    rcases o with o | o
    · have : {ω | (CommunicationTree.bob zero one).executeOutcome (a ω) (b ω) hist = Sum.inl o}
          = {ω | b ω hist = false} ∩
            {ω | zero.executeOutcome (a ω) (b ω) (hist ++ [false]) = o} := by
        ext ω
        simp only [CommunicationTree.executeOutcome, Set.mem_ofPred_eq, Set.mem_inter_iff]
        rcases Bool.eq_false_or_eq_true (b ω hist) with h | h <;> simp [h] <;>
          first | exact Sum.inl_injective.eq_iff | exact Sum.inr_injective.eq_iff
      rw [this]; exact ((hb hist) (measurableSet_singleton false)).inter (ih0 _ _)
    · have : {ω | (CommunicationTree.bob zero one).executeOutcome (a ω) (b ω) hist = Sum.inr o}
          = {ω | b ω hist = true} ∩
            {ω | one.executeOutcome (a ω) (b ω) (hist ++ [true]) = o} := by
        ext ω
        simp only [CommunicationTree.executeOutcome, Set.mem_ofPred_eq, Set.mem_inter_iff]
        rcases Bool.eq_false_or_eq_true (b ω hist) with h | h <;> simp [h] <;>
          first | exact Sum.inl_injective.eq_iff | exact Sum.inr_injective.eq_iff
      rw [this]; exact ((hb hist) (measurableSet_singleton true)).inter (ih1 _ _)

theorem comap_eq_of {Ω T1 T2 : Type} [MeasurableSpace T1] [MeasurableSpace T2]
    (f : Ω → T1) (g : Ω → T2) (e1 : T1 → T2) (e2 : T2 → T1) (h1 : Measurable e1)
    (h2 : Measurable e2) (hf : ∀ ω, g ω = e1 (f ω)) (hg : ∀ ω, f ω = e2 (g ω)) :
    MeasurableSpace.comap f inferInstance = MeasurableSpace.comap g inferInstance := by
  apply le_antisymm
  · have : Measurable[MeasurableSpace.comap g inferInstance] f := by
      rw [show f = e2 ∘ g from funext hg]; exact h2.comp (comap_measurable g)
    exact measurable_iff_comap_le.1 this
  · have : Measurable[MeasurableSpace.comap f inferInstance] g := by
      rw [show g = e1 ∘ f from funext hf]; exact h1.comp (comap_measurable f)
    exact measurable_iff_comap_le.1 this


section Proto
variable {X Y Z : Type} [Fintype X] [Fintype Y]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

theorem outcome_meas (P : Protocol X Y Z) (h : P.tree.Outcome) :
    MeasurableSet {ω : P.Sample | P.outcomeVar ω = h} := by
  refine exec_meas P.tree (fun ω : P.Sample => P.sendA ω.1.1 ω.2.1 ω.2.2.1)
    (fun ω : P.Sample => P.sendB ω.1.2 ω.2.1 ω.2.2.2) ?_ ?_ [] h
  · intro l
    have G : Measurable fun p : X × (P.shared.Carrier × P.privateA.Carrier) =>
        P.sendA p.1 p.2.1 p.2.2 l :=
      measurable_from_prod_countable_right fun x => P.sendA_measurable x l
    exact G.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  · intro l
    have G : Measurable fun p : Y × (P.shared.Carrier × P.privateB.Carrier) =>
        P.sendB p.1 p.2.1 p.2.2 l :=
      measurable_from_prod_countable_right fun y => P.sendB_measurable y l
    exact G.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))

theorem J_int (μ : PMF W) (ν : Measure S) [IsProbabilityMeasure ν] (ρ : Measure E)
    [IsProbabilityMeasure ρ] (A : W × (S × E) → H) (hA : ∀ h, MeasurableSet {ω | A ω = h})
    (θ : W → B) :
    Integrable (fun r => ∑ w, (μ w).toReal *
      FuchsVdGraaf.entropy (fun h => gθ μ ρ A θ (θ w) r h)) ν := by
  refine integrable_finsetSum _ fun w _ => ?_
  refine Integrable.const_mul ?_ _
  refine Integrable.of_bound ?_ (2 * Fintype.card H) (Filter.Eventually.of_forall fun r => ?_)
  · exact (entropy_measurable _ fun h => (gθ_measurable μ ρ A hA θ h).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact entropy_bound _ (fun h => gθ_nonneg μ ρ A θ _ _ _) (fun h => gθ_le_one μ ρ A θ _ _ _)

theorem J_snd (μ : PMF (X × Y)) (ρ : Measure E) (A : (X × Y) × (S × E) → H) (r : S) :
    ∑ w, (μ w).toReal * FuchsVdGraaf.entropy (fun h => gθ μ ρ A Prod.snd w.2 r h) =
    ∑ y, (∑ x, mass μ (x, y)) * FuchsVdGraaf.entropy (fun h =>
      (∑ x, mass μ (x, y) * Kf ρ A r (x, y) h) / ∑ x, mass μ (x, y)) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 2
  funext h
  unfold gθ mass
  simp [Fintype.sum_prod_type]

theorem J_fst (μ : PMF (X × Y)) (ρ : Measure E) (A : (X × Y) × (S × E) → H) (r : S) :
    ∑ w, (μ w).toReal * FuchsVdGraaf.entropy (fun h => gθ μ ρ A Prod.fst w.1 r h) =
    ∑ x, (∑ y, mass μ (x, y)) * FuchsVdGraaf.entropy (fun h =>
      (∑ y, mass μ (x, y) * Kf ρ A r (x, y) h) / ∑ y, mass μ (x, y)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 2
  funext h
  unfold gθ mass
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem J_id (μ : PMF (X × Y)) (ρ : Measure E) (A : (X × Y) × (S × E) → H) (r : S) :
    ∑ w, (μ w).toReal * FuchsVdGraaf.entropy (fun h => gθ μ ρ A id (id w) r h) =
    ∑ x, ∑ y, mass μ (x, y) * FuchsVdGraaf.entropy (Kf ρ A r (x, y)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold mass
  by_cases h0 : (μ (x, y)).toReal = 0
  · rw [h0]; simp
  · congr 2
    funext h
    unfold gθ
    simp only [id]
    rw [Finset.sum_eq_single (x, y) (fun b _ hb => by simp [hb]) (by simp),
      Finset.sum_eq_single (x, y) (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_true]
    field_simp

end Proto

end CZ_COST

open CaiZhuInfo.Matrix CZ_COST in
theorem solution {X Y Z : Type} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Protocol X Y Z) (μ : PMF (X × Y)) :
    Integrable (fun r => finiteCost μ (fun x y h => P.outcomeKernel r x y h)) P.shared.law ∧
    P.informationCost μ =
      ∫ r, finiteCost μ (fun x y h => P.outcomeKernel r x y h) ∂P.shared.law := by
  have hA := outcome_meas P
  let ρ := P.privateA.law.prod P.privateB.law
  let J1 := fun r => ∑ w, (μ w).toReal *
    FuchsVdGraaf.entropy (fun h => gθ μ ρ P.outcomeVar Prod.snd w.2 r h)
  let J3 := fun r => ∑ w, (μ w).toReal *
    FuchsVdGraaf.entropy (fun h => gθ μ ρ P.outcomeVar Prod.fst w.1 r h)
  let J2 := fun r => ∑ w, (μ w).toReal *
    FuchsVdGraaf.entropy (fun h => gθ μ ρ P.outcomeVar id (id w) r h)
  have i1 : Integrable J1 P.shared.law := J_int μ P.shared.law ρ P.outcomeVar hA Prod.snd
  have i2 : Integrable J2 P.shared.law := J_int μ P.shared.law ρ P.outcomeVar hA id
  have i3 : Integrable J3 P.shared.law := J_int μ P.shared.law ρ P.outcomeVar hA Prod.fst
  have hfc : ∀ r, finiteCost μ (fun x y h => P.outcomeKernel r x y h) =
      J1 r + J3 r - 2 * J2 r := by
    intro r
    simp only [J1, J2, J3]
    rw [J_snd, J_fst, J_id]
    rfl
  have e1 : entropyGiven (P.executionLaw μ) P.outcomeVar
      (observedSigma fun ω : P.Sample => (ω.1.2, ω.2.1)) = ∫ r, J1 r ∂P.shared.law :=
    entropyGiven_eq μ P.shared.law ρ P.outcomeVar hA Prod.snd
  have e3 : entropyGiven (P.executionLaw μ) P.outcomeVar
      (observedSigma fun ω : P.Sample => (ω.1.1, ω.2.1)) = ∫ r, J3 r ∂P.shared.law :=
    entropyGiven_eq μ P.shared.law ρ P.outcomeVar hA Prod.fst
  have e2 : entropyGiven (P.executionLaw μ) P.outcomeVar
      (observedSigma fun ω : P.Sample => ((ω.1.2, ω.2.1), ω.1.1)) =
      ∫ r, J2 r ∂P.shared.law := by
    have hc : observedSigma (fun ω : P.Sample => ((ω.1.2, ω.2.1), ω.1.1)) =
        MeasurableSpace.comap (fun ω : P.Sample => (id ω.1, ω.2.1)) inferInstance :=
      comap_eq_of _ _ (fun p : (Y × P.shared.Carrier) × X => ((p.2, p.1.1), p.1.2))
        (fun p : (X × Y) × P.shared.Carrier => ((p.1.2, p.2), p.1.1))
        (by fun_prop) (by fun_prop) (fun _ => rfl) (fun _ => rfl)
    rw [hc]
    exact entropyGiven_eq μ P.shared.law ρ P.outcomeVar hA id
  have e4 : entropyGiven (P.executionLaw μ) P.outcomeVar
      (observedSigma fun ω : P.Sample => ((ω.1.1, ω.2.1), ω.1.2)) =
      ∫ r, J2 r ∂P.shared.law := by
    have hc : observedSigma (fun ω : P.Sample => ((ω.1.1, ω.2.1), ω.1.2)) =
        MeasurableSpace.comap (fun ω : P.Sample => (id ω.1, ω.2.1)) inferInstance :=
      comap_eq_of _ _ (fun p : (X × P.shared.Carrier) × Y => ((p.1.1, p.2), p.1.2))
        (fun p : (X × Y) × P.shared.Carrier => ((p.1.1, p.2), p.1.2))
        (by fun_prop) (by fun_prop) (fun _ => rfl) (fun _ => rfl)
    rw [hc]
    exact entropyGiven_eq μ P.shared.law ρ P.outcomeVar hA id
  have hcongr : (fun r => finiteCost μ (fun x y h => P.outcomeKernel r x y h)) =
      fun r => J1 r + J3 r - 2 * J2 r := funext hfc
  refine ⟨?_, ?_⟩
  · rw [hcongr]; exact (i1.add i3).sub (i2.const_mul 2)
  · unfold Protocol.informationCost conditionalInformation
    have hs := integral_sub (μ := P.shared.law) (f := fun r => J1 r + J3 r)
      (g := fun r => 2 * J2 r) (i1.add i3) (i2.const_mul 2)
    have ha := integral_add (μ := P.shared.law) (f := fun r => J1 r) (g := fun r => J3 r) i1 i3
    have hm := integral_const_mul (μ := P.shared.law) 2 (fun r => J2 r)
    rw [e1, e2, e3, e4, hcongr]
    try simp only at hs ha hm
    rw [hs, ha, hm]
    ring
