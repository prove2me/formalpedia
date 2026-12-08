-- Prove2me | solution 1 for MinimaxATE.Learnability.lemma_4_4
-- status  : ACCEPTED   (disprove)
-- author  : @pets
-- created : 2026-12-08T02:09:10.55472+00:00
-- url     : https://prove2.me/submissions/7b6be368-aee5-466d-a4b0-e7b8bd958343

import Definitions.hex_83.hex_5a.Def_MinimaxATE_Learnability_DRScore
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
namespace MinimaxATE.Learnability

universe u
private abbrev OneX := ULift.{u} Unit
private instance : MeasurableSpace OneX.{u} := ⊥
private noncomputable def oneSample (t : Bool) : FullData OneX.{u} := (⟨()⟩, t, 0, 1/4)
private theorem oneSample_measurable : Measurable oneSample.{u} :=
  (measurable_const.prodMk (measurable_id.prodMk measurable_const))
private instance : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance
private noncomputable def oneLaw : Study OneX.{u} :=
  ⟨fairCoin.map oneSample, Measure.isProbabilityMeasure_map oneSample_measurable.aemeasurable⟩
private noncomputable abbrev oneMu : Measure (FullData OneX.{u}) := (oneLaw : Study OneX.{u})
private theorem oneSupport :
    ∀ᵐ w ∂oneMu.{u}, w.2.2.1 = 0 ∧ w.2.2.2 = 1/4 := by
  apply (ae_map_iff oneSample_measurable.aemeasurable ?_).mpr
  · exact Eventually.of_forall fun _ => ⟨rfl,rfl⟩
  · exact (measurableSet_eq_fun measurable_snd.snd.fst measurable_const).inter
      (measurableSet_eq_fun measurable_snd.snd.snd measurable_const)
private theorem oneY : OutcomesInUnit oneLaw.{u} := by
  filter_upwards [oneSupport.{u}] with w hw
  simp [hw.1, hw.2]
  norm_num
private theorem oneSigma : sigmaX OneX.{u} = ⊥ := MeasurableSpace.comap_bot
private theorem onePropensity : propensityAtX oneLaw.{u} = fun _ => (1/2 : ℝ) := by
  rw [propensityAtX, oneSigma, condExp_bot]
  funext w
  have ht : Measurable (tInd (X := OneX.{u})) := Measurable.ite
    ((measurableSet_singleton true).preimage measurable_snd.fst) measurable_const measurable_const
  change (∫ w, tInd w ∂fairCoin.map oneSample.{u}) = _
  rw [integral_map oneSample_measurable.aemeasurable ht.aestronglyMeasurable]
  unfold fairCoin
  rw [integral_fintype (Integrable.of_finite), Fintype.univ_bool]
  simp [oneSample,tInd, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply, smul_eq_mul]
private theorem oneUnconfounded : Unconfounded oneLaw.{u} := by
  intro A B hB
  let g : FullData OneX.{u} → ℝ := {w : FullData OneX.{u} | w.2.1 ∈ A}.indicator (fun _ => 1)
  let h : FullData OneX.{u} → ℝ :=
    {w : FullData OneX.{u} | (w.2.2.1, w.2.2.2) ∈ B}.indicator (fun _ => 1)
  change condExp _ oneMu.{u} (fun w => g w * h w) =ᵐ[oneMu.{u}]
    fun w => condExp _ oneMu.{u} g w * condExp _ oneMu.{u} h w
  classical
  by_cases hb : ((0:ℝ), (1/4:ℝ)) ∈ B
  · have H : h =ᵐ[oneMu.{u}] fun _ => 1 := by
      filter_upwards [oneSupport.{u}] with w hw
      have he : w.2.2 = ((0:ℝ), (1/4:ℝ)) := Prod.ext hw.1 hw.2
      simp only [h, Set.indicator, mem_setOf_eq, Prod.eta, he, if_pos hb]
    have Hp : (fun w => g w * h w) =ᵐ[oneMu.{u}] g := by
      filter_upwards [H] with w hw
      simp [hw]
    have K := condExp_congr_ae (m := sigmaX OneX.{u}) H
    rw [condExp_const measurable_fst.comap_le] at K
    refine (condExp_congr_ae Hp).trans ?_
    filter_upwards [K] with w hw
    simp [hw]
  · have H : h =ᵐ[oneMu.{u}] fun _ => 0 := by
      filter_upwards [oneSupport.{u}] with w hw
      have he : w.2.2 = ((0:ℝ), (1/4:ℝ)) := Prod.ext hw.1 hw.2
      simp only [h, Set.indicator, mem_setOf_eq, Prod.eta, he, if_neg hb]
    have Hp : (fun w => g w * h w) =ᵐ[oneMu.{u}] fun _ => 0 := by
      filter_upwards [H] with w hw
      simp [hw]
    have K := condExp_congr_ae (m := sigmaX OneX.{u}) H
    rw [condExp_const measurable_fst.comap_le] at K
    have Hzero := condExp_congr_ae (m := sigmaX OneX.{u}) Hp
    rw [condExp_const measurable_fst.comap_le] at Hzero
    filter_upwards [K,Hzero] with w hw hw'
    simp [hw,hw']
private theorem oneRealizes : Realizes oneLaw.{u} (fun _ => 1/2) (fun _ => 0) (fun _ => 1/4) := by
  constructor
  · filter_upwards [] with w
    rw [onePropensity]
  · let f : FullData OneX.{u} → ℝ := fun w => if w.2.1 then 1/4 else 0
    have hf : Measurable[sigmaXT OneX.{u}] f := by
      have hh : Measurable (fun z : OneX.{u} × Bool => if z.2 then (1/4:ℝ) else 0) :=
        Measurable.ite ((measurableSet_singleton true).preimage measurable_snd) measurable_const measurable_const
      exact hh.comp (comap_measurable (fun w : FullData OneX.{u} => (w.1,w.2.1)))
    have hle : sigmaXT OneX.{u} ≤ (inferInstance : MeasurableSpace (FullData OneX.{u})) :=
      (measurable_fst.prodMk measurable_snd.fst).comap_le
    have hi : Integrable f oneMu.{u} := by
      refine Integrable.of_bound (hf.mono hle le_rfl).aestronglyMeasurable 1 ?_
      filter_upwards [] with w
      dsimp [f]
      cases w.2.1 <;> norm_num
    have H : f =ᵐ[oneMu.{u}] yObs := by
      filter_upwards [oneSupport.{u}] with w hw
      simp [f,yObs,hw.1,hw.2]
    have K := condExp_congr_ae (m := sigmaXT OneX.{u}) H
    rw [condExp_of_stronglyMeasurable hle hf.stronglyMeasurable hi] at K
    exact K
private theorem oneATE : ate oneLaw.{u} = 1/4 := by
  unfold ate
  have he : (fun w : FullData OneX.{u} => w.2.2.2 - w.2.2.1) =ᵐ[oneMu.{u}]
      fun _ => (1/4:ℝ) := by
    filter_upwards [oneSupport.{u}] with w hw
    simp [hw.1,hw.2]
  rw [integral_congr_ae he]
  simp

private noncomputable def onePart : Finpartition (Finset.univ : Finset (Fin 1)) :=
  Finpartition.indiscrete (by decide)

private theorem oneObserved_meas : Measurable (observe (X := OneX.{u})) := by
  refine measurable_fst.prodMk (measurable_snd.fst.prodMk ?_)
  exact Measurable.ite ((measurableSet_singleton true).preimage measurable_snd.fst)
    measurable_snd.snd.snd measurable_snd.snd.fst
private theorem oneObservedSupport : ∀ᵐ z ∂observedLaw oneLaw.{u},
    z.2.2 = if z.2.1 then (1:ℝ)/4 else 0 := by
  have hms : MeasurableSet {z : Obs OneX.{u} | z.2.2 = if z.2.1 then (1:ℝ)/4 else 0} :=
    measurableSet_eq_fun measurable_snd.snd (Measurable.ite
      ((measurableSet_singleton true).preimage measurable_snd.fst) measurable_const measurable_const)
  apply (ae_map_iff oneObserved_meas.aemeasurable hms).mpr
  filter_upwards [oneSupport.{u}] with w hw
  change yObs w = if w.2.1 then (1:ℝ)/4 else 0
  rw [yObs,hw.1,hw.2]
private instance : IsProbabilityMeasure (observedLaw oneLaw.{u}) :=
  Measure.isProbabilityMeasure_map oneObserved_meas.aemeasurable
private instance : IsProbabilityMeasure (splitSampleLaw oneLaw.{u} 1) := by
  unfold splitSampleLaw fairCoin
  infer_instance
private theorem oneSliceSupport : ∀ᵐ w ∂splitSampleLaw oneLaw.{u} 1,
    (w.1 0).2.2 = if (w.1 0).2.1 then (1:ℝ)/4 else 0 := by
  let μ : Measure (Fin 1 → Obs OneX.{u}) := Measure.pi fun _ => observedLaw oneLaw.{u}
  let ν : Measure (Fin 1 → Bool) := Measure.pi fun _ => fairCoin
  change ∀ᵐ w ∂μ.prod ν, _
  have hmp := measurePreserving_eval (μ := fun _ : Fin 1 => observedLaw oneLaw.{u}) (0 : Fin 1)
  have he : ∀ᵐ z ∂Measure.map (Function.eval (0 : Fin 1)) μ,
      z.2.2 = if z.2.1 then (1:ℝ)/4 else 0 := hmp.map_eq.symm ▸ oneObservedSupport
  have h := ae_of_ae_map hmp.measurable.aemeasurable he
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [h] with z hz
    exact Eventually.of_forall fun _ => hz
  · exact measurableSet_eq_fun
      (measurable_snd.snd.comp ((measurable_pi_apply (0 : Fin 1)).comp measurable_fst))
      (Measurable.ite ((measurableSet_singleton true).preimage
        (measurable_snd.fst.comp ((measurable_pi_apply (0 : Fin 1)).comp measurable_fst)))
        measurable_const measurable_const)
private theorem oneAIPW : ∀ᵐ w ∂splitSampleLaw oneLaw.{u} 1,
    |aipwPartition onePart (fun _ _ => 1/2) (fun _ _ => 0) (fun _ _ => 1/4) w.1 w.2 - ate oneLaw.{u}| = 1/4 := by
  filter_upwards [oneSliceSupport.{u}] with w hw
  have hscore : drScore (fun _ => 1/2) (fun _ => 0) (fun _ => 1/4) (w.1 0) = 1/4 := by
    rw [drScore,hw]
    cases h : (w.1 0).2.1 <;> norm_num [h]
  rw [oneATE]
  unfold aipwPartition
  rw [Fin.sum_univ_one]
  rw [hscore]
  cases h : w.2 0 <;> norm_num [clipUnit,h,abs_of_nonneg,abs_of_neg]

end MinimaxATE.Learnability

open MinimaxATE.Learnability

theorem solution : ¬ (∀ (c : ℝ), 0 < c → c < 1 / 2 → ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type 0) [MeasurableSpace X] (P M : Set (X → ℝ)),
      (∀ p ∈ P, ∀ x, p x ∈ Set.Icc c (1 - c)) → (∀ m ∈ M, ∀ x, m x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ D ∈ DClass P M c, ∀ (pS m₀S m₁S : X → ℝ), Realizes D pS m₀S m₁S →
    ∀ (n : ℕ), 0 < n →
    ∀ (part : (Fin n → X) → Finpartition (Finset.univ : Finset (Fin n))),
      (∀ π, MeasurableSet {x : Fin n → X | part x = π}) →
    ∀ (pH m₀H m₁H : (Fin n → Obs X) → (Fin n → Bool) → Finset (Fin n) → X → ℝ),
      (∀ z z' : Fin n → Obs X, ∀ b : Fin n → Bool, (∀ i, (z i).1 = (z' i).1) →
        (∀ i, b i = true → z i = z' i) →
        pH z b = pH z' b ∧ m₀H z b = m₀H z' b ∧ m₁H z b = m₁H z' b) →
      (∀ R : Finset (Fin n),
        Measurable (fun w : ((Fin n → Obs X) × (Fin n → Bool)) × X => pH w.1.1 w.1.2 R w.2) ∧
        Measurable (fun w : ((Fin n → Obs X) × (Fin n → Bool)) × X => m₀H w.1.1 w.1.2 R w.2) ∧
        Measurable (fun w : ((Fin n → Obs X) × (Fin n → Bool)) × X => m₁H w.1.1 w.1.2 R w.2)) →
      (∀ z b R x, pH z b R x ∈ Set.Icc c (1 - c) ∧ m₀H z b R x ∈ Set.Icc (0 : ℝ) 1 ∧
        m₁H z b R x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (δ : ℝ), 0 < δ → δ < 1 →
      splitSampleLaw D n
        {w | C * (Real.sqrt (Real.log (1 / δ) / n) +
              ∑ R ∈ (part (fun i => (w.1 i).1)).parts, ((R.card : ℝ) / n) *
                Real.sqrt (partLoss (fun i => (w.1 i).1) R (pH w.1 w.2 R) pS) *
                (Real.sqrt (partLoss (fun i => (w.1 i).1) R (m₀H w.1 w.2 R) m₀S) +
                  Real.sqrt (partLoss (fun i => (w.1 i).1) R (m₁H w.1 w.2 R) m₁S))) <
            |aipwPartition (part (fun i => (w.1 i).1)) (pH w.1 w.2) (m₀H w.1 w.2) (m₁H w.1 w.2)
                w.1 w.2 - ate D|} ≤ ENNReal.ofReal δ) := by
  intro hh
  obtain ⟨C,hC,H⟩ := hh (1/4) (by norm_num) (by norm_num)
  let P : Set (OneX.{0} → ℝ) := {fun _ => 1/2}
  let M : Set (OneX.{0} → ℝ) := {fun _ => 0, fun _ => 1/4}
  have hP : ∀ p ∈ P, ∀ x, p x ∈ Icc (1/4 : ℝ) (1 - 1/4) := by
    intro p hp x
    have H : p = fun _ => (1/2:ℝ) := hp
    rw [H]
    norm_num
  have hM : ∀ m ∈ M, ∀ x, m x ∈ Icc (0 : ℝ) 1 := by
    intro m hm x
    change m ∈ ({fun _ => (0:ℝ), fun _ => 1/4} : Set (OneX.{0} → ℝ)) at hm
    simp only [mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with hm | hm <;> rw [hm] <;> norm_num
  have hD : oneLaw.{0} ∈ DClass P M (1/4) := by
    refine ⟨oneY,oneUnconfounded,?_, ?_⟩
    · filter_upwards [] with w
      rw [onePropensity]
      norm_num
    · exact ⟨fun _ => 1/2, by simp [P], fun _ => 0, by simp [M], fun _ => 1/4, by simp [M], oneRealizes⟩
  let δ := Real.exp (- (1 / (8*C))^2)
  have hc : 0 < 1 / (8*C) := by positivity
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sq_pos_of_pos hc))
  have hsqrt : C * Real.sqrt (Real.log (1 / δ) / (1 : ℝ)) = 1/8 := by
    rw [div_one]
    have hlog : Real.log (1 / δ) = (1 / (8*C))^2 := by
      rw [one_div, Real.log_inv]
      dsimp [δ]
      rw [Real.log_exp, neg_neg]
    rw [hlog, Real.sqrt_sq hc.le]
    field_simp
  have hx := H OneX.{0} P M hP hM oneLaw.{0} hD (fun _ => 1/2) (fun _ => 0) (fun _ => 1/4)
    oneRealizes 1 (by decide) (fun _ => onePart)
    (fun π => by
      by_cases h : onePart = π
      · simp [h]
      · simp [h])
    (fun _ _ _ _ => 1/2) (fun _ _ _ _ => 0) (fun _ _ _ _ => 1/4)
    (by intros; exact ⟨rfl,rfl,rfl⟩)
    (fun _ => ⟨measurable_const,measurable_const,measurable_const⟩)
    (by intros; norm_num) δ hδ0 hδ1
  simp only [partLoss, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), Finset.sum_const_zero,
    mul_zero, Real.sqrt_zero, add_zero, Nat.cast_one, hsqrt] at hx
  let E : Set ((Fin 1 → Obs OneX.{0}) × (Fin 1 → Bool)) := {w |
    (1:ℝ)/8 < |aipwPartition onePart (fun _ _ => 1/2) (fun _ _ => 0) (fun _ _ => 1/4) w.1 w.2 - ate oneLaw.{0}|}
  change splitSampleLaw oneLaw.{0} 1 E ≤ ENNReal.ofReal δ at hx
  have hAE : E =ᵐ[splitSampleLaw oneLaw.{0} 1] univ := by
    filter_upwards [oneAIPW.{0}] with w hw
    change (w ∈ E) = (w ∈ univ)
    apply propext
    simp only [mem_univ, iff_true]
    change (1:ℝ)/8 < |aipwPartition onePart (fun _ _ => 1/2) (fun _ _ => 0) (fun _ _ => 1/4) w.1 w.2 - ate oneLaw.{0}|
    rw [hw]
    norm_num
  rw [measure_congr hAE, measure_univ] at hx
  exact (not_le_of_gt (by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr hδ1)) hx



#print axioms solution
