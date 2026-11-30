-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertInfiniteRatioOccupationDiverges
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:40:32.04249+00:00
-- url     : https://prove2.me/submissions/bd907c34-ed36-46c7-b3d6-5c86d5fbcc03

import Theorems.hex_c0.hex_81.Thm_Kyprianou_Ch06_WorkerA_bertPositiveCappedMomentIffPositiveMass
import Theorems.hex_8a.hex_5a.Thm_Kyprianou_Ch06_WorkerA_bertReflectedNegativeCappedMoment
import Theorems.hex_07.hex_ea.Thm_Kyprianou_Ch06_WorkerA_bertSignedLevyTailAndCappedMomentFinite
import Theorems.hex_95.hex_a1.Thm_Kyprianou_Ch06_WorkerA_bertCappedMomentMonotoneRatios
import Theorems.hex_16.hex_b9.Thm_Kyprianou_Ch06_WorkerA_bertZeroDriftLevyMarginalLowerBound
import Theorems.hex_e4.hex_11.Thm_Kyprianou_Ch06_WorkerA_bertMovingThresholdOccupationFinite
import Theorems.hex_15.hex_eb.Thm_Kyprianou_Ch06_WorkerA_bertRegularisedThresholdControlsRatio
import Theorems.hex_c0.hex_b1.Thm_Kyprianou_Ch06_WorkerA_irregularPositiveMarginalMassSmall
import Theorems.hex_2e.hex_58.Thm_Kyprianou_Ch06_WorkerA_finiteActivityZeroDriftCP
import Theorems.hex_94.hex_53.Thm_Kyprianou_Ch06_WorkerA_subordinatorNonCompoundOpenSpitzer
import Theorems.hex_26.hex_48.Thm_Kyprianou_Ch06_spitzerOpenRegularityCriterion
import Theorems.hex_b1.hex_fe.Thm_ProbabilityTheory_IsLevyMeasure_isLevyMeasure_iff
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open ProbabilityTheory Set Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : (sigma2 = 0 ∧
      (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤))
    (hDrift : (b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu) = 0)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X) 
    (hRatio : (∫⁻ x in Set.Ioo (0 : Real) 1,
          (ENNReal.ofReal x) /
            (∫⁻ y in Set.Ioo (0 : Real) x,
              nu (Set.Iio (-y)) ∂volume) ∂nu) = ⊤) :
    Kyprianou.Ch06.PositiveOccupationDiverges P X := by
  by_contra hocc
  have hirr : ¬ IsRegularFor P X 0 (Ioi 0) := by
    intro hreg
    by_cases hsub : IsSubordinatorProcess P X
    · exact hocc (WorkerA.subordinatorNonCompoundOpenSpitzer P X hX hsub hNonCompound).2
    · exact hocc ((spitzerOpenRegularityCriterion P X hX hsub).mp hreg)
  obtain ⟨δ,hδ,hsmall⟩ := WorkerA.irregularPositiveMarginalMassSmall P X hX hirr
    (1/4) (by norm_num)
  let T : Real := min ((δ : Real)/2) (1/2)
  have hT : 0 < T := lt_min (by exact div_pos (NNReal.coe_pos.mpr hδ) (by norm_num)) (by norm_num)
  have hT1 : T < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let U := nu.restrict (Ioi (0 : Real))
  let V := (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)
  let E (x : Real) := ∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂V
  let A (x : Real) := (E x).toReal
  let r (x : Real) := x/(4*(A x+x))
  let p (t : Real) := P.real {w | 0 < X t.toNNReal w}
  have hnu : IsLevyMeasure nu := IsLevyMeasure.isLevyMeasure_iff.mpr
    ⟨hTriplet.1,hTriplet.2.1⟩
  let : SigmaFinite nu := hnu.sigmaFinite
  obtain ⟨hf,hA,_,_⟩ := WorkerA.bertSignedLevyTailAndCappedMomentFinite nu hnu hBV.2
  obtain ⟨hmon,hrmon⟩ := WorkerA.bertCappedMomentMonotoneRatios V
  have hm : Measurable E := by
    have hh : Measurable (Function.uncurry (fun x u : Real => ENNReal.ofReal (min x u))) := by
      fun_prop
    exact hh.lintegral_prod_right
  have hr : Measurable r := by
    have hma : Measurable A := hm.ennreal_toReal
    dsimp [r]
    fun_prop
  have hp (t : Real) (ht : t ∈ Ioc (0 : Real) T) : 0 ≤ p t ∧ p t ≤ 1/4 := by
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    apply hsmall t.toNNReal (Real.toNNReal_pos.mpr ht.1)
    apply NNReal.coe_lt_coe.mp
    rw [Real.coe_toNNReal _ ht.1.le]
    exact ht.2.trans (min_le_left _ _) |>.trans_lt (by
      have := NNReal.coe_pos.mpr hδ
      linarith)
  have hbound (t : Real) (ht : t ∈ Ioc (0 : Real) T) (x : Real)
      (hx : x ∈ Ioo (0 : Real) 1) (htr : t ≤ r x) :
      (1-Real.exp (-t*U.real (Ici x)))/2 ≤ p t := by
    have hhalf : 0 < x/2 := half_pos hx.1
    have hAmono : A (x/2) ≤ A x := ENNReal.toReal_mono (hA x hx.1).2.ne
      (hmon hhalf hx.1 (by linarith))
    have hpos : 0 < A x+x := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hx.1
    have htA : t*(4*(A x+x)) ≤ x := (le_div_iff₀ (by positivity)).mp htr
    have htc : t*A (x/2)/(x/2) ≤ 1/2 := by
      apply (div_le_iff₀ hhalf).2
      have h1 := mul_le_mul_of_nonneg_left hAmono ht.1.le
      nlinarith [mul_nonneg ht.1.le hx.1.le]
    have hl := WorkerA.bertZeroDriftLevyMarginalLowerBound P X hX b sigma2 nu
      hTriplet hBV hDrift t.toNNReal x (x/2) hx.1 hhalf (by linarith)
    change (1-Real.exp (-(t.toNNReal : Real)*U.real (Ici x))) *
      (1-(t.toNNReal : Real)*A (x/2)/(x/2)) ≤ p t at hl
    rw [Real.coe_toNNReal _ ht.1.le] at hl
    have hnon : 0 ≤ 1-Real.exp (-t*U.real (Ici x)) := by
      have hh : Real.exp (-t*U.real (Ici x)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1.le) ENNReal.toReal_nonneg)
      linarith
    have h := mul_le_mul_of_nonneg_left (show (1/2 : Real) ≤ 1-t*A (x/2)/(x/2) by linarith) hnon
    linarith
  have hoccfin : (∫⁻ t in Ioo (0 : Real) 1, ENNReal.ofReal (1/t) *
      ENNReal.ofReal (p t) ∂volume) < ⊤ := by
    have h := lt_top_iff_ne_top.mpr hocc
    apply lt_of_le_of_lt _ h
    apply lintegral_mono
    intro t
    dsimp [p]
    exact mul_le_mul_right ENNReal.ofReal_toReal_le _
  have hthreshold := WorkerA.bertMovingThresholdOccupationFinite U r p hr T hT hT1
    (fun x hx => (hf x hx.1).1) hp hbound hoccfin
  by_cases hV : V (Ioi 0) = 0
  · have hzero (x : Real) : A x = 0 := by
      simp only [A,E,Measure.restrict_eq_zero.mpr hV,lintegral_zero_measure,ENNReal.toReal_zero]
    have heq (x : Real) (hx : x ∈ Ioo (0 : Real) 1) : min T (r x) = min T (1/4) := by
      dsimp [r]
      rw [hzero,zero_add]
      congr 1
      field_simp [ne_of_gt hx.1]
    have hfin : U (Ioo (0 : Real) 1) < ⊤ := by
      have he : (∫⁻ x in Ioo (0 : Real) 1, ENNReal.ofReal (min T (r x)) ∂U) =
        ENNReal.ofReal (min T (1/4)) * U (Ioo (0 : Real) 1) := by
        rw [show (∫⁻ x in Ioo (0 : Real) 1, ENNReal.ofReal (min T (r x)) ∂U) =
          ∫⁻ _ in Ioo (0 : Real) 1, ENNReal.ofReal (min T (1/4)) ∂U from
          setLIntegral_congr_fun measurableSet_Ioo (fun x hx => congrArg ENNReal.ofReal (heq x hx)),
          lintegral_const,Measure.restrict_apply_univ]
      rw [he] at hthreshold
      by_contra! h
      have hz : U (Ioo (0 : Real) 1) = ⊤ := top_le_iff.mp h
      rw [hz,ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr
        (lt_min hT (by norm_num : (0 : Real) < 1/4))))] at hthreshold
      exact (lt_irrefl _ hthreshold)
    have hneg : nu (Iio 0) = 0 := by
      change ((nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)) (Ioi 0) = 0 at hV
      rw [Measure.map_apply measurable_neg measurableSet_Ioi] at hV
      have he : (fun x : Real => -x) ⁻¹' Ioi 0 = Iio 0 := by ext x; simp
      rwa [he,Measure.restrict_apply measurableSet_Iio,inter_self] at hV
    have hsmallfin : nu (Ioo (0 : Real) 1) < ⊤ := by
      dsimp [U] at hfin
      rwa [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr Ioo_subset_Ioi_self] at hfin
    have htail : nu (Ici (1 : Real)) < ⊤ := by
      have hh := (hf 1 zero_lt_one).1
      rwa [Measure.restrict_apply measurableSet_Ici,inter_eq_left.mpr
        (show Ici (1 : Real) ⊆ Ioi 0 from fun x hx => show 0 < x from (show (0 : Real) < 1 from zero_lt_one).trans_le hx)] at hh
    have hcover : (univ : Set Real) ⊆ Iio 0 ∪ {0} ∪ Ioo 0 1 ∪ Ici 1 := by
      intro x _
      rcases lt_trichotomy x 0 with hx|hx|hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inl (Or.inl (Or.inr (by simpa using hx)))
      · rcases lt_or_ge x 1 with h|h
        · exact Or.inl (Or.inr ⟨hx,h⟩)
        · exact Or.inr h
    have hmass : nu univ < ⊤ := by
      calc
        _ ≤ nu (Iio 0 ∪ {0} ∪ Ioo 0 1 ∪ Ici 1) := measure_mono hcover
        _ ≤ nu (Iio 0 ∪ {0} ∪ Ioo 0 1) + nu (Ici 1) := measure_union_le _ _
        _ ≤ nu (Iio 0 ∪ {0}) + nu (Ioo 0 1) + nu (Ici 1) := by
          gcongr; exact measure_union_le _ _
        _ ≤ nu (Iio 0) + nu {0} + nu (Ioo 0 1) + nu (Ici 1) := by
          gcongr; exact measure_union_le _ _
        _ < ⊤ := by simp [hneg,hTriplet.1,ENNReal.add_lt_top,hsmallfin,htail]
    exact hNonCompound (WorkerA.finiteActivityZeroDriftCP P X hX b sigma2 nu
      hTriplet hBV hDrift hmass)
  · have hVpos := bot_lt_iff_ne_bot.mpr hV
    have hcap (x : Real) (hx : 0 < x) : 0 < E x :=
      (WorkerA.bertPositiveCappedMomentIffPositiveMass V x hx).2 hVpos
    have hreal (x : Real) (hx : 0 < x) : 0 < A x :=
      ENNReal.toReal_pos (ne_of_gt (hcap x hx)) (hA x hx).2.ne
    have hratio (x : Real) (hx : x ∈ Ioo (0 : Real) 1) : x/A x ≤ 1/A 1 := by
      have h := hrmon hx.1 (show (1 : Real) ∈ Ioi 0 from (show (0 : Real) < 1 from zero_lt_one)) hx.2.le
      have hfin : ENNReal.ofReal (1 : Real) / E 1 ≠ ⊤ :=
        ENNReal.div_ne_top ENNReal.ofReal_ne_top (ne_of_gt (hcap 1 zero_lt_one))
      simpa only [A,ENNReal.toReal_div,ENNReal.toReal_ofReal hx.1.le,
        ENNReal.toReal_ofReal zero_le_one] using ENNReal.toReal_mono hfin h
    have hJ := WorkerA.bertRegularisedThresholdControlsRatio U A T (1/A 1) hT hT1.le
      (div_nonneg zero_le_one ENNReal.toReal_nonneg)
      (fun x hx => ⟨hreal x hx.1,hratio x hx⟩) hthreshold
    have hJ' : (∫⁻ x in Ioo (0 : Real) 1, ENNReal.ofReal x / E x ∂U) < ⊤ := by
      apply lt_of_le_of_lt _ hJ
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [show ENNReal.ofReal (A x) = E x from ENNReal.ofReal_toReal (hA x hx.1).2.ne]
    dsimp [U] at hJ'
    rw [Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr Ioo_subset_Ioi_self] at hJ'
    have hJ'' : (∫⁻ x in Ioo (0 : Real) 1, ENNReal.ofReal x /
        (∫⁻ y in Ioo (0 : Real) x, nu (Iio (-y)) ∂volume) ∂nu) < ⊤ := by
      simpa only [E,V,WorkerA.bertReflectedNegativeCappedMoment nu] using hJ'
    exact hJ''.ne hRatio
