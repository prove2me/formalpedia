-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertFiniteRatioOccupationFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:40:11.230395+00:00
-- url     : https://prove2.me/submissions/ad988389-61fd-46cf-a0f0-5d07279b4db7

import Theorems.hex_9b.hex_62.Thm_Kyprianou_Ch06_WorkerA_bertFiniteRatioForcesInfiniteNegativeActivity
import Theorems.hex_c0.hex_81.Thm_Kyprianou_Ch06_WorkerA_bertPositiveCappedMomentIffPositiveMass
import Theorems.hex_8a.hex_5a.Thm_Kyprianou_Ch06_WorkerA_bertReflectedNegativeCappedMoment
import Theorems.hex_07.hex_ea.Thm_Kyprianou_Ch06_WorkerA_bertSignedLevyTailAndCappedMomentFinite
import Theorems.hex_95.hex_a1.Thm_Kyprianou_Ch06_WorkerA_bertCappedMomentMonotoneRatios
import Theorems.hex_78.hex_d3.Thm_Kyprianou_Ch06_WorkerA_bertInfiniteActivityReciprocalMomentZero
import Theorems.hex_02.hex_96.Thm_Kyprianou_Ch06_WorkerA_bertIntegratedTailDominance
import Theorems.hex_a7.hex_94.Thm_Kyprianou_Ch06_WorkerA_bertZeroDriftLevyMarginalUpperBound
import Theorems.hex_b2.hex_ba.Thm_Kyprianou_Ch06_WorkerA_bertExponentialBoundOccupationFiniteWithLargeMarks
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
open scoped Topology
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
              nu (Set.Iio (-y)) ∂volume) ∂nu) ≠ ⊤) :
    ¬ Kyprianou.Ch06.PositiveOccupationDiverges P X := by
  let U := nu.restrict (Ioi (0 : Real))
  let V := (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)
  let E (mu : Measure Real) (x : Real) := ∫⁻ u in Ioi (0 : Real),
    ENNReal.ofReal (min x u) ∂mu
  let A (mu : Measure Real) (x : Real) := (E mu x).toReal
  have hnu : IsLevyMeasure nu := IsLevyMeasure.isLevyMeasure_iff.mpr
    ⟨hTriplet.1,hTriplet.2.1⟩
  let : SigmaFinite nu := hnu.sigmaFinite
  obtain ⟨hf,hA,_,_⟩ := WorkerA.bertSignedLevyTailAndCappedMomentFinite nu hnu hBV.2
  have hneg := WorkerA.bertFiniteRatioForcesInfiniteNegativeActivity P X hX b sigma2 nu
    hTriplet hBV hDrift hNonCompound (lt_top_iff_ne_top.mpr hRatio)
  have hV : V (Ioi 0) = ⊤ := by
    change ((nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)) (Ioi 0) = ⊤
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    have he : (fun x : Real => -x) ⁻¹' Ioi 0 = Iio 0 := by ext x; simp
    rw [he,Measure.restrict_apply measurableSet_Iio,inter_self,hneg]
  have hVpos : 0 < V (Ioi 0) := by rw [hV]; exact ENNReal.coe_lt_top (r := 0)
  have hcap (x : Real) (hx : 0 < x) : 0 < E V x :=
    (WorkerA.bertPositiveCappedMomentIffPositiveMass V x hx).2 hVpos
  have hreal (x : Real) (hx : 0 < x) : 0 < A V x :=
    ENNReal.toReal_pos (ne_of_gt (hcap x hx)) (hA x hx).2.ne
  have hm (mu : Measure Real) [SFinite mu] : Measurable (E mu) := by
    have h : Measurable (Function.uncurry (fun x u : Real => ENNReal.ofReal (min x u))) := by
      fun_prop
    exact h.lintegral_prod_right
  have hJ : (∫⁻ x in Ioo (0 : Real) 1, ENNReal.ofReal x / E V x ∂U) ≠ ⊤ := by
    dsimp [U]
    rw [Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr Ioo_subset_Ioi_self]
    simpa only [E,V,← WorkerA.bertReflectedNegativeCappedMoment nu] using hRatio
  have hz := WorkerA.bertInfiniteActivityReciprocalMomentZero V hV
  obtain ⟨hmon,hrmon⟩ := WorkerA.bertCappedMomentMonotoneRatios V
  have hdom := WorkerA.bertIntegratedTailDominance U (E V) (hm V) hmon hrmon hz hJ
    (hf 1 zero_lt_one).1.ne
  let k : Real := (1-Real.exp (-1))/4
  let c : Real := k/(Real.exp 1-1)
  have hk : 0 < k := by
    dsimp [k]
    have h := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : Real) < 0)
    linarith
  have he : 0 < Real.exp 1-1 := by
    have h := Real.one_lt_exp_iff.mpr (by norm_num : (0 : Real) < 1)
    linarith
  have hc : 0 < c := div_pos hk he
  have hsmall := hdom.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hc))
  obtain ⟨d,hd,hd1,hdomd⟩ : ∃ d : Real, 0 < d ∧ d < 1 ∧
      ∀ x ∈ Ioo (0 : Real) d, (∫⁻ u in Ioi (0 : Real),
        ENNReal.ofReal (min x u) / E V x ∂U) < ENNReal.ofReal c := by
    rw [eventually_nhdsWithin_iff] at hsmall
    obtain ⟨δ,hδ,hδp⟩ := Metric.eventually_nhds_iff.mp hsmall
    refine ⟨min (δ/2) (1/2),lt_min (by positivity) (by norm_num),?_,?_⟩
    · exact (min_le_right _ _).trans_lt (by norm_num)
    · intro x hx
      exact hδp (by rw [Real.dist_eq,sub_zero,abs_of_pos hx.1]; exact
        hx.2.trans_le (min_le_left _ _) |>.trans (by linarith)) hx.1
  let B (x : Real) := ((1-Real.exp (-1))*A V x/2 - (Real.exp 1-1)*A U x)/x
  have hB : Measurable B := by
    have hmU := (hm U).ennreal_toReal
    have hmV := (hm V).ennreal_toReal
    dsimp [B,A]
    fun_prop
  have hrate (x : Real) (hx : x ∈ Ioo (0 : Real) d) : k * A V x / x ≤ B x := by
    have hh := hdomd x hx
    simp only [div_eq_mul_inv] at hh
    rw [lintegral_mul_const _ (by fun_prop : Measurable
      (fun u : Real => ENNReal.ofReal (min x u)))] at hh
    have hq : E U x / E V x < ENNReal.ofReal c := by
      simpa only [E,div_eq_mul_inv] using hh
    have hh' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hq.le
    rw [ENNReal.toReal_div,ENNReal.toReal_ofReal hc.le] at hh'
    change A U x / A V x ≤ c at hh'
    have hmul := (div_le_iff₀ (hreal x hx.1)).mp hh'
    have hmul' := mul_le_mul_of_nonneg_left hmul he.le
    have hce : (Real.exp 1-1)*c = k := by dsimp [c]; field_simp
    rw [← mul_assoc,hce] at hmul'
    dsimp [B]
    apply (div_le_div_iff_of_pos_right hx.1).2
    dsimp [k] at *
    linarith
  have hpos (x : Real) (hx : x ∈ Ioo (0 : Real) d) : 0 < B x :=
    (div_pos (mul_pos hk (hreal x hx.1)) hx.1).trans_le (hrate x hx)
  have hnorm (x : Real) (hx : d ≤ x) : A U x / x ≤ A U d / d := by
    have hx0 := hd.trans_le hx
    have hle : E U x / ENNReal.ofReal x ≤ E U d / ENNReal.ofReal d := by
      simp only [E,div_eq_mul_inv]
      rw [← lintegral_mul_const _ (by fun_prop : Measurable (fun u : Real =>
        ENNReal.ofReal (min x u))),← lintegral_mul_const _ (by fun_prop :
        Measurable (fun u : Real => ENNReal.ofReal (min d u)))]
      apply lintegral_mono
      intro u
      change ENNReal.ofReal (min x u) * (ENNReal.ofReal x)⁻¹ ≤
        ENNReal.ofReal (min d u) * (ENNReal.ofReal d)⁻¹
      by_cases hu : u < 0
      · rw [min_eq_right (hu.le.trans hx0.le),min_eq_right (hu.le.trans hd.le),
          ENNReal.ofReal_eq_zero.mpr hu.le,zero_mul,zero_mul]
      · rw [← div_eq_mul_inv,← div_eq_mul_inv,← ENNReal.ofReal_div_of_pos hx0,
          ← ENNReal.ofReal_div_of_pos hd]
        apply ENNReal.ofReal_le_ofReal
        apply (div_le_div_iff₀ hx0 hd).2
        rcases le_total u d with h|h
        · rw [min_eq_right (h.trans hx),min_eq_right h]
          exact mul_le_mul_of_nonneg_left hx (le_of_not_gt hu)
        · rw [min_eq_left h]
          simpa only [mul_comm x d] using mul_le_mul_of_nonneg_right (min_le_left x u) hd.le
    have hfin : E U d / ENNReal.ofReal d ≠ ⊤ :=
      ENNReal.div_ne_top (hA d hd).1.ne (ne_of_gt (ENNReal.ofReal_pos.mpr hd))
    simpa only [A,ENNReal.toReal_div,ENNReal.toReal_ofReal hx0.le,
      ENNReal.toReal_ofReal hd.le] using ENNReal.toReal_mono hfin hle
  let C := (Real.exp 1-1)*(A U d/d)
  have hC : 0 ≤ C := mul_nonneg he.le (div_nonneg ENNReal.toReal_nonneg hd.le)
  have hlarge (x : Real) (hx : d ≤ x) : -C ≤ B x := by
    have hx0 := hd.trans_le hx
    have h := mul_le_mul_of_nonneg_left (hnorm x hx) he.le
    have hnon : 0 ≤ (1-Real.exp (-1))*A V x/2/x := by
      have : 0 ≤ 1-Real.exp (-1) := by dsimp [k] at hk; linarith
      positivity
    dsimp [B,C]
    rw [sub_div]
    have h' : (Real.exp 1-1)*A U x/x ≤ (Real.exp 1-1)*(A U d/d) := by
      rw [mul_div_assoc]; exact h
    linarith
  have hfin : (∫⁻ x in Ioo (0 : Real) d, ENNReal.ofReal (1/B x) ∂U) < ⊤ := by
    have hle : (∫⁻ x in Ioo (0 : Real) d, ENNReal.ofReal (1/B x) ∂U) ≤
        ∫⁻ x in Ioo (0 : Real) d, ENNReal.ofReal (1/k) *
          (ENNReal.ofReal x / E V x) ∂U := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have h := one_div_le_one_div_of_le (div_pos (mul_pos hk (hreal x hx.1)) hx.1)
        (hrate x hx)
      have hh : 1/(k*A V x/x) = (1/k)*(x/A V x) := by
        field_simp [ne_of_gt hk,ne_of_gt (hreal x hx.1),ne_of_gt hx.1]
      rw [hh] at h
      have hE : ENNReal.ofReal (A V x) = E V x := ENNReal.ofReal_toReal (hA x hx.1).2.ne
      rw [← hE,← ENNReal.ofReal_div_of_pos (hreal x hx.1),
        ← ENNReal.ofReal_mul (one_div_nonneg.mpr hk.le)]
      exact ENNReal.ofReal_le_ofReal h
    apply lt_of_le_of_lt hle
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((lintegral_mono_set (Ioo_subset_Ioo_right hd1.le)).trans_lt (lt_top_iff_ne_top.mpr hJ))
  have hp := WorkerA.bertExponentialBoundOccupationFiniteWithLargeMarks U B hB
    (fun t : Real => P {w | 0 < X t.toNNReal w}) d hd hpos C hC hlarge hfin
    (hf d hd).1 (by
      intro t ht
      have h := WorkerA.bertZeroDriftLevyMarginalUpperBound P X hX b sigma2 nu hTriplet
        hBV hDrift t.toNNReal hVpos hcap
      simpa only [U,V,A,E,B,Real.coe_toNNReal _ ht.1.le] using h)
  exact hp.ne
