-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertZeroDriftLevyMarginalUpperBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:36:57.2328+00:00
-- url     : https://prove2.me/submissions/d0541711-efb7-4be6-b220-7bf5358ebd30

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_07.hex_ea.Thm_Kyprianou_Ch06_WorkerA_bertSignedLevyTailAndCappedMomentFinite
import Theorems.hex_26.hex_62.Thm_Kyprianou_Ch06_WorkerA_bertIndependentSignedCutoffWeakApproximation
import Theorems.hex_b2.hex_3e.Thm_Kyprianou_Ch06_WorkerA_bertSignedWeakLimitUpperBound
import Theorems.hex_e0.hex_f7.Thm_Kyprianou_Ch06_WorkerA_bertSelectNegativeCutoffsUniformRetention
import Theorems.hex_67.hex_94.Thm_Kyprianou_Ch06_WorkerA_bertZeroDriftUncompensatedExponent
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_d7.hex_c1.Thm_levy_foundations_finiteTail
import Theorems.hex_b1.hex_fe.Thm_ProbabilityTheory_IsLevyMeasure_isLevyMeasure_iff
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

/-- The original bounded-variation zero-drift Lévy marginal obeys the signed exponential upper bound. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : sigma2 = 0 ∧ (∫⁻ x in Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤)
    (hDrift : b - ∫ x in Ioo (-1 : Real) 1, x ∂nu = 0)
    (t : NNReal)
    (hneg : 0 < ((nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)) (Ioi 0))
    (hcapPos : ∀ x > 0, 0 < (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u)
      ∂((nu.restrict (Iio (0 : Real))).map (fun z : Real => -z)))) :
    let U := nu.restrict (Ioi (0 : Real))
    let V := (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)
    let A (mu : Measure Real) (x : Real) := (∫⁻ u in Ioi (0 : Real),
      ENNReal.ofReal (min x u) ∂mu).toReal
    let B (x : Real) := ((1-Real.exp (-1))*A V x/2 - (Real.exp 1-1)*A U x)/x
    P {w | 0 < X t w} ≤ ENNReal.ofReal (t : Real) *
      ∫⁻ x in Ioi (0 : Real), ENNReal.ofReal (Real.exp 1 * Real.exp (-B x*(t : Real))) ∂U := by
  let U := nu.restrict (Ioi (0 : Real))
  let V := (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)
  have hnu : IsLevyMeasure nu := IsLevyMeasure.isLevyMeasure_iff.mpr ⟨hTriplet.1,hTriplet.2.1⟩
  obtain ⟨hf,hA,hU,hV⟩ := Kyprianou.Ch06.WorkerA.bertSignedLevyTailAndCappedMomentFinite
    nu hnu hBV.2
  let M : ProbabilityMeasure Real :=
    ⟨P.map (X t),Measure.isProbabilityMeasure_map (hX.1 t).aemeasurable⟩
  obtain ⟨T,hb,hsigma,hmeasure,hchar⟩ :=
    Kyprianou.Ch06.Bridges.tripletToPublished P X b sigma2 nu hX.1 hTriplet
  have hint (q : Real) := (Kyprianou.Ch06.WorkerA.bertZeroDriftUncompensatedExponent
    b nu hnu hBV.2 (sub_eq_zero.mp hDrift) q).1
  have hch (q : Real) : charFun (M : Measure Real) q =
      Complex.exp ((t : Complex) *
        ∫ x, (Complex.exp (Complex.I * ((q*x : Real) : Complex)) - 1) ∂nu) := by
    have hT : T = ⟨b,0,nu,hnu⟩ := by
      cases T
      simp_all
    change charFun (P.map (X t)) q = _
    rw [hchar,hT,(Kyprianou.Ch06.WorkerA.bertZeroDriftUncompensatedExponent
      b nu hnu hBV.2 (sub_eq_zero.mp hDrift) q).2]
  have htfin (x : Real) (hx : 0 < x) : nu (Ici x) < ⊤ ∧ nu (Iic (-x)) < ⊤ := by
    have h := levy_foundations_finiteTail nu (IsLevyMeasure.isLevyMeasure_iff.mp hnu) hx
    exact ⟨(measure_mono (fun u hu => hu.trans (le_abs_self u))).trans_lt h,
      (measure_mono (show Iic (-x) ⊆ {u : Real | x ≤ |u|} from fun u hu => by
        have h' : x ≤ -u := by linarith [show u ≤ -x from hu]
        exact h'.trans (neg_le_abs u))).trans_lt h⟩
  let e (n : Nat) : Real := 1 / ((n : Real)+1)
  have he (n : Nat) : 0 < e n := by dsimp [e]; positivity
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨d,hd,hd0,hretain⟩ := Kyprianou.Ch06.WorkerA.bertSelectNegativeCutoffsUniformRetention
    V (fun x hx => (hA x hx).2) hcapPos e he he0
  obtain ⟨Q,hQ,hlim⟩ := Kyprianou.Ch06.WorkerA.bertIndependentSignedCutoffWeakApproximation
    nu t hTriplet.1 htfin e d he (fun n => (hd n).1) he0 hd0 M hint hch
  have hsf (x : Real) (hx : 0 < x) :
      ((t : ENNReal) • U) (Ici x) < ⊤ ∧ ((t : ENNReal) • V) (Ici x) < ⊤ := by
    simp only [Measure.smul_apply,smul_eq_mul]
    exact ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top (hf x hx).1,
      ENNReal.mul_lt_top ENNReal.coe_lt_top (hf x hx).2⟩
  let A (mu : Measure Real) (x : Real) := (∫⁻ u in Ioi (0 : Real),
    ENNReal.ofReal (min x u) ∂mu).toReal
  let B (x : Real) := ((1-Real.exp (-1))*A V x/2 - (Real.exp 1-1)*A U x)/x
  have hB : ∀ᶠ n in atTop, ∀ᵐ x ∂((t : ENNReal) • U).restrict (Ici (e n)),
      (Real.exp 1 - 1) * (∫⁻ u in Ici (e n), ENNReal.ofReal (min x u) ∂((t : ENNReal) • U)).toReal -
      (1-Real.exp (-1)) * (∫⁻ u in Ici (d n), ENNReal.ofReal (min x u) ∂((t : ENNReal) • V)).toReal
      ≤ -(B x*(t : Real))*x := by
    apply Eventually.of_forall
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx0 : 0 < x := (he n).trans_le hx
    have hP : (∫⁻ u in Ici (e n), ENNReal.ofReal (min x u) ∂U).toReal ≤ A U x :=
      ENNReal.toReal_mono (hA x hx0).1.ne
        (lintegral_mono_set (fun u hu => (he n).trans_le hu))
    have hN : A V x / 2 ≤ (∫⁻ u in Ici (d n), ENNReal.ofReal (min x u) ∂V).toReal :=
      hretain n x hx
    have hp : 0 ≤ Real.exp 1 - 1 := by linarith [Real.one_le_exp_iff.mpr (by norm_num : (0 : Real) ≤ 1)]
    have hn : 0 ≤ 1-Real.exp (-1) := by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : Real) ≤ 0)]
    have hp' := mul_le_mul_of_nonneg_left hP (mul_nonneg hp t.coe_nonneg)
    have hn' := mul_le_mul_of_nonneg_left hN (mul_nonneg hn t.coe_nonneg)
    have heq : -(B x*(t : Real))*x =
        (t : Real)*((Real.exp 1-1)*A U x - (1-Real.exp (-1))*A V x/2) := by
      dsimp [B]
      field_simp [ne_of_gt hx0]
      <;> ring
    simp only [Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,
      ENNReal.toReal_mul,ENNReal.coe_toReal]
    rw [heq]
    nlinarith only [hp',hn']
  have hu := Kyprianou.Ch06.WorkerA.bertSignedWeakLimitUpperBound
    ((t : ENNReal) • U) ((t : ENNReal) • V) e d he (fun n => (hd n).1)
      hsf Q M hQ hlim (fun x => B x*(t : Real)) hB
  rw [Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul] at hu
  change P.map (X t) (Ioi 0) ≤ _ at hu
  rw [Measure.map_apply (hX.1 t) measurableSet_Ioi] at hu
  simpa only [Set.preimage,Set.mem_Ioi,ENNReal.ofReal_coe_nnreal,neg_mul] using hu
