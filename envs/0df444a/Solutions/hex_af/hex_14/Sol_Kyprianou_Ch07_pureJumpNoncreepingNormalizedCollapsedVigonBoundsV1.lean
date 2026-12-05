-- Prove2me | solution 1 for Kyprianou.Ch07.pureJumpNoncreepingNormalizedCollapsedVigonBoundsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T10:07:12.603483+00:00
-- url     : https://prove2.me/submissions/6f4ff8d4-fb71-4997-abc6-e6e45bbd4641

import Theorems.hex_54.hex_7e.Thm_Kyprianou_Ch07_centeredUnitBandTwoSidedVigonMomentComparisonV1
import Theorems.hex_c2.hex_b5.Thm_Kyprianou_Ch07_pureJumpCenteredUnitBoundedLawWithMarginalControlV1
import Theorems.hex_9c.hex_aa.Thm_Kyprianou_Ch07_pureJumpUBVCreepingInvariantOfMarginalControlV1
import Theorems.hex_a1.hex_67.Thm_Kyprianou_Ch07_firstMomentPreservingPositiveTailCollapseMeasureV1
import Theorems.hex_d7.hex_7f.Thm_Kyprianou_Ch07_pureJumpCenteredFiniteReplacementV1
import Theorems.hex_4e.hex_cd.Thm_Kyprianou_Ch06_WorkerA_positiveRegularityUBV
import Theorems.hex_52.hex_47.Thm_Kyprianou_Ch06_compoundPoissonOpenUpperEntranceIsIrregularV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hGaussianZero : sigma2 = 0)
    (hUnboundedVariation : ¬ ((∫⁻ x : ℝ in {x | |x| < 1},
      ENNReal.ofReal |x| ∂Pi) < ⊤))
    (hPositive : (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi) = ⊤)
    (hNoCreep : ¬ (0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1)) :
    ∃ (c C K : NNReal), 0 < c ∧ 0 < C ∧ ∀ e : ℝ, 0 < e → e ≤ 1 →
      ∃ (PiNeg : Measure ℝ) (Aplus Aminus : ℝ → ℝ),
      Measurable Aminus ∧ 0 < Aplus 1 ∧
      (∀ z : ℝ, z ∈ Ioc 0 1 → 0 < Aplus z ∧ Aplus z ≤ Aplus 1) ∧
      (∀ t : ℝ, t ∈ Ioc 0 e → 0 < Aminus t) ∧
      (∀ t : ℝ, t ∈ Ioc 0 e →
        (c : ENNReal) * (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z / Aplus z) ∂PiNeg)
          ≤ ENNReal.ofReal (Aminus t)) ∧
      (∀ t : ℝ, t ∈ Ioc 0 e →
        (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi) ≤
          (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z) ∂PiNeg)) ∧
      ENNReal.ofReal (Aplus 1) ≤ (C : ENNReal) *
        ((∫⁻ t : ℝ in Ioc 0 e, ENNReal.ofReal (t^2 / Aminus t) ∂Pi) +
          ENNReal.ofReal e * ((∫⁻ t : ℝ in Ioc e 1, ENNReal.ofReal t ∂Pi) + (K : ENNReal)) / ENNReal.ofReal (Aminus e)) := by
  classical
  let B := Icc (-1:ℝ) 1
  let H := Ioc (0:ℝ) 1
  let N := Ico (-1:ℝ) 0
  obtain ⟨Ω',m,Q,hQ,Y,b',Kp,Kn,R,hY,hNC,hTY,hUV,hInt,hMean,hClose⟩ :=
    Kyprianou.Ch07.pureJumpCenteredUnitBoundedLawWithMarginalControlV1
      P X b sigma2 Pi hX hNonCompound hTriplet hGaussianZero hUnboundedVariation
  letI : MeasurableSpace Ω' := m
  letI : IsProbabilityMeasure Q := hQ
  let M := Pi.restrict B + (Kp:ENNReal) • Measure.dirac 1 + (Kn:ENNReal) • Measure.dirac (-1)
  have hMS : M Bᶜ = 0 := by simp [M,B,Measure.restrict_apply measurableSet_Icc.compl]
  have hNoY := fun hc => hNoCreep ((Kyprianou.Ch07.pureJumpUBVCreepingInvariantOfMarginalControlV1
    P X b sigma2 Pi hX hNonCompound hTriplet hGaussianZero hUnboundedVariation Q Y b' M
    hY hNC hTY hUV R hClose).mpr hc)
  let c : NNReal := ((1/2-Real.exp (-1))/4 : ℝ).toNNReal
  let C : NNReal := (2*Real.exp 1).toNNReal
  have hc0 : (0:ℝ) < (1/2-Real.exp (-1))/4 := by
    have he : (2:ℝ) < Real.exp 1 := by
      have hh := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
      norm_num at hh ⊢
      exact hh
    have hh := (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num : (0:ℝ) < 2)).mpr he
    rw [Real.exp_neg]
    linarith
  have hc : 0 < c := Real.toNNReal_pos.mpr hc0
  have hC : 0 < C := Real.toNNReal_pos.mpr (by positivity)
  refine ⟨c,C,Kp,hc,hC,?_⟩
  intro e he he1
  let core := Pi.restrict (Icc (-1) e) + (Kn:ENNReal) • Measure.dirac (-1)
  let tail := Pi.restrict (Ioc e 1) + (Kp:ENNReal) • Measure.dirac 1
  let m₁ := (∫⁻ z in Ioc e 1, ENNReal.ofReal z ∂Pi) + (Kp:ENNReal)
  let atom := (m₁ / ENNReal.ofReal e) • Measure.dirac e
  let nu := core + atom
  let W := nu.map (fun z : ℝ => -z)
  obtain ⟨hSplit,hCore,hNu,hCs,hNs,hTail,hAtom,hMf,hTailI,hAtomI,hMom,hRp,hRn,hNvar⟩ :=
    Kyprianou.Ch07.firstMomentPreservingPositiveTailCollapseMeasureV1 Pi Kp Kn e he he1
      ⟨hTriplet.1,hTriplet.2.1⟩ hPositive
  have hTS : Kyprianou.Ch06.IsLevyKhintchineTriplet Q Y b' 0 (core+tail) := by
    rw [← hSplit]
    exact hTY
  obtain ⟨Ω'',m',Q',hQ',Z,b'',R',hZ,hTZ,hZI,hZM,hMclose⟩ :=
    Kyprianou.Ch07.pureJumpCenteredFiniteReplacementV1 Q Y b' core tail atom hY hTS hMean
      hCore hNu hCs (hSplit ▸ hMS) hNs hTail hAtom hTailI hAtomI hMom
  letI : MeasurableSpace Ω'' := m'
  letI : IsProbabilityMeasure Q' := hQ'
  have hNCZ : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess Q' Z := by
    intro hh
    have hR₀ := Kyprianou.Ch06.WorkerA.positiveRegularityUBV Q' Z hZ b'' 0 nu hTZ (by
      rintro ⟨_,hf⟩
      apply hNvar
      have heq : {z : ℝ | |z| < 1} = Ioo (-1:ℝ) 1 := by
        ext z
        change |z| < (1:ℝ) ↔ -1 < z ∧ z < 1
        exact abs_lt
      rwa [heq])
    have hi := Kyprianou.Ch06.compoundPoissonOpenUpperEntranceIsIrregularV1 Q' Z hZ hh
    unfold Kyprianou.Ch06.IsRegularFor at hR₀
    unfold Kyprianou.Ch06.IsIrregularFor at hi
    rw [hR₀] at hi
    exact one_ne_zero hi
  have hNoZ := fun hc => hNoY ((Kyprianou.Ch07.pureJumpUBVCreepingInvariantOfMarginalControlV1
    Q Y b' 0 (core+tail) hY hNC hTS rfl (hSplit ▸ hUV) Q' Z b'' nu
    hZ hNCZ hTZ hNvar R' hMclose).mpr hc)
  obtain ⟨Aplus,Aminus,d,d',hd,_,_,hCreep,hMono,hMo,hPos,hV⟩ :=
    Kyprianou.Ch07.centeredUnitBandTwoSidedVigonMomentComparisonV1 Q' Z b'' nu hZ hNCZ hTZ hNvar hNs hZI hZM
  have hd0 : d = 0 := le_antisymm (le_of_not_gt (fun h => hNoZ (hCreep.mpr h))) hd
  have hp (t : ℝ) (ht : 0 < t) : 0 < Aminus t := (hPos t ht).2.2.2
  have hpre : (fun z : ℝ => -z) ⁻¹' H = N := by
    ext z
    change (0 < -z ∧ -z ≤ 1) ↔ (-1 ≤ z ∧ z < 0)
    constructor <;> intro h <;> exact ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩
  refine ⟨W,Aplus,Aminus,hMo.measurable,(hPos 1 zero_lt_one).2.2.1,
    fun z hz => ⟨(hPos z hz.1).2.2.1,hMono hz.2⟩,fun t ht => hp t ht.1,?_,?_,?_⟩
  · intro t ht
    apply le_trans _ (hV t ht.1.le).2.2.1
    exact le_add_of_nonneg_left (show (0:ENNReal) ≤ _ from bot_le)
  · intro t ht
    have hm : Measurable (fun z : ℝ => ENNReal.ofReal (z*min t z)) := by fun_prop
    change _ ≤ ∫⁻ z in H, ENNReal.ofReal (z*min t z) ∂nu.map (fun z : ℝ => -z)
    rw [setLIntegral_map measurableSet_Ioc hm measurable_neg,hpre,hRn]
    apply lintegral_mono' (Measure.le_add_right le_rfl)
    intro z
    change ENNReal.ofReal ((-z)*min (-z) t) ≤ ENNReal.ofReal ((-z)*min t (-z))
    rw [min_comm (-z) t]
  · have h := (hV 1 zero_le_one).2.1
    simp only [hd0,ENNReal.ofReal_zero,zero_add] at h
    apply h.trans_eq
    congr 1
    have hI : (∫⁻ t in H, ENNReal.ofReal (t*min 1 t/Aminus t) ∂nu) =
        ∫⁻ t in H, ENNReal.ofReal (t^2/Aminus t) ∂nu := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := nu) (measurableSet_Ioc : MeasurableSet H)] with t ht
      rw [min_eq_right ht.2,pow_two]
    rw [hI,hRp,lintegral_add_measure]
    congr 1
    change (∫⁻ t, ENNReal.ofReal (t^2/Aminus t) ∂(m₁ / ENNReal.ofReal e) • Measure.dirac e) =
      ENNReal.ofReal e * m₁ / ENNReal.ofReal (Aminus e)
    rw [lintegral_smul_measure,lintegral_dirac,ENNReal.ofReal_div_of_pos (hp e he),
      ENNReal.ofReal_pow he.le]
    rw [pow_two,smul_eq_mul,← mul_div_assoc,← mul_assoc,ENNReal.div_mul_cancel
      (ENNReal.ofReal_pos.mpr he).ne' ENNReal.ofReal_ne_top,mul_comm m₁]
