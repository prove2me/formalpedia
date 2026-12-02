-- Prove2me | solution 1 for HKOT23.BHH.haar_average_fixed_iff
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:01.93317+00:00
-- url     : https://prove2.me/submissions/e72365a8-2013-4518-b6d9-1b856e45768f

import Definitions.hex_40.hex_fc.Def_HKOT23Verified_HKOT23HaarMomentProjection
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {G E : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    (T : G →* (E →L[ℂ] E)) (hT : Integrable T μ) (x : E) :
    (∫ g,T g ∂μ) x=x ↔ ∀ g,T g x=x := by
  constructor
  · intro hx g
    have he := HKOT23.BHH.haar_representation_left_fixed μ T hT g
    calc
      T g x = T g ((∫ h,T h ∂μ) x) := congrArg (T g) hx.symm
      _ = (T g*(∫ h,T h ∂μ)) x := rfl
      _ = (∫ h,T h ∂μ) x := congrArg (fun S : E →L[ℂ] E => S x) he
      _ = x := hx
  · intro hx
    rw [ContinuousLinearMap.integral_apply hT]
    simp [hx]
