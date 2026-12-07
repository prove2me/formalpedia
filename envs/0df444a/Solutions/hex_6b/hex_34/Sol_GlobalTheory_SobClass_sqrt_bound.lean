-- Prove2me | solution 1 for GlobalTheory.SobClass.sqrt_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:11:27.70975+00:00
-- url     : https://prove2.me/submissions/f32a8cab-8457-42c6-b66b-6878ef7feeeb

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_6e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSlice
import Definitions.hex_42.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivativePreservesSchwartzStatement
import Definitions.hex_30.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevPointwiseBoundWordsStatement
import Definitions.hex_26.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurablePeriodicArchRestrictionStatement
import Definitions.hex_6e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzPolynomialDecayWordsStatement
import Definitions.hex_1e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevUniformBoundPeriodic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SobClass
namespace GlobalTheory.SobClass
theorem _root_.solution (Q M B t : ℝ) (hQ : 0 ≤ Q) (hM : 1 ≤ M) (hB : 0 ≤ B) (ht : 0 ≤ t) (h : t ^ 2 ≤ Q * (M * B)) :
    t ≤ √Q * (M * (1 + B)) := by
  have h1 : M * B ≤ (M * (1 + B)) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hM) hB]
  have h2 : t ≤ √(Q * (M * B)) := Real.le_sqrt_of_sq_le h
  calc t ≤ √(Q * (M * B)) := h2
    _ = √Q * √(M * B) := Real.sqrt_mul hQ _
    _ ≤ √Q * (M * (1 + B)) := by
        gcongr
        calc √(M * B) ≤ √((M * (1 + B)) ^ 2) := Real.sqrt_le_sqrt h1
          _ = M * (1 + B) := Real.sqrt_sq (by nlinarith)
end GlobalTheory.SobClass
