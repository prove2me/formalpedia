-- Prove2me | solution 1 for GlobalTheory.HCXi.ConeZero.continuous_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T05:28:48.092709+00:00
-- url     : https://prove2.me/submissions/60e570f2-7fd4-4bc8-8a6e-3129dc4136f1

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_67.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LintegralGaussianHyperboloidFiberStatement
import Definitions.hex_07.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsConeMeasure
import Theorems.hex_5c.hex_f6.Thm_GlobalTheory_HCXi_ConeZero_continuous_sqLen
import Theorems.hex_d7.hex_52.Thm_GlobalTheory_HCXi_ConeSlice_continuous_sqLen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 GlobalTheory.HCXi
open scoped ENNReal ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.HCXi GlobalTheory.HCXi.ConeZero
namespace GlobalTheory.HCXi.ConeZero
theorem _root_.solution (n : ℕ) : Continuous (param n) := by
  have h := continuous_sqLen n
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [param, Fin.snoc_last]
    fun_prop
  · simp only [param, Fin.snoc_castSucc]
    fun_prop
end GlobalTheory.HCXi.ConeZero
