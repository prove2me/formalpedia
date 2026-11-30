-- Prove2me | solution 1 for GlobalTheory.MomOne.ThetaDecomp.inOK_of_im
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:41:45.38247+00:00
-- url     : https://prove2.me/submissions/53b7ae2d-9f35-4281-b3bd-05105eb5ec83

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
import Definitions.hex_30.hex_21.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HeisenbergOperatorsOrthogonalFrameCoords
import Definitions.hex_03.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmThetaEqSumProdTranslates
import Theorems.hex_39.hex_c1.Thm_GlobalTheory_MomOne_ThetaDecomp_wK_re
import Theorems.hex_40.hex_51.Thm_GlobalTheory_MomOne_ThetaDecomp_wK_im

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ThetaDecomp
namespace GlobalTheory.MomOne.ThetaDecomp
theorem _root_.solution {d : ℕ} (hd : 0 < d) {z : ℂ} {k l : ℤ} (h : (h1 d z 1).im = k) (h' : (h1 d z (wK d)).im = l) :
    InOK d z := by
  have hs : Real.sqrt d ≠ 0 := by positivity
  rw [h1, Complex.im_ofReal_mul] at h h'
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, wK_re, wK_im, map_one, Complex.one_re,
    Complex.one_im] at h h'
  have e : Real.sqrt d * (2 / Real.sqrt d) = 2 := by field_simp
  refine ⟨-l, k, Complex.ext ?_ ?_⟩
  · simp [wK_re, wK_im]
    linear_combination (-1) * h' + (1 / 2) * h - z.re / 2 * e
  · simp [wK_re, wK_im]
    linear_combination (Real.sqrt d / 2) * h - z.im / 2 * e
end GlobalTheory.MomOne.ThetaDecomp
