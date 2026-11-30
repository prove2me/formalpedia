-- Prove2me | solution 1 for GlobalTheory.MomOne.ThetaDecomp.cmLatticeHermitianForm_im_int_of_mem_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:09:36.800025+00:00
-- url     : https://prove2.me/submissions/c1da6ef0-3550-4fd3-9623-fda940449c62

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
theorem _root_.solution {d : ℕ} (hd : 0 < d) {x y : ℂ} (hx : InOK d x) (hy : InOK d y) : ∃ k : ℤ, (h1 d x y).im = k := by
  obtain ⟨u, v, rfl⟩ := hx
  obtain ⟨u', v', rfl⟩ := hy
  have hs : Real.sqrt d ≠ 0 := by positivity
  refine ⟨v * u' - u * v', ?_⟩
  rw [h1, Complex.im_ofReal_mul]
  simp [wK_re, wK_im]
  field_simp
  ring
end GlobalTheory.MomOne.ThetaDecomp
