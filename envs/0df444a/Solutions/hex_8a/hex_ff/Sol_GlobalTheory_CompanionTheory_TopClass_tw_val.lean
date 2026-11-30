-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TopClass.tw_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:53:27.417272+00:00
-- url     : https://prove2.me/submissions/abfc4376-b12f-46bf-b7e9-12a43c98e4aa

import Mathlib
import Definitions.hex_96.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_DiscreteSeriesTopClasses_StTopClass
import Definitions.hex_b6.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceSingleMulSingle
import Theorems.hex_c8.hex_73.Thm_GlobalTheory_CompanionTheory_TopClass_cjHom_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TopClass
open PositivityTheory.RgTw
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.TopClass
theorem _root_.solution {k : G n} (hk : k ∈ KU n) (d : G n) : (tw k d).val = cjHom k.val (isUnit_det_G k) d.val := by
  have h : th k = k := hk
  rw [tw, h, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, cjHom_apply]
end GlobalTheory.CompanionTheory.TopClass
