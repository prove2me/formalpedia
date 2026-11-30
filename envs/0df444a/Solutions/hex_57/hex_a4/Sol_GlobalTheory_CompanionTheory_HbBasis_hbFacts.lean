-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HbBasis.hbFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:49:46.011839+00:00
-- url     : https://prove2.me/submissions/0409d1e0-9f8a-4abb-a3dc-814e59025a2c

import Mathlib
import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_fc.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceActionDeterminant
import Definitions.hex_49.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundFacts
import Theorems.hex_ea.hex_42.Thm_GlobalTheory_CompanionTheory_HbBasis_sum_hb_mul_self
import Theorems.hex_19.hex_bb.Thm_GlobalTheory_CompanionTheory_HbBasis_hOf_coords
import Theorems.hex_1f.hex_c7.Thm_GlobalTheory_CompanionTheory_HbBasis_coords_hOf
import Theorems.hex_ce.hex_fa.Thm_GlobalTheory_CompanionTheory_HbBasis_hOf_isHermitian
import Theorems.hex_91.hex_46.Thm_GlobalTheory_CompanionTheory_HbBasis_sum_trace_smul_hb
import Theorems.hex_cb.hex_ed.Thm_GlobalTheory_CompanionTheory_HbBasis_oPt_mem_cone
import Theorems.hex_ac.hex_82.Thm_GlobalTheory_CompanionTheory_TwistHomotopy_hb_conjTranspose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HbBasis
open PositivityTheory.RgTw (Mat hb)
open PositivityTheory.RgBcC
open PositivityTheory.RgBcC.LfSt
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.HbBasis
theorem _root_.solution : HbFacts := fun _ =>
  ⟨GlobalTheory.CompanionTheory.TwistHomotopy.hb_conjTranspose, GlobalTheory.CompanionTheory.TopClass.trace_hb_mul_hb, fun _ hH => hOf_coords hH,
    coords_hOf, hOf_isHermitian, sum_hb_mul_self, sum_trace_smul_hb, oPt_mem_cone⟩
end GlobalTheory.CompanionTheory.HbBasis
