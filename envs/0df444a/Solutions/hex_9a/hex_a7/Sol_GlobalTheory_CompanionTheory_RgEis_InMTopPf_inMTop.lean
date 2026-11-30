-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEis.InMTopPf.inMTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:59:51.759143+00:00
-- url     : https://prove2.me/submissions/de717837-cc0f-4fa0-91f3-dd653836f336

import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_35.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfForallInM
import Theorems.hex_3b.hex_65.Thm_GlobalTheory_CompanionTheory_RgEis_InMTopPf_isOpen_isClosed
import Theorems.hex_fc.hex_6c.Thm_GlobalTheory_CompanionTheory_RgEis_InMTopPf_eq_zero_of_forall_inM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology
open PositivityTheory.RgEis PositivityTheory.RgEis.TF
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEis GlobalTheory.CompanionTheory.RgEis.InMTopPf
variable {k : Type} [Field k] [NumberField k]
namespace GlobalTheory.CompanionTheory.RgEis.InMTopPf
theorem _root_.solution : InMTop := fun k _ _ =>
  ⟨fun M hM => isOpen_isClosed M hM, fun x hx => eq_zero_of_forall_inM x hx⟩
end GlobalTheory.CompanionTheory.RgEis.InMTopPf
