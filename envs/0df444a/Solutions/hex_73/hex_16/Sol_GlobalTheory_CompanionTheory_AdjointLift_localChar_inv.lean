-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdjointLift.localChar_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:36.255426+00:00
-- url     : https://prove2.me/submissions/0c4fe161-981b-414f-b05f-ff0597cc4584

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_9b.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleCharacterInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3 Ad3.S
open GroundTheory.Global GroundTheory.LocalField
open GroundTheory.Automorphic.GodementSection (localChar)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdjointLift
namespace GlobalTheory.CompanionTheory.AdjointLift
theorem _root_.solution (c : HeckeCharacter ℚ) (v : Pl) :
    localChar c⁻¹ v = (localChar c v)⁻¹ := by
  ext a
  rfl
end GlobalTheory.CompanionTheory.AdjointLift
