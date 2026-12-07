-- Prove2me | solution 2 for GlobalTheory.LocalLift.resInv_residue
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:45:34.742394+00:00
-- url     : https://prove2.me/submissions/b899bd8c-ce26-474a-845b-3a4ad1f0bed3

import Mathlib
import Definitions.hex_bf.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleLagrangianTransverseFieldStatement
import Definitions.hex_94.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleIsUnitDetLocalInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.LocalLift
theorem solution {O : Type} [CommRing O] [IsLocalRing O] (c : O →+* O)
    (hc : ∀ x, c (c x) = x) (x : O) :
    resInv c hc (IsLocalRing.residue O x) = IsLocalRing.residue O (c x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
