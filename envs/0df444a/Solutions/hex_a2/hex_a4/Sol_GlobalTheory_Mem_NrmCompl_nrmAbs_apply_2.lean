-- Prove2me | solution 2 for GlobalTheory.Mem.NrmCompl.nrmAbs_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:36:31.672512+00:00
-- url     : https://prove2.me/submissions/ffd0a0c3-c004-4c50-849d-4e1200ce6f1b

import Mathlib
import Definitions.hex_2c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NrmAbsOfValuationEqExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.NrmCompl
open NumberField IsDedekindDomain
variable {L : Type} [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L))
theorem solution (x : P.adicCompletion L) : nrmAbs P x = ‖x‖ := by 
  rfl
