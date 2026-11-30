-- Prove2me | solution 1 for GlobalTheory.TwistDet.over_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:15:45.351177+00:00
-- url     : https://prove2.me/submissions/be39b09b-5f8d-4f24-9524-46fc50398620

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcSymmAlgebraMapHost
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Theorems.hex_07.hex_5f.Thm_GlobalTheory_TwistDet_isConjPl_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.AntiRamConj
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7}
namespace GlobalTheory.TwistDet
theorem _root_.solution {P v : PlE D.host} (h : Over P v) : Over v P :=
  h.elim (fun e => Or.inl e.symm) fun c => Or.inr (isConjPl_symm c)
end GlobalTheory.TwistDet
