-- Prove2me | solution 1 for GlobalTheory.AutInhab.hasSignature_inst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:01:30.499349+00:00
-- url     : https://prove2.me/submissions/6241976f-7f13-4ead-9537-bd0a63da8e42

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_13.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureExists
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_cc.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisExtra
import Definitions.hex_ec.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InclEIntMem
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Theorems.hex_b8.hex_fa.Thm_GlobalTheory_AutInhab_hasSignature_of_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain Formalism.MainNotions.S Formalism.UG
open scoped TensorProduct
open GlobalTheory GlobalTheory.AutInhab
namespace GlobalTheory.AutInhab
theorem _root_.solution (I : AutInst) (v : InfinitePlace I.F) :
    HasSignature (I.J.map (I.φ v)) (I.pAt v) (I.qAt v) :=
  hasSignature_of_frame (I.P_unit v) (I.P_spec v)
end GlobalTheory.AutInhab
