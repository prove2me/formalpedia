-- Prove2me | solution 1 for GlobalTheory.LogDerProj.res_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:54:34.759673+00:00
-- url     : https://prove2.me/submissions/eed4d136-44ce-41c7-94c1-7341b843f53c

import Mathlib
import Definitions.hex_ce.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogDerivationExtensionBasicOpen
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtLAlgebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_ed.hex_65.Thm_GlobalTheory_InfAdeleCM_ext_algebraMap
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDerProj
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (f : R) [IsLocalization.Away f S]
include f
variable {k : Type} [CommRing k]
namespace GlobalTheory.LogDerProj
theorem _root_.solution (φ : k →+* R) (J : Ideal R) (D : logSub φ J) (r : R) :
    (res (S := S) f φ J D).1 (algebraMap R S r) = algebraMap R S (D.1 r) :=
  ext_algebraMap f D.1 r
end GlobalTheory.LogDerProj
