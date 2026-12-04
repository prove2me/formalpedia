-- Prove2me | solution 2 for GlobalTheory.AdIsom.GlueBase.idem_smul_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:49:09.521663+00:00
-- url     : https://prove2.me/submissions/eee7570c-1279-4062-a926-e85e7a8efb53

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsGlueBaseDataOfIsAdelicGlueVector
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdIsom GlobalTheory.AdIsom.GlueBase
open GlobalTheory.IdemSupport (cP)
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
namespace GlobalTheory.AdIsom.GlueBase
theorem _root_.solution {e : A} (he : e * e = e) (x : M) : e • e • x = e • x := by
  rw [smul_smul, he]
end GlobalTheory.AdIsom.GlueBase
