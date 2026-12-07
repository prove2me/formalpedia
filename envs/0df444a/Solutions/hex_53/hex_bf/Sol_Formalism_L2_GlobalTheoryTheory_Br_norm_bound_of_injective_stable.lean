-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.norm_bound_of_injective_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:59.361004+00:00
-- url     : https://prove2.me/submissions/a08de642-357a-47a2-9e76-b7eed5eafda5

import Definitions.hex_e9.hex_e9.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfTorsionCharacter
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_cf.hex_2f.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfInjectiveStable
import Theorems.hex_42.hex_c3.Thm_Formalism_L2_GlobalTheoryTheory_Br_normClsAt_holds
import Theorems.hex_e0.hex_f8.Thm_Formalism_L2_GlobalTheoryTheory_Br_norm_bound_of_classes
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (h1 : ClassMapInjective) (h2 : StabiliserMapBijective) : NormBoundAtInfinity :=
  norm_bound_of_classes h1 h2 normClsAt_holds
end Formalism.L2.GlobalTheoryTheory.Br
