-- Prove2me | solution 1 for Formalism.L2.Col.disjoint_of_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:06:38.574228+00:00
-- url     : https://prove2.me/submissions/3e71632d-4276-46ca-8361-5dd40cbfb6c6

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Theorems.hex_b7.hex_a1.Thm_Formalism_L2_Col_moveHyp_of_ok


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP)
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) (u : Pr.Word) : Disjoint (Pr.vT u) Pr.vGs := by
  rw [Finset.disjoint_left]
  intro P hP hP'
  exact ((moveHyp_of_ok hPr u ⟨P, hP⟩).sg ⟨P, hP'⟩).1 rfl
end Formalism.L2.Col
