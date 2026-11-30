-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.J.bigM_reg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:14:42.861136+00:00
-- url     : https://prove2.me/submissions/764a6d85-2ff2-449e-9ec3-acf8ce6f7d1d

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_a5.hex_46.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_ProductIdentities
import Definitions.hex_0e.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_DeterminantDerivative_BigRep
import Theorems.hex_b0.hex_93.Thm_P2M_PositivityTheory_Rg_Cz_J_regFun_mul__2976cb7144b3
import Theorems.hex_e0.hex_41.Thm_P2M_PositivityTheory_Rg_Cz_J_regFun_prod__f770d783208b
import Theorems.hex_89.hex_59.Thm_PositivityTheory_Rg_Cz_J_regFun_entry
import Theorems.hex_fa.hex_4e.Thm_PositivityTheory_Rg_Cz_J_regFun_zpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable {Q : Type} [Fintype Q] [DecidableEq Q]
namespace PositivityTheory.Rg.Cz.J
theorem _root_.solution (lab : Q → (E →+* ℂ)) (s : ℤ) (I J : Q → Fin a) :
    (fun y => bigM lab s y I J) ∈ regFun E a :=
  regFun_mul' (regFun_zpow (-s)) (regFun_prod' _ _ fun p _ => regFun_entry (lab p) (I p) (J p))
end PositivityTheory.Rg.Cz.J
