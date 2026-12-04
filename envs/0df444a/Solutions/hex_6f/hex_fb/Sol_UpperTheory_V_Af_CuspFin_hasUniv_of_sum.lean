-- Prove2me | solution 1 for UpperTheory.V.Af.CuspFin.hasUniv_of_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:00:45.969886+00:00
-- url     : https://prove2.me/submissions/c9aea800-fbc8-441a-a41d-ae55ffcb3545

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7f.hex_e5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre
import Definitions.hex_3e.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_HasUnivOfStep
import Theorems.hex_e9.hex_1d.Thm_UpperTheory_V_Af_CuspFin_HasUniv_of_equiv
import Theorems.hex_6f.hex_b4.Thm_UpperTheory_V_Af_CuspFin_hasUniv_of_step
import Theorems.hex_5e.hex_97.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.CuspFin
namespace UpperTheory.V.Af.CuspFin
theorem _root_.solution {n : ℕ} (one : HasUniv Unit n)
    (sum : ∀ ι κ : Type, HasUniv ι n → HasUniv κ n → HasUniv (ι ⊕ κ) n) (ι : Type) [Finite ι] : HasUniv ι n :=
  hasUniv_of_step (fun ι h => (sum ι Unit h one).of_equiv (Equiv.optionEquivSumPUnit ι).symm) ι
end UpperTheory.V.Af.CuspFin
