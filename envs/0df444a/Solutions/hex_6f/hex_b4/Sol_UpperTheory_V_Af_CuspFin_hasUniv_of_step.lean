-- Prove2me | solution 1 for UpperTheory.V.Af.CuspFin.hasUniv_of_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:03:56.829484+00:00
-- url     : https://prove2.me/submissions/b2b31a31-a765-4611-be75-9362eea8c089

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7f.hex_e5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre
import Definitions.hex_3e.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_HasUnivOfStep
import Theorems.hex_4e.hex_64.Thm_UpperTheory_V_Af_CuspFin_hasUniv_empty
import Theorems.hex_e9.hex_1d.Thm_UpperTheory_V_Af_CuspFin_HasUniv_of_equiv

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
theorem _root_.solution {n : ℕ} (step : ∀ ι : Type, HasUniv ι n → HasUniv (Option ι) n) (ι : Type) [Finite ι] :
    HasUniv ι n :=
  Finite.induction_empty_option (P := fun ι => HasUniv ι n) (fun e h => h.of_equiv e) (hasUniv_empty n)
    (fun {ι} _ h => step ι h) ι
end UpperTheory.V.Af.CuspFin
