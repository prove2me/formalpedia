-- Prove2me | solution 1 for Formalism.HermitianLattices.FiltrationBoundaryCriterion.PfM.coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:32:05.45288+00:00
-- url     : https://prove2.me/submissions/9a1572a1-5550-4b91-a1e9-c3034ed97372

import Mathlib
import Definitions.hex_31.hex_dd.Def_Formalism_GL3MeanSquares_OrbitPointsDistinct
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_cd.hex_ad.Def_Formalism_BehrendSets_TranslateMean
import Definitions.hex_e8.hex_58.Def_Formalism_BehrendSets_FinalE
import Definitions.hex_9a.hex_ee.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferenceStableUnderAction
import Theorems.hex_4f.hex_62.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfM_orbitsInt
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.FiltrationBoundaryCriterion
open Formalism.HermitianLattices.FiltrationBoundaryCriterion.PfM
open Formalism.HermitianLattices.FiltrationBoundaryCriterion Formalism.FrobeniusOrbits
namespace Formalism.HermitianLattices.FiltrationBoundaryCriterion.PfM
theorem _root_.solution {e : ℕ} (ι : HGrp e ≃* Multiplicative (ZMod (2 ^ e))) (φ τ : GG e)
    (hφ : φ.1 = c0 ∨ φ.1 = ((1 : ℤˣ), (-1 : ℤˣ))) (i : ℤ) :
    Multiplicative.toAdd (ι (placeOf (φ ^ i * τ)).2) =
      Multiplicative.toAdd (ι τ.2) + i • Multiplicative.toAdd (ι φ.2) := by
  rw [((orbitsInt e φ hφ).2 τ i).2.1, map_mul, map_zpow, toAdd_mul, toAdd_zpow, add_comm]
end Formalism.HermitianLattices.FiltrationBoundaryCriterion.PfM
