-- Prove2me | solution 1 for MassDataIdxStImB.nuG_map_glRed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:37:00.758377+00:00
-- url     : https://prove2.me/submissions/3a6a2e8f-4c31-4bf4-8516-97cc5a93e3a7

import Definitions.hex_14.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
import Definitions.hex_11.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GlRedEqOneIff
import Definitions.hex_d5.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParGMapGlRed
import Theorems.hex_16.hex_18.Thm_MassDataIdxStImB_lift_zero
import Theorems.hex_d8.hex_97.Thm_MassDataIdxStImB_lift_one
import Theorems.hex_d6.hex_94.Thm_MassDataIdxStImB_isUpUni_map
import Theorems.hex_c5.hex_07.Thm_MassDataIdxStImB_parG_map_glRed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStImB
open Matrix Formalism.FourierDecayAlt.S3 MassDataIdxStIm MassDataIdxRed
open Formalism.DoubleCosetMeasures (IsUpUni)
variable {A B : Type} [CommRing A] [CommRing B] {r k : ℕ}
variable [Nontrivial B] (π : A →+* B) (hπ : Function.Surjective π)
include hπ
namespace MassDataIdxStImB
theorem _root_.solution : (nuG A r k).map (glRed π) = nuG B r k :=
  parG_map_glRed π hπ _ _ (fun _ hh => isUpUni_map π (map_zero π) (map_one π) hh)
    (fun _ hh => isUpUni_map _ (lift_zero π hπ) (lift_one π hπ) hh)
end MassDataIdxStImB
