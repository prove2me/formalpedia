-- Prove2me | solution 1 for MassDataIdxStImB.map_sup_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:51:19.078311+00:00
-- url     : https://prove2.me/submissions/be4e26b1-a5e6-4635-bb60-2957f078b718

import Definitions.hex_14.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
import Definitions.hex_11.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GlRedEqOneIff
import Definitions.hex_d5.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParGMapGlRed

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
variable {K Q : Type} [Group K] [Group Q] (ρ : K →* Q) (S' : Subgroup K)
namespace MassDataIdxStImB
theorem _root_.solution : (S' ⊔ ρ.ker).map ρ = S'.map ρ := by
  rw [Subgroup.map_sup, (Subgroup.map_eq_bot_iff ρ.ker).2 le_rfl, sup_bot_eq]
end MassDataIdxStImB
