-- Prove2me | solution 1 for WlocSk.OneP.unit_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:20:07.443733+00:00
-- url     : https://prove2.me/submissions/516c2ed5-e37a-4564-8a64-9c958e3d0567

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_c5.hex_54.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_UnitMulStar
import Theorems.hex_4a.hex_c2.Thm_WlocSk_OneP_unit_star_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Matrix
open scoped InnerProductSpace
open WlocSk WlocSk.OneP
variable {n : ℕ}
namespace WlocSk.OneP
theorem _root_.solution {u : Matrix (Fin n) (Fin n) ℂ} (hu : u ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    u⁻¹ = uᴴ := Matrix.inv_eq_left_inv (unit_star_mul hu)
end WlocSk.OneP
