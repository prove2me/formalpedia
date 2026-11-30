-- Prove2me | solution 1 for Formalism.BasicNotions.DGamMink.smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:15:32.610305+00:00
-- url     : https://prove2.me/submissions/d5a62f34-a38d-4b1b-bb0e-1d4ee6f5f169

import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_0d.hex_76.Def_Formalism_FlagUnipotentLattices_CardSubmodulesAndLinearEquivBounds
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Theorems.hex_22.hex_94.Thm_Formalism_BasicNotions_prime_le_of_dvd_minkM
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions
open Formalism.HermitianLatticeCounting.S6 (minkowskiM minkowskiExp)
namespace Formalism.BasicNotions
namespace DGamMink
theorem _root_.solution {D : D7} (h : DGamMink D) (hD : DGamDef D) (u : D.what₂.Word) (p : ℕ) (hp : p.Prime)
    (hd : p ∣ (D.mem u).C.DGam) : p ≤ 2 * D.R.f * D.R.N D.R.m + 1 := by
  rw [h.mem hD u] at hd; exact prime_le_of_dvd_minkM hp hd
end DGamMink
end Formalism.BasicNotions
