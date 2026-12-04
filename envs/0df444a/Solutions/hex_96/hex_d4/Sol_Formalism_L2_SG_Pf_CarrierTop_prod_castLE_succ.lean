-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierTop.prod_castLE_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:14:40.490688+00:00
-- url     : https://prove2.me/submissions/f7bfd2d9-2371-4bc5-a94d-9ac334f458d5

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions
open Formalism.MainNotions.S (Point ptMat ptEntry)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierTop
open Formalism.L2.SG.RealObj
variable {r : ℕ}
namespace Formalism.L2.SG.Pf.CarrierTop
theorem _root_.solution (x : Fin (r + 1) → ℂ) (h : r + 1 ≤ r + 1) :
    ∏ i : Fin (r + 1), x (Fin.castLE h i) = (∏ i : Fin r, x (Fin.castLE (Nat.le_succ r) i)) * x (Fin.last r) := by
  rw [Fin.prod_univ_castSucc]
  rfl
end Formalism.L2.SG.Pf.CarrierTop
