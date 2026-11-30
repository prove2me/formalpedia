-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_scaleL_I_abd09d9b4c6c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:40:30.598174+00:00
-- url     : https://prove2.me/submissions/00ccff15-0f43-40a9-a7ca-90f468615580

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_4f.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithModel
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecondVeronese
import Definitions.hex_a5.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseSemipos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.Veronese
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.Veronese
theorem _root_.solution (D : ℕ) (w : Ix (Idx D) → ℂ) : scaleL D (Complex.I • w) = Complex.I • scaleL D w :=
  (scaleLin D).map_smul Complex.I w
end GroundTheory.Heights₂.Heights.HilbertSamuel.Veronese
