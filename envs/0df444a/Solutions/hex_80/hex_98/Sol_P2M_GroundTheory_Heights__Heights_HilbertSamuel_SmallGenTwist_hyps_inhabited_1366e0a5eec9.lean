-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_hyps_inhabited_1366e0a5eec9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:29:28.312401+00:00
-- url     : https://prove2.me/submissions/2b034906-e6a0-4405-9ce4-92f0776c5c46

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Theorems.hex_de.hex_39.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isSmallGeneratedDatum_fs_f80541e75b56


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
noncomputable section
open ProjLine
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace SmallGenTwist
theorem _root_.solution :
    ∃ (n : ℕ) (w : Fin n → FnField), (∀ j, w j ∈ chartLat (ι := GlobalTheory (Fin 2)) y fsLine1.a 1) ∧
      KH.GeneratesOn (ι := GlobalTheory (Fin 2)) y fsLine1.a w ∧
      ∀ j, IsSmallH (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) y fsLine1 1 (w j) :=
  isSmallGeneratedDatum_fs.gen
end SmallGenTwist
end GroundTheory.Heights₂.Heights.HilbertSamuel
