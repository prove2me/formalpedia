-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_hyps_inhabited_eba869e68d19
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:30:33.305476+00:00
-- url     : https://prove2.me/submissions/13d888bb-571b-4707-a21a-60720dd08c47

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Theorems.hex_37.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_coord_mem_chartLat_6852cb6ab808
import Theorems.hex_59.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_generatesOn_coords_50c56330d638
import Theorems.hex_9d.hex_44.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isSmallH_coord_cf309642648b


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
namespace SectionBounded
theorem _root_.solution :
    (∀ j : Fin 2, y ⟨(), j⟩ ∈ chartLat (ι := GlobalTheory (Fin 2)) y fsLine1.a 1) ∧
      KH.GeneratesOn (ι := GlobalTheory (Fin 2)) y fsLine1.a (fun j : Fin 2 => y ⟨(), j⟩) ∧
      ∀ j : Fin 2, IsSmallH (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) y fsLine1 1 (y ⟨(), j⟩) :=
  ⟨coord_mem_chartLat, generatesOn_coords, isSmallH_coord⟩
end SectionBounded
end GroundTheory.Heights₂.Heights.HilbertSamuel
