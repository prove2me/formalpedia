-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.AdmF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:32:52.229632+00:00
-- url     : https://prove2.me/submissions/0d2ba9f8-889f-4015-b7d3-a16f6db7af96

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_2c.hex_b1.Thm_Formalism_MainNotions_GlobalTheoryTheory_gram0Def
import Theorems.hex_37.hex_11.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_gBig_fam
import Theorems.hex_75.hex_04.Thm_Formalism_MainNotions_product_first_zeroth_parts_stabiliser_admissible_of_level
import Theorems.hex_59.hex_3d.Thm_Formalism_MainNotions_product_first_zeroth_parts_theta_conditions_of_theta_theorem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
namespace _root_.Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C22 C₄ C₅ : ℝ) (h22 : TaylorLogMetric.ConclusionOnFamily Fm C22)
    (h59 : UnusedSlot33.ConclusionOnFamily Fm C₄ C₅)
    (hP : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), StandardLattice.Conclusion4p (Fm.D x i) (Fm.ex x hx i).lev)
    (hT : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (i : Fm.Ix x) (u : (Fm.D x i).what₂.Word), IncidenceTransportConditions (Fm.D x i) u) :
    product_first_zeroth_parts.AdmF Fm := by
  obtain ⟨x0, hT⟩ := hT
  refine ⟨max x0 (max 3 (Fm.x1 + 1)), fun x hx i u => ?_⟩
  have hxa : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : 3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : Fm.x1 < x := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    linarith
  obtain ⟨h0, hTr, hBs, P, h4⟩ := hT x hxa i u
  obtain ⟨G, g1, g2, g3⟩ := product_first_zeroth_parts.theta_conditions_of_theta_theorem (Fm.D x i) C22 (h22 x i)
  exact ⟨P, G, h0, product_first_zeroth_parts.stabiliser_admissible_of_level _ (Fm.ex x hx1 i).lev u (h59 x hx1 i).2.2.2.2.2.2.2.1 (gram0Def _)
    (hP x hx1 i u) (JDB.gBig_fam Fm x hx3 hx1 i), g1, g2, g3, h4, hTr, hBs⟩
end _root_.Formalism.MainNotions.product_first_zeroth_parts
end Formalism.MainNotions.GlobalTheoryTheory
