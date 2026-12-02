-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_PluckerCover_proof_be7ac0bc041a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:22:26.435168+00:00
-- url     : https://prove2.me/submissions/033d9e8b-54ea-4486-908a-cbbd2d3d9471

import Mathlib
import Definitions.hex_17.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_XiPluckerCover
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_79.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFFibreSum
import Definitions.hex_b4.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PPluckerCover
import Theorems.hex_05.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Inter_PluckerAffineCover_local_rel_12f56c435678

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
open PluckerAffineCover
namespace GroundTheory.Heights₂.Heights.Inter
namespace PluckerCover
theorem _root_.solution : PluckerCover.Statement := by
  intro D S N F hF
  classical
  choose s hs hsw using fun i => local_rel S N F hF i
  let A := Finset.univ.biUnion s
  have hA : ∀ r ∈ A, Good S r := by
    intro r hr
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hr
    exact hs i r hi
  choose! b hb using hA
  refine ⟨A.card, fun j => (A.equivFin.symm j : MRing S.YIdx), fun j => b (A.equivFin.symm j),
    fun j => (hb _ (A.equivFin.symm j).2).1, fun j => (hb _ (A.equivFin.symm j).2).2.1,
    fun j => (hb _ (A.equivFin.symm j).2).2.2, ?_⟩
  intro w hw hr
  by_contra hF0
  simp only [not_exists, ne_eq, not_not] at hF0
  obtain ⟨i, hi⟩ := hw .base
  apply hi
  refine hsw i w (fun r hr' => ?_) (fun l k m => hF0 i l k m)
  have hrA : r ∈ A := Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hr'⟩
  have := hr (A.equivFin ⟨r, hrA⟩)
  simpa using this
end PluckerCover
end GroundTheory.Heights₂.Heights.Inter
