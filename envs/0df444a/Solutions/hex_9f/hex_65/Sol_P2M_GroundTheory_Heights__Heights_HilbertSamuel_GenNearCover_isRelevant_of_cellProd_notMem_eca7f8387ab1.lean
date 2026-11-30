-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_isRelevant_of_cellProd_notMem_eca7f8387ab1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:19:23.724542+00:00
-- url     : https://prove2.me/submissions/57f21cfa-a36d-41d3-9e5e-c67c2888e6bb

import Mathlib
import Definitions.hex_06.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearCover
import Definitions.hex_6a.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGradedSubmodules
import Definitions.hex_f6.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CycDim
import Definitions.hex_03.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearCover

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearCover
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {S : Type*} [CommRing S] {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*}
  [∀ k, Fintype (ι k)]
omit [DecidableEq K] [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearCover
theorem _root_.solution {I : ∀ k, Finset (ι k)} (hI : ∀ k, (I k).Nonempty)
    {W : Ideal (MRingOver S ι)} (hW : cellProd S I ∉ W) : IsRelevant W := by
  intro k
  obtain ⟨i, hi⟩ := hI k
  refine ⟨i, fun hX => hW ?_⟩
  have h1 : (X ⟨k, i⟩ : MRingOver S ι) ∣ ∏ j ∈ I k, (X ⟨k, j⟩ : MRingOver S ι) :=
    Finset.dvd_prod_of_mem (fun j => (X ⟨k, j⟩ : MRingOver S ι)) hi
  have h2 : (∏ j ∈ I k, (X ⟨k, j⟩ : MRingOver S ι)) ∣ cellProd S I :=
    Finset.dvd_prod_of_mem (fun l => ∏ j ∈ I l, (X ⟨l, j⟩ : MRingOver S ι)) (Finset.mem_univ k)
  obtain ⟨c, hc⟩ := h1.trans h2
  rw [hc]
  exact W.mul_mem_right c hX
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearCover
