-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_component_mem_dabefc8cccf1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:31:25.106579+00:00
-- url     : https://prove2.me/submissions/e95472e9-1009-4c03-9a9f-97d841ef5122

import Mathlib
import Definitions.hex_06.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearCover
import Definitions.hex_6a.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGradedSubmodules
import Definitions.hex_f6.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CycDim
import Definitions.hex_03.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearCover
import Theorems.hex_3c.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_weight_blockDeg_apply_681ab301bef4
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_1f.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_cyc_exists_blockComponent
import Theorems.hex_32.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_cyc_isHomogeneous_of_isMultiHomogIdeal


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
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearCover
theorem _root_.solution {A : Ideal (MRingOver S ι)} (hA : IsMultiHomogIdeal A) {v : MRingOver S ι}
    (hv : v ∈ A) (D : K → ℕ) : weightedHomogeneousComponent (blockDeg (ι := ι)) D v ∈ A := by
  obtain ⟨g, hg, hcoeff⟩ :=
    cyc_exists_blockComponent (fun k => cyc_isHomogeneous_of_isMultiHomogIdeal hA k) D Finset.univ hv
  convert hg using 1
  ext m
  rw [coeff_weightedHomogeneousComponent, hcoeff]
  have e : Finsupp.weight (blockDeg (ι := ι)) m = D ↔ ∀ k ∈ Finset.univ, ∑ i, m ⟨k, i⟩ = D k := by
    constructor
    · intro h k _
      rw [← weight_blockDeg_apply, h]
    · intro h
      funext k
      rw [weight_blockDeg_apply]
      exact h k (Finset.mem_univ k)
  by_cases h : ∀ k ∈ Finset.univ, ∑ i, m ⟨k, i⟩ = D k
  · rw [if_pos h, if_pos (e.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (e.1 h'))]
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearCover
