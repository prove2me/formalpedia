-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_shortLatticeBasis_33534a7449e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:40:44.214443+00:00
-- url     : https://prove2.me/submissions/444a5374-b475-4350-b549-4fe05f61c699

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_77.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLatticeCount
import Definitions.hex_aa.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallBallVolume
import Definitions.hex_4e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_UnipotentCharacter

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics Module
noncomputable section
variable {r : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (L : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology L]
    [IsZLattice ℝ L] (S : Set (EuclideanSpace ℝ (Fin r))) (hSL : S ⊆ L)
    (hLS : (L : Set (EuclideanSpace ℝ (Fin r))) ⊆ Submodule.span ℝ S) {c : ℝ} (hc : ∀ v ∈ S, ‖v‖ ≤ c) :
    Nonempty (ShortLatticeBasis L c) := by
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent ℝ S
  have htop : Submodule.span ℝ b = ⊤ := by
    rw [hspan, eq_top_iff, ← IsZLattice.span_top (K := ℝ) (L := L)]
    exact Submodule.span_le.2 hLS
  let bb : Basis b ℝ (EuclideanSpace ℝ (Fin r)) :=
    Basis.mk hli (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, htop])
  let e : b ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin r))) := bb.indexEquiv (finBasis ℝ _)
  exact ⟨{ vec := fun i => ((e.symm i : b) : EuclideanSpace ℝ (Fin r))
           mem := fun i => hSL (hbS (e.symm i).2)
           linearIndependent := hli.comp e.symm e.symm.injective
           norm_le := fun i => hc _ (hbS (e.symm i).2) }⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel
