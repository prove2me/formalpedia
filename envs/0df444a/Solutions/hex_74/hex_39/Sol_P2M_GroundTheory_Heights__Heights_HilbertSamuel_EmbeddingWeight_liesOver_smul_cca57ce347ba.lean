-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_EmbeddingWeight_liesOver_smul_cca57ce347ba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:24:53.475136+00:00
-- url     : https://prove2.me/submissions/7b918112-de02-4060-a217-08ec0b80509d

import Mathlib
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_21.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEmbeddingWeight
import Theorems.hex_53.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_eval_smul_homog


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Set ComplexConjugate Manifold
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.EmbeddingWeight
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.EmbeddingWeight
theorem _root_.solution {Ω F : Type} [Field Ω] [Field F] [Algebra F Ω]
    {y : (Σ k, ι k) → Ω} {sg : F →+* ℂ} {z : (Σ k, ι k) → ℂ} (hz : LiesOver y sg z) (c : K → ℂ) :
    LiesOver y sg (fun p => c p.1 * z p) := by
  intro d g h θ hg hh hgh
  rw [eval_smul_homog g d hg, eval_smul_homog h d hh, hz d g h θ hg hh hgh]
  ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.EmbeddingWeight
