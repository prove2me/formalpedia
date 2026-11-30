-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseMonoBasis_mono_mem_sec_da037dfb602d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:37:21.586559+00:00
-- url     : https://prove2.me/submissions/f8175403-a918-4cad-9664-bdfbe91b1134

import Mathlib
import Definitions.hex_9b.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsVeroneseChiParts
import Definitions.hex_ba.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseGenDeg
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_56.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseMonoBasis
import Theorems.hex_ee.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseMonoBasis_sec_x_eq_3ee2006ad68c
import Theorems.hex_a2.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_adtEnum_sum
import Theorems.hex_87.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_aeval_monoZ
import Theorems.hex_e2.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_monoZ_isHomogeneous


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
open scoped Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseMonoBasis
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseMonoBasis
theorem _root_.solution (D n : ℕ) (k : Fin (Finset.Nat.antidiagonalTuple (D + 1) (2 * n)).card) :
    (∏ i, Veronese.t D i ^ adtEnum D (2 * n) k i) ∈ sec ℤ (Veronese.x D) n := by
  rw [sec_x_eq]
  refine Submodule.mem_map.mpr ⟨monoZ (adtEnum D (2 * n) k),
    (mem_homogeneousSubmodule _ _).mpr (monoZ_isHomogeneous (adtEnum_sum D (2 * n) k)), ?_⟩
  rw [AlgHom.toLinearMap_apply, aeval_monoZ]
end GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseMonoBasis
