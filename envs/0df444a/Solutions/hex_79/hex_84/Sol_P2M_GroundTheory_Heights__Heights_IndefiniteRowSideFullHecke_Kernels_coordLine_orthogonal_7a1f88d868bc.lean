-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Kernels_coordLine_orthogonal_7a1f88d868bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:16:26.456801+00:00
-- url     : https://prove2.me/submissions/e5ea5130-f3a7-406d-88ed-1728a7c90fd2

import Mathlib
import Definitions.hex_11.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_LatticeBundleObjects
import Definitions.hex_59.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ImportsMore
import Definitions.hex_8e.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ImportsTer
import Definitions.hex_8a.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ImportsBis
import Definitions.hex_ee.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_SingleMemIdealLattice
import Theorems.hex_49.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Kernels_mem_coordLine_b2c790866ef5
import Theorems.hex_f6.hex_28.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Kernels_matrixMetric_inner_one_tmul_c11a04f23944


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kernels
open NumberField NumberField.ComplexEmbedding Matrix GroundTheory.Heights₂.Heights TensorProduct
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kernels
theorem _root_.solution {n : ℕ} (a : Fin n → FractionalIdeal (𝓞 K)⁰ K)
    (d : (K →+* ℂ) → Fin n → ℝ) (hd : ∀ σ x, 0 < d σ x) (hc : ∀ σ x, d (conjugate σ) x = d σ x) :
    IsOrthogonalFamily (latticeBundle a d hd hc) (coordLine a) := by
  intro σ x y hxy l hl l' hl'
  refine (matrixMetric_inner_one_tmul (idealLattice a) (diagMetric d) (diagMetric_posDef hd)
    (diagMetric_conj hc) σ l l').trans ?_
  simp only [diagMetric, mulVec_diagonal, dotProduct, embVec, Pi.star_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : z = x
  · subst hz
    simp [mem_coordLine.mp hl' z hxy]
  · simp [mem_coordLine.mp hl z hz]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kernels
