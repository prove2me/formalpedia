-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_ann_isMaximal_1dd394830103
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:48:51.340361+00:00
-- url     : https://prove2.me/submissions/cf753976-4bf1-4012-912d-7aa9b2e28358

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
import Definitions.hex_64.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCoords
import Theorems.hex_74.hex_54.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_mem_ann_0ca7d8c8cc60
import Theorems.hex_32.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_decomp_3dc8e05e4f35


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField Matrix StackedExceptionalFirstGeometric
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {F F' : HermLattice K i}
namespace GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
theorem _root_.solution (hle : F'.lattice ≤ F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {y : Fin i → K} (hyF : y ∈ F.lattice) (hy : y ∉ F'.lattice) : (ann F'.lattice y).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => hy (by simpa using mem_ann.mp h), fun J x hJ hx hxJ => ?_⟩
  obtain ⟨z, hz, ν, hzν⟩ := exists_decomp hle hcov (F.lattice.smul_mem x hyF) (mem_ann.not.mp hx) hyF
  have h1 : 1 - ν * x ∈ ann F'.lattice y := by
    rw [mem_ann, sub_smul, one_smul, mul_smul, sub_eq_of_eq_add hzν]
    exact hz
  have h2 := J.add_mem (hJ h1) (J.mul_mem_left ν hxJ)
  rwa [sub_add_cancel] at h2
end GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
