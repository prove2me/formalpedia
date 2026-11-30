-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_smul_mem_coreLattice_a3aca2a7fb8b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:21:04.658797+00:00
-- url     : https://prove2.me/submissions/bdeffb42-2a38-45b0-8d61-34b9f2c7e477

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Theorems.hex_48.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_smul_mem_integralCore_3bf142707e10
import Theorems.hex_80.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_coreLattice_64e605e7cd30
import Theorems.hex_47.hex_55.Thm_GroundTheory_Automorphic_toFinAdele_mul_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Automorphic
  GroundTheory.Global
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable (H : Matrix ι ι E)
variable {H}
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
theorem _root_.solution {g : unitaryPoints K E H (FinAdele K)} {x : ι → K ⊗[K] E}
    (hx : x ∈ coreLattice b H g) (β : 𝓞 E) : ((1 : K) ⊗ₜ[K] (β : E)) • x ∈ coreLattice b H g := by
  rw [mem_coreLattice, toFinAdele_mul_smul, tensorMap_tmul, map_one, mulVec_smul]
  exact smul_mem_integralCore b hx β
end GroundTheory.Heights₂.Heights.FiniteCovolume
