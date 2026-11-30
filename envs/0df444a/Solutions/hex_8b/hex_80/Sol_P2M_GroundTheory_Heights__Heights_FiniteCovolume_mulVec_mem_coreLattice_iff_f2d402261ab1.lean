-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_mulVec_mem_coreLattice_iff_f2d402261ab1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:07:45.197264+00:00
-- url     : https://prove2.me/submissions/54c199bf-8273-4f22-920e-8aaabc5d83a9

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Theorems.hex_80.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_coreLattice_64e605e7cd30
import Theorems.hex_74.hex_fc.Thm_GroundTheory_Automorphic_toFinAdele_mulVec
import Theorems.hex_10.hex_ac.Thm_GroundTheory_Automorphic_unitaryMat_inv_mul
import Theorems.hex_c9.hex_bd.Thm_GroundTheory_Automorphic_unitaryMat_mul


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
theorem _root_.solution (γ : unitaryPoints K E H K) (g : unitaryPoints K E H (FinAdele K))
    (x : ι → K ⊗[K] E) :
    unitaryMat γ *ᵥ x ∈ coreLattice b H (finDiag H γ * g) ↔ x ∈ coreLattice b H g := by
  rw [mem_coreLattice, mem_coreLattice, toFinAdele_mulVec, _root_.mul_inv_rev, unitaryMat_mul,
    mulVec_mulVec, Matrix.mul_assoc, unitaryMat_inv_mul, Matrix.mul_one]
end GroundTheory.Heights₂.Heights.FiniteCovolume
