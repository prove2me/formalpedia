-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_coreLattice_eq_iff_3b0eca2b6c6a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:12:13.477176+00:00
-- url     : https://prove2.me/submissions/56a923b2-15de-4ec8-a3e2-c1bc98979455

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Theorems.hex_c1.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_coreStabilizer_of_coreLattice_eq_dc9303897780
import Theorems.hex_d8.hex_27.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_coreLattice_eq_of_mem_coreStabilizer_3ee256e61c98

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
theorem _root_.solution {g g' : unitaryPoints K E H (FinAdele K)} :
    coreLattice b H g = coreLattice b H g' ↔ g⁻¹ * g' ∈ coreStabilizer b H :=
  ⟨mem_coreStabilizer_of_coreLattice_eq b, coreLattice_eq_of_mem_coreStabilizer b⟩
end GroundTheory.Heights₂.Heights.FiniteCovolume
