-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_isOpen_coreStabilizer_ea2c99b2b5be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:36:48.454152+00:00
-- url     : https://prove2.me/submissions/a70079c7-9235-47a2-a2e3-d07f1bdd4ea8

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Theorems.hex_c4.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isOpen_integralCore_072b0d64a350
import Theorems.hex_c3.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isCompact_integralCore_85e4746d7063
import Theorems.hex_6d.hex_22.Thm_GroundTheory_Automorphic_continuous_unitaryMat_mulVec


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
variable (H)
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
theorem _root_.solution :
    IsOpen (coreStabilizer b H : Set (unitaryPoints K E H (FinAdele K))) := by
  have hΛo := isOpen_integralCore (ι := ι) b
  have hΛc := isCompact_integralCore (ι := ι) b
  have hA := continuous_unitaryMat_mulVec (K := K) H (FinAdele K) (ι := ι)
  have hsub : ({1} : Set (unitaryPoints K E H (FinAdele K))) ×ˢ
      (integralCore ι b : Set (ι → FinAdele K ⊗[K] E)) ⊆
      (fun p : unitaryPoints K E H (FinAdele K) × (ι → FinAdele K ⊗[K] E) =>
        unitaryMat p.1 *ᵥ p.2) ⁻¹' (integralCore ι b : Set (ι → FinAdele K ⊗[K] E)) := by
    rintro ⟨g, x⟩ ⟨hg, hx⟩
    rw [Set.mem_singleton_iff] at hg
    subst hg
    show unitaryMat (1 : unitaryPoints K E H (FinAdele K)) *ᵥ x ∈ integralCore ι b
    rw [show unitaryMat (1 : unitaryPoints K E H (FinAdele K)) = 1 from rfl, Matrix.one_mulVec]
    exact hx
  obtain ⟨u, v, hu, -, h1u, hΛv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hΛc (hΛo.preimage hA) hsub
  have h1 : (1 : unitaryPoints K E H (FinAdele K)) ∈ u := h1u rfl
  have hmem : ∀ g ∈ u, ∀ x ∈ integralCore ι b, unitaryMat g *ᵥ x ∈ integralCore ι b := by
    intro g hg x hx
    have := huv (Set.mk_mem_prod hg (hΛv hx))
    rw [Set.mem_preimage] at this
    exact this
  have h1' : (1 : unitaryPoints K E H (FinAdele K)) ∈ (fun g => g⁻¹) ⁻¹' u := by
    show (1 : unitaryPoints K E H (FinAdele K))⁻¹ ∈ u
    rw [inv_one]
    exact h1
  have hW : u ∩ (fun g => g⁻¹) ⁻¹' u ∈ 𝓝 (1 : unitaryPoints K E H (FinAdele K)) :=
    Filter.inter_mem (hu.mem_nhds h1) ((hu.preimage continuous_inv).mem_nhds h1')
  refine Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset hW ?_)
  rintro g ⟨hg, hg'⟩ x hx
  exact ⟨hmem g hg x hx, hmem g⁻¹ hg' x hx⟩
end GroundTheory.Heights₂.Heights.FiniteCovolume
