-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.isCompact_closure_mk_image_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:05:47.6436+00:00
-- url     : https://prove2.me/submissions/b344915e-36d2-4242-b2c0-a708749776c0

import Mathlib
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Theorems.hex_74.hex_96.Thm_GroundTheory_Automorphic_Reduction_rationalGL_le_normOneGL
import Theorems.hex_21.hex_b7.Thm_GroundTheory_Automorphic_Reduction_exists_pos_le_height_of_subset
import Theorems.hex_1f.hex_8a.Thm_GroundTheory_Automorphic_Reduction_exists_isCompact_forall_of_pos_le_height
import Theorems.hex_fe.hex_82.Thm_GroundTheory_Automorphic_AdelicGLn_t2Space
import Theorems.hex_f8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_t2Space
import Theorems.hex_1b.hex_8d.Thm_GroundTheory_Global_IdeleClassGroup_continuous_mk
import Theorems.hex_10.hex_69.Thm_GroundTheory_Global_IdeleGroup_t2Space


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {Y : Set (normOneGL K n)} :
    IsCompact (closure (RightCosetSpace.mk (rationalGLOne K n) '' Y)) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ Y, ∀ x : Fin n → K, x ≠ 0 →
        ε ≤ height (g : AdelicGLn.AdelicGL K n) x := by
  constructor
  · intro hc
    obtain ⟨D, hD, hKD⟩ := RightCosetSpace.exists_isCompact_subset_mk_image _ hc
    obtain ⟨ε, hε, h⟩ := exists_pos_le_height_of_subset (hD.image continuous_subtype_val)
    refine ⟨ε, hε, fun g hg x hx => h _ ?_ x hx⟩
    obtain ⟨d, hdD, hd⟩ := hKD (subset_closure ⟨g, hg, rfl⟩)
    obtain ⟨γ, hγ⟩ := (RightCosetSpace.mk_eq_mk_iff).1 hd
    refine ⟨((γ⁻¹ : rationalGLOne K n) : normOneGL K n), (γ⁻¹ : rationalGLOne K n).2, d, ⟨d, hdD, rfl⟩, ?_⟩
    rw [← hγ]
    change (((γ : normOneGL K n) : AdelicGLn.AdelicGL K n))⁻¹ *
      ((γ : normOneGL K n) * g : AdelicGLn.AdelicGL K n) = g
    rw [inv_mul_cancel_left]
  · rintro ⟨ε, hε, h⟩
    obtain ⟨C, hC, hC'⟩ := exists_isCompact_forall_of_pos_le_height (K := K) (n := n) hε
    set D : Set (normOneGL K n) := Subtype.val ⁻¹' C with hD
    have hDc : IsCompact D := isClosed_normOneGL.isClosedEmbedding_subtypeVal.isCompact_preimage hC
    have hsub : RightCosetSpace.mk (rationalGLOne K n) '' Y ⊆
        RightCosetSpace.mk (rationalGLOne K n) '' D := by
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨_, ⟨γ, rfl⟩, c, hc, hgc⟩ := hC' g g.2 (h g hg)
      have hγ1 : AdelicGLn.diagonal K n γ ∈ normOneGL K n := rationalGL_le_normOneGL ⟨γ, rfl⟩
      have hc1 : c ∈ normOneGL K n := by
        have : c = (AdelicGLn.diagonal K n γ)⁻¹ * g := by rw [← hgc, inv_mul_cancel_left]
        rw [this]
        exact mul_mem (inv_mem hγ1) g.2
      refine ⟨⟨c, hc1⟩, hc, (RightCosetSpace.mk_eq_mk_iff).2
        ⟨⟨⟨_, inv_mem hγ1⟩, ⟨γ⁻¹, map_inv _ _⟩⟩, ?_⟩⟩
      refine Subtype.ext ?_
      change (AdelicGLn.diagonal K n γ)⁻¹ * (g : AdelicGLn.AdelicGL K n) = c
      rw [← hgc]
      exact inv_mul_cancel_left _ _
    have hT2 : T2Space (RightCosetSpace (rationalGLOne K n)) := RightCosetSpace.t2Space _
    have hcl : IsClosed (RightCosetSpace.mk (rationalGLOne K n) '' D) :=
      (hDc.image (RightCosetSpace.continuous_mk _)).isClosed
    exact (hDc.image (RightCosetSpace.continuous_mk _)).of_isClosed_subset isClosed_closure
      (closure_minimal hsub hcl)
end GroundTheory.Automorphic.Reduction
