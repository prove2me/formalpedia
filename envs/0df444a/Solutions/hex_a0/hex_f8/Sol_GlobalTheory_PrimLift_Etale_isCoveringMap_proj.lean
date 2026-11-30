-- Prove2me | solution 1 for GlobalTheory.PrimLift.Etale.isCoveringMap_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:45:46.206833+00:00
-- url     : https://prove2.me/submissions/59ebb704-269e-4031-a27f-750a7e0d1734

import Mathlib
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph
import Definitions.hex_f0.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCoveringMap
import Theorems.hex_23.hex_8f.Thm_GlobalTheory_PrimLift_SphericalEisensteinCover_mem_graph_iff
import Theorems.hex_d2.hex_92.Thm_GlobalTheory_PrimLift_SphericalEisensteinCover_continuous_proj
import Theorems.hex_2d.hex_b0.Thm_GlobalTheory_PrimLift_Etale_isOpen_graph
import Theorems.hex_f0.hex_c4.Thm_GlobalTheory_PrimLift_Etale_proj_mk
import Theorems.hex_04.hex_47.Thm_GlobalTheory_PrimLift_Etale_val_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrimLift.Etale.proj_mk
attribute [local simp] GlobalTheory.PrimLift.Etale.val_mk



set_option autoImplicit false
open GlobalTheory.PrimLift
open GlobalTheory.PrimLift.SphericalEisensteinCover
namespace GlobalTheory.PrimLift.Etale
theorem _root_.solution
    {X : Type} [TopologicalSpace X] (P : Set X → (X → ℂ) → Prop)
    (hopen : ∀ O f, P O f → IsOpen O)
    (hmono : ∀ O O' f, P O f → IsOpen O' → O' ⊆ O → P O' f)
    (hadd : ∀ O f (c : ℂ), P O f → P O (fun y => f y + c))
    (hcov : ∀ x, ∃ O f, x ∈ O ∧ P O f)
    (heq : ∀ O f g, P O f → P O g → IsOpen {y | y ∈ O ∧ f y = g y}) :
    IsCoveringMap (GlobalTheory.PrimLift.Etale.proj P) := by
  have hproj := continuous_proj hopen hmono hadd hcov
  intro x
  obtain ⟨O, f, hxO, hP⟩ := hcov x
  letI : TopologicalSpace ℂ := ⊥
  haveI : DiscreteTopology ℂ := ⟨rfl⟩
  have hO : IsOpen O := hopen _ _ hP
  let H : Etale.proj P ⁻¹' O ≃ₜ O × ℂ :=
    { toFun := fun e => (⟨Etale.proj P e.1, e.2⟩, e.1.val - f (Etale.proj P e.1))
      invFun := fun p => ⟨Etale.mk P p.1.1 (f p.1.1 + p.2), p.1.2⟩
      left_inv := by
        intro e
        apply Subtype.ext
        show Etale.mk P _ _ = e.1
        rw [add_sub_cancel]
        rfl
      right_inv := by
        intro p
        ext <;> simp
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · exact (hproj.comp continuous_subtype_val).subtype_mk _
        · rw [continuous_discrete_rng]
          intro c
          have hG := Etale.isOpen_graph (hadd _ _ c hP)
          convert hG.preimage continuous_subtype_val using 1
          ext e
          simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_graph_iff]
          constructor
          · intro h
            refine ⟨e.2, ?_⟩
            rw [← h]
            ring
          · rintro ⟨_, h⟩
            rw [h]
            ring
      continuous_invFun := by
        apply Continuous.subtype_mk
        apply continuous_generateFrom_iff.mpr
        rintro S ⟨O', g, hP'', rfl⟩
        have hU : ∀ c : ℂ, IsOpen {y : O | (y : X) ∈ O ∩ O' ∧ f y + c = g y} := by
          intro c
          have hOO' : IsOpen (O ∩ O') := hO.inter (hopen _ _ hP'')
          have h1 : P (O ∩ O') (fun y => f y + c) :=
            hmono _ _ _ (hadd _ _ c hP) hOO' Set.inter_subset_left
          have h2 : P (O ∩ O') g := hmono _ _ _ hP'' hOO' Set.inter_subset_right
          exact (heq _ _ _ h1 h2).preimage continuous_subtype_val
        have : (fun p : O × ℂ => Etale.mk P p.1.1 (f p.1.1 + p.2)) ⁻¹'
            ((fun y => Etale.mk P y (g y)) '' O') =
            ⋃ c : ℂ, {y : O | (y : X) ∈ O ∩ O' ∧ f y + c = g y} ×ˢ {c} := by
          ext ⟨y, c⟩
          simp only [Set.mem_preimage, mem_graph_iff, Etale.proj_mk, Etale.val_mk, Set.mem_iUnion,
            Set.mem_prod, Set.mem_setOf_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨c, ⟨⟨y.2, h1⟩, h2⟩, rfl⟩
          · rintro ⟨c', ⟨⟨_, h1⟩, h2⟩, rfl⟩
            exact ⟨h1, h2⟩
        show IsOpen ((fun p : O × ℂ => Etale.mk P p.1.1 (f p.1.1 + p.2)) ⁻¹'
            ((fun y => Etale.mk P y (g y)) '' O'))
        rw [this]
        exact isOpen_iUnion fun c => (hU c).prod (isOpen_discrete _) }
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ℂ)
    ⟨inferInstance, O, hxO, hO, hO.preimage hproj, H, fun e => rfl⟩
end GlobalTheory.PrimLift.Etale
