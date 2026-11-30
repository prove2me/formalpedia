-- Prove2me | solution 1 for GlobalTheory.exists_global_of_isCoveringMap_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:50:22.428539+00:00
-- url     : https://prove2.me/submissions/b9a49fc7-cb80-4fcd-913b-02afbe078c60

import Mathlib
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLiftGlobalPrimitive
import Theorems.hex_2d.hex_b0.Thm_GlobalTheory_PrimLift_Etale_isOpen_graph
import Theorems.hex_e7.hex_80.Thm_GlobalTheory_PrimLift_Etale_mk_proj_val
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
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (P : Set X → (X → ℂ) → Prop),
    (∀ O f, P O f → IsOpen O) →
    (∀ O O' f, P O f → IsOpen O' → O' ⊆ O → P O' f) →
    (∀ O f (c : ℂ), P O f → P O (fun y => f y + c)) →
    (∀ x, ∃ O f, x ∈ O ∧ P O f) →
    IsCoveringMap (GlobalTheory.PrimLift.Etale.proj P) →
    ∃ F : X → ℂ, ∀ x, ∃ O f, x ∈ O ∧ P O f ∧ Set.EqOn F f O := by
  intro X _ _ _ P hopen hmono hadd hcov hproj
  have x₀ : X := Classical.arbitrary X
  obtain ⟨s, ⟨-, hs⟩, -⟩ :=
    hproj.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀ (Etale.mk P x₀ 0) rfl
  have hsx : ∀ y, Etale.proj P (s y) = y := fun y => congrFun hs y
  refine ⟨fun x => (s x).val, fun x => ?_⟩
  obtain ⟨O, f, hxO, hP⟩ := hcov x
  set c : ℂ := (s x).val - f x with hc
  have hPc := hadd O f c hP
  have hG : IsOpen ((fun y => Etale.mk P y (f y + c)) '' O) := Etale.isOpen_graph hPc
  have hW : IsOpen (s ⁻¹' ((fun y => Etale.mk P y (f y + c)) '' O)) := hG.preimage s.continuous
  refine ⟨O ∩ s ⁻¹' ((fun y => Etale.mk P y (f y + c)) '' O), fun y => f y + c, ⟨hxO, ?_⟩,
    hmono _ _ _ hPc ((hopen O f hP).inter hW) Set.inter_subset_left, ?_⟩
  · refine ⟨x, hxO, ?_⟩
    have e1 : f x + c = (s x).val := by rw [hc]; ring
    show Etale.mk P x (f x + c) = s x
    rw [e1]
    conv_rhs => rw [← Etale.mk_proj_val (s x)]
    rw [hsx x]
  · rintro y ⟨-, z, -, hz⟩
    have hzy : z = y := by
      have h1 := congrArg (Etale.proj P) hz
      rwa [Etale.proj_mk, hsx] at h1
    subst hzy
    have h2 := congrArg Etale.val hz
    rw [Etale.val_mk] at h2
    exact h2.symm
end GlobalTheory
