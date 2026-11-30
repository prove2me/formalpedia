-- Prove2me | solution 1 for GlobalTheory.StabClassCount.count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:07:02.09313+00:00
-- url     : https://prove2.me/submissions/2684e032-0b7c-43f1-adb6-17f53382d717

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationLatticeStatement
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountFiniteIndexSubgroupsStatement
import Definitions.hex_87.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountLatticeStabilizers
import Theorems.hex_1b.hex_d9.Thm_GlobalTheory_StabClassCount_mem_sub
import Theorems.hex_32.hex_49.Thm_GlobalTheory_StabClassCount_act_mul
import Theorems.hex_22.hex_5c.Thm_GlobalTheory_StabClassCount_smul_act_smul
import Theorems.hex_a2.hex_4e.Thm_GlobalTheory_StabClassCount_keep
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.StabClassCount
variable {ι A G : Type} [AddCommGroup A] [Group G] {V : ι → Type} [∀ i, AddCommGroup (V i)]
  (Λ : ∀ i, AddSubgroup (V i)) (φ : ∀ i, A →+ V i) (ρ : ∀ i, G →* AddMonoid.End (V i)) (m : ℕ)
variable {Λ φ ρ m}
namespace GlobalTheory.StabClassCount
theorem _root_.solution (hφ : ∀ i x, φ i x ∈ Λ i) (htf : ∀ i (x : V i), m • x = 0 → x = 0)
    (happ : ∀ v, ∀ y ∈ Λ v, ∃ x, (∃ z ∈ Λ v, φ v x = y + m ^ 2 • z) ∧ ∀ u, u ≠ v → ∃ z ∈ Λ u, φ u x = m ^ 2 • z)
    (T : Finset (AddSubgroup A)) (hT : ∀ H : AddSubgroup A, (∀ x, m ^ 2 • x ∈ H) → H ∈ T) :
    ∃ T' : Finset G, T'.card ≤ T.card ∧ ∀ g : G, (∀ v, ∀ y ∈ Λ v, m • ρ v g y ∈ Λ v ∧ m • ρ v g⁻¹ y ∈ Λ v) →
      ∃ x ∈ T', ∀ v y, y ∈ Λ v ↔ ρ v (x⁻¹ * g) y ∈ Λ v := by
  classical
  let S : G → Prop := fun g => ∀ v, ∀ y ∈ Λ v, m • ρ v g y ∈ Λ v ∧ m • ρ v g⁻¹ y ∈ Λ v
  let f : AddSubgroup A → G := fun H => if h : ∃ g, S g ∧ sub Λ φ ρ m g = H then h.choose else 1
  refine ⟨T.image f, Finset.card_image_le, fun g hg => ?_⟩
  have h : ∃ x, S x ∧ sub Λ φ ρ m x = sub Λ φ ρ m g := ⟨g, hg, rfl⟩
  have hf : f (sub Λ φ ρ m g) = h.choose := dif_pos h
  obtain ⟨hx, e⟩ := h.choose_spec
  refine ⟨h.choose, hf ▸ Finset.mem_image_of_mem f (hT _ fun a => ?_), fun v y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · exact (mem_sub Λ φ ρ m).2 fun u =>
      ⟨m • ρ u g⁻¹ (φ u a), (hg u _ (hφ u a)).2, by rw [smul_act_smul, map_nsmul]⟩
  · exact keep htf happ hg hx e.ge v hy
  · have := keep htf happ hx hg e.le v hy
    rwa [← act_mul, show g⁻¹ * h.choose * (h.choose⁻¹ * g) = 1 by group, map_one] at this
end GlobalTheory.StabClassCount
