-- Prove2me | solution 1 for GlobalTheory.StabClassCount.keep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:02:46.473787+00:00
-- url     : https://prove2.me/submissions/effe56cf-a1f8-416a-bfe7-6aa2f1e3bc05

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationLatticeStatement
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountFiniteIndexSubgroupsStatement
import Definitions.hex_87.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountLatticeStabilizers
import Theorems.hex_1b.hex_d9.Thm_GlobalTheory_StabClassCount_mem_sub
import Theorems.hex_32.hex_49.Thm_GlobalTheory_StabClassCount_act_mul
import Theorems.hex_f5.hex_47.Thm_GlobalTheory_StabClassCount_inv_act
import Theorems.hex_22.hex_5c.Thm_GlobalTheory_StabClassCount_smul_act_smul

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
theorem _root_.solution (htf : ∀ i (x : V i), m • x = 0 → x = 0)
    (happ : ∀ v, ∀ y ∈ Λ v, ∃ x, (∃ z ∈ Λ v, φ v x = y + m ^ 2 • z) ∧ ∀ u, u ≠ v → ∃ z ∈ Λ u, φ u x = m ^ 2 • z)
    {g x : G} (hg : ∀ v, ∀ y ∈ Λ v, m • ρ v g y ∈ Λ v ∧ m • ρ v g⁻¹ y ∈ Λ v)
    (hx : ∀ v, ∀ y ∈ Λ v, m • ρ v x y ∈ Λ v ∧ m • ρ v x⁻¹ y ∈ Λ v)
    (e : sub Λ φ ρ m g ≤ sub Λ φ ρ m x) (v : ι) {y : V v} (hy : y ∈ Λ v) : ρ v (x⁻¹ * g) y ∈ Λ v := by
  obtain ⟨a, ⟨z, hz, h1⟩, h2⟩ := happ v _ (hg v y hy).1
  have ha : a ∈ sub Λ φ ρ m g := by
    refine (mem_sub Λ φ ρ m).2 fun u => ?_
    by_cases hu : u = v
    · subst hu
      exact ⟨y + m • ρ u g⁻¹ z, add_mem hy (hg u z hz).2, by rw [map_add, smul_add, smul_act_smul, h1]⟩
    · obtain ⟨w, hw, h3⟩ := h2 u hu
      exact ⟨m • ρ u g⁻¹ w, (hg u w hw).2, by rw [smul_act_smul, h3]⟩
  obtain ⟨y', hy', h4⟩ := (mem_sub Λ φ ρ m).1 (e ha) v
  have h5 := congrArg (ρ v x⁻¹) (h4.trans h1)
  rw [map_nsmul, inv_act, map_add, map_nsmul, map_nsmul, ← act_mul] at h5
  have h6 : ρ v (x⁻¹ * g) y = y' - m • ρ v x⁻¹ z := by
    refine sub_eq_zero.1 (htf v _ ?_)
    rw [smul_sub, smul_sub, h5, smul_smul, sq]
    abel
  rw [h6]
  exact sub_mem hy' (hx v z hz).2
end GlobalTheory.StabClassCount
