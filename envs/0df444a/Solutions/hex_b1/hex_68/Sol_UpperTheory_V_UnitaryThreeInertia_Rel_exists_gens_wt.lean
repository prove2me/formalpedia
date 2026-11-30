-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Rel.exists_gens_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:13:13.812018+00:00
-- url     : https://prove2.me/submissions/edf60f2b-03b1-4e37-a7a4-164c71e2cf6f

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
import Theorems.hex_1b.hex_ea.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_exists_span_of_card_le
import Theorems.hex_bb.hex_75.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_decompose_mem_of_mem_Kj
import Theorems.hex_01.hex_8d.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_sub_decompose_mem_Kj
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Rel
variable {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] [IsCO O A]
  (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜]
namespace UpperTheory.V.UnitaryThreeInertia.Rel
theorem _root_.solution [Finite A] [Finite (ResidueField O)] {J : Ideal A} (hJ : J.IsHomogeneous 𝒜) (j : ℤ) (n : ℕ)
    (hc : Nat.card (J.map (Ideal.Quotient.mk (Kj 𝒜 J j))) ≤ Nat.card (ResidueField O) ^ n) :
    ∃ f : Fin n → A, (∀ i, f i ∈ J ∧ f i ∈ 𝒜 j) ∧
      ∀ x ∈ J, (DirectSum.decompose 𝒜 x j : A) ∈ Ideal.span (Set.range f) ⊔ maximalIdeal A * J := by
  set I := J.map (Ideal.Quotient.mk (Kj 𝒜 J j)) with hI
  have hl : ∀ y : I, ∃ x, (x ∈ J ∧ x ∈ 𝒜 j) ∧ Ideal.Quotient.mk (Kj 𝒜 J j) x = y := fun y => by
    obtain ⟨x, hx, e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 y.2
    refine ⟨_, ⟨hJ j hx, SetLike.coe_mem _⟩, ?_⟩
    rw [← e]
    exact (Ideal.Quotient.eq.2 (sub_decompose_mem_Kj 𝒜 hJ j hx)).symm
  choose s hs hs' using hl
  haveI : Finite (A ⧸ Kj 𝒜 J j) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨g, hg⟩ := exists_span_of_card_le (O := O) (M := I) (fun c hc y => Subtype.ext (by
    rw [Submodule.coe_smul_of_tower, ← hs' y, Submodule.coe_zero, ← Ideal.Quotient.mkₐ_eq_mk O, ← map_smul,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Algebra.smul_def]
    exact Ideal.mem_sup_left (Ideal.mul_mem_mul (map_nonunit _ _ hc) (hs y).1))) n hc
  refine ⟨fun i => s (g i), fun i => hs _, fun x hx => ?_⟩
  have hx' := hJ j hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun O).1
    (hg ▸ Submodule.mem_top : (⟨_, Ideal.mem_map_of_mem _ hx'⟩ : I) ∈ Submodule.span O (Set.range g))
  have h1 : (DirectSum.decompose 𝒜 x j : A) - ∑ i, c i • s (g i) ∈ Kj 𝒜 J j := by
    rw [← Ideal.Quotient.eq]
    have := congrArg Subtype.val hc
    simp only [AddSubmonoidClass.coe_finset_sum, Submodule.coe_smul_of_tower] at this
    rw [← this, ← Ideal.Quotient.mkₐ_eq_mk O, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Ideal.Quotient.mkₐ_eq_mk, hs']
  have h2 := decompose_mem_of_mem_Kj 𝒜 hJ j h1
  rw [DirectSum.decompose_of_mem_same 𝒜 (sub_mem (SetLike.coe_mem _)
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hs _).2))] at h2
  rw [← add_sub_cancel (∑ i, c i • s (g i)) (DirectSum.decompose 𝒜 x j : A)]
  exact Submodule.add_mem_sup (Ideal.sum_mem _ fun i _ =>
    Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨i, rfl⟩)) h2
end UpperTheory.V.UnitaryThreeInertia.Rel
