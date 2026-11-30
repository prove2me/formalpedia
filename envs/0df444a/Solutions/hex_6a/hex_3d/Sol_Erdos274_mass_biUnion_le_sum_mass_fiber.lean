-- Prove2me | solution 1 for Erdos274.mass_biUnion_le_sum_mass_fiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:15:41.338551+00:00
-- url     : https://prove2.me/submissions/b31b5f96-1057-48b4-ac04-2420610bf457

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Theorems.hex_4f.hex_27.Thm_Erdos274_mass_mono
public import Theorems.hex_05.hex_b2.Thm_Erdos274_mass_biUnion_le
public import Theorems.hex_41.hex_79.Thm_Erdos274_mass_union_eq
public import Theorems.hex_39.hex_90.Thm_Erdos274_divisorClosure_image
public import Theorems.hex_57.hex_21.Thm_Erdos274_divisorMass_image_mul

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
namespace Erdos274
theorem _root_.solution {κ γ : Type*} [Fintype κ] [Fintype γ]
    {p : ℕ} (hp : p ≠ 0) (hγ : Fintype.card γ = p)
    (w W : κ → ℕ) (hw0 : ∀ j, w j ≠ 0)
    (J : γ → Finset κ) (cross : Finset κ)
    (hcrossW : ∀ j ∈ cross, W j = p * w j)
    (hlocalW : ∀ j ∉ cross, W j = w j)
    (hcrossJ : ∀ j ∈ cross, ∀ c, j ∈ J c)
    (hallJ : ∀ j : κ, ∃ c, j ∈ J c) :
    mass (Finset.univ.biUnion fun j ↦ (W j).divisors) ≤
      ∑ c : γ, mass ((J c).biUnion fun j ↦ (w j).divisors) := by
  classical
  set A : Finset ℕ := cross.biUnion fun j ↦ (w j).divisors with hA
  set C : Finset ℕ := cross.biUnion fun j ↦ (W j).divisors with hC
  set B : γ → Finset ℕ := fun c ↦ ((J c) \ cross).biUnion fun j ↦ (w j).divisors
    with hB
  have hAC : A ⊆ C := by
    intro d hd
    obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.mp hd
    refine Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
    rw [Nat.mem_divisors] at hdj ⊢
    refine ⟨?_, ?_⟩
    · rw [hcrossW j hj]
      exact hdj.1.trans (dvd_mul_left _ _)
    · rw [hcrossW j hj]
      exact Nat.mul_ne_zero hp (hw0 j)
  -- Scaling: the crossing sizes contribute `p` times their fiber mass.
  have hCA : mass C = p * mass A := by
    have h2 : cross.image W = (cross.image w).image (p * ·) := by
      rw [Finset.image_image]
      exact Finset.image_congr fun j hj ↦ hcrossW j hj
    calc mass C = divisorMass (cross.image W) := by
          rw [divisorMass, divisorClosure_image, hC]
      _ = divisorMass ((cross.image w).image (p * ·)) := by rw [h2]
      _ = p * divisorMass (cross.image w) := by
          refine divisorMass_image_mul hp _ ?_
          rintro r hr
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hr
          exact hw0 j
      _ = p * mass A := by rw [divisorMass, divisorClosure_image, hA]
  -- Each fiber's family dominates the crossing part plus its local part.
  have hsub : ∀ c, A ∪ B c ⊆ (J c).biUnion fun j ↦ (w j).divisors := by
    intro c d hd
    rcases Finset.mem_union.mp hd with hdA | hdB
    · obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.mp hdA
      exact Finset.mem_biUnion.mpr ⟨j, hcrossJ j hj c, hdj⟩
    · obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.mp hdB
      exact Finset.mem_biUnion.mpr ⟨j, (Finset.mem_sdiff.mp hj).1, hdj⟩
  -- The crossing closure and the local parts cover all divisors of the `W j`.
  have hcover : Finset.univ.biUnion (fun j ↦ (W j).divisors) ⊆
      C ∪ Finset.univ.biUnion B := by
    intro d hd
    obtain ⟨j, -, hdj⟩ := Finset.mem_biUnion.mp hd
    by_cases hj : j ∈ cross
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, hj, hdj⟩)
    · obtain ⟨c, hc⟩ := hallJ j
      rw [hlocalW j hj] at hdj
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨c, Finset.mem_univ c, Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_sdiff.mpr ⟨hc, hj⟩, hdj⟩⟩)
  have hsdiff : (Finset.univ.biUnion B) \ C ⊆
      Finset.univ.biUnion fun c ↦ B c \ A := by
    intro d hd
    obtain ⟨hdB, hdC⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp hdB
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c,
      Finset.mem_sdiff.mpr ⟨hc, fun hdA ↦ hdC (hAC hdA)⟩⟩
  calc mass (Finset.univ.biUnion fun j ↦ (W j).divisors)
      ≤ mass (C ∪ Finset.univ.biUnion B) := mass_mono hcover
    _ = mass C + mass ((Finset.univ.biUnion B) \ C) := mass_union_eq _ _
    _ ≤ p * mass A + mass (Finset.univ.biUnion fun c ↦ B c \ A) := by
        rw [hCA]
        exact Nat.add_le_add_left (mass_mono hsdiff) _
    _ ≤ p * mass A + ∑ c : γ, mass (B c \ A) :=
        Nat.add_le_add_left (mass_biUnion_le _ _) _
    _ = ∑ c : γ, (mass A + mass (B c \ A)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hγ,
          smul_eq_mul]
    _ = ∑ c : γ, mass (A ∪ B c) :=
        Finset.sum_congr rfl fun c _ ↦ (mass_union_eq A (B c)).symm
    _ ≤ ∑ c : γ, mass ((J c).biUnion fun j ↦ (w j).divisors) :=
        Finset.sum_le_sum fun c _ ↦ mass_mono (hsub c)
end Erdos274
