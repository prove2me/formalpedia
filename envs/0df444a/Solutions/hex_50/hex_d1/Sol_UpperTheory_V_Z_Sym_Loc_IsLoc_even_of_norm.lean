-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.IsLoc.even_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:25:36.314544+00:00
-- url     : https://prove2.me/submissions/477830c8-0e1f-4e07-b031-bf1aa0f034e7

import Definitions.hex_7a.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_SqrtO
import Definitions.hex_47.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_EvenOfNorm
import Theorems.hex_da.hex_d7.Thm_UpperTheory_V_Z_Sym_Loc_sqrtO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace UpperTheory.V.Z.Sym.Loc
open IsLocalRing Polynomial QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ : K}
private theorem isUnit_sq_sub_mul_sq_of_not_isSquare_residue (ε : O) (hε : ¬ IsSquare (residue O ε)) (x y : O)
    (h : IsUnit x ∨ IsUnit y) : IsUnit (x ^ 2 - ε * y ^ 2) := by
  rw [← residue_ne_zero_iff_isUnit]
  intro h0
  simp only [map_sub, map_mul, map_pow] at h0
  by_cases hy : residue O y = 0
  · have hx : residue O x = 0 := by
      rw [hy] at h0
      have : residue O x ^ 2 = 0 := by linear_combination h0
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    rcases h with h | h
    · exact (residue_ne_zero_iff_isUnit x).2 h hx
    · exact (residue_ne_zero_iff_isUnit y).2 h hy
  · apply hε
    refine ⟨residue O x / residue O y, ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hy hy)]
    linear_combination -h0
private theorem exists_common_pow_factor_coprime_units {π : O} (hπ : Irreducible π) (x y : O) (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ (k : ℕ) (x' y' : O), x = π ^ k * x' ∧ y = π ^ k * y' ∧ (IsUnit x' ∨ IsUnit y') := by
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by tauto
    obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hπ
    exact ⟨n, 0, v, by simp [hx], by ring, Or.inr v.isUnit⟩
  by_cases hy : y = 0
  · obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ
    exact ⟨m, u, 0, by ring, by simp [hy], Or.inl u.isUnit⟩
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ
  obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hπ
  rcases le_total m n with hmn | hnm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact ⟨m, u, v * π ^ d, by ring, by ring, Or.inl u.isUnit⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact ⟨n, u * π ^ d, v, by ring, by ring, Or.inr v.isUnit⟩
private theorem not_isSquare_residue_of_not_isSquare (L : IsLoc O Δ) (ε : Oˣ) (hε : ¬ IsSquare (algebraMap O K ε)) :
    ¬ IsSquare (residue O (ε : O)) := by
  rintro ⟨c, hc⟩
  obtain ⟨r₀, rfl⟩ := residue_surjective c
  have hε0 : residue O (ε : O) ≠ 0 := (ε.isUnit.map (residue O)).ne_zero
  have hr₀ : IsUnit r₀ := by
    rw [← residue_ne_zero_iff_isUnit]
    intro h0
    rw [h0, mul_zero] at hc
    exact hε0 hc
  obtain ⟨r, hr, -⟩ := sqrtO O K Δ L ε r₀ hr₀ (by
    rw [← residue_eq_zero_iff, map_sub, map_pow, hc, sq, sub_self])
  apply hε
  exact ⟨algebraMap O K r, by rw [← map_mul, ← sq, hr]⟩
end UpperTheory.V.Z.Sym.Loc
end

set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open IsLocalRing Polynomial QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ : K}
namespace UpperTheory.V.Z.Sym.Loc
namespace IsLoc
theorem _root_.solution (L : IsLoc O Δ) (ε : Oˣ) (hε : ¬ IsSquare (algebraMap O K ε)) {a b : K}
    (h : a ^ 2 - algebraMap O K ε * b ^ 2 ≠ 0) : EvenVal O (a ^ 2 - algebraMap O K ε * b ^ 2) := by
  haveI := L.frac
  have hres := not_isSquare_residue_of_not_isSquare L ε hε
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨x1, z1, hz1, rfl⟩ := IsFractionRing.div_surjective (A := O) a
  obtain ⟨y1, z2, hz2, rfl⟩ := IsFractionRing.div_surjective (A := O) b
  have hz1' : algebraMap O K z1 ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hz1
  have hz2' : algebraMap O K z2 ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hz2
  have heq : (algebraMap O K x1 / algebraMap O K z1) ^ 2
      - algebraMap O K ε * (algebraMap O K y1 / algebraMap O K z2) ^ 2
      = algebraMap O K ((x1 * z2) ^ 2 - ε * (y1 * z1) ^ 2) / (algebraMap O K (z1 * z2)) ^ 2 := by
    simp only [map_sub, map_mul, map_pow]
    field_simp
  rw [heq] at h ⊢
  have hnz : x1 * z2 ≠ 0 ∨ y1 * z1 ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply h
    rw [hc.1, hc.2]
    simp
  obtain ⟨k, x', y', hx, hy, hu⟩ := exists_common_pow_factor_coprime_units hπ _ _ hnz
  have hw := isUnit_sq_sub_mul_sq_of_not_isSquare_residue (ε : O) hres x' y' hu
  have hπ0 : algebraMap O K π ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective O K)]
    exact hπ.ne_zero
  have hzz : algebraMap O K (z1 * z2) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hz1' hz2'
  refine ⟨hw.unit, algebraMap O K π ^ k / algebraMap O K (z1 * z2),
    div_ne_zero (pow_ne_zero _ hπ0) hzz, ?_⟩
  rw [hx, hy, IsUnit.unit_spec]
  simp only [map_sub, map_mul, map_pow]
  field_simp
end IsLoc
end UpperTheory.V.Z.Sym.Loc
