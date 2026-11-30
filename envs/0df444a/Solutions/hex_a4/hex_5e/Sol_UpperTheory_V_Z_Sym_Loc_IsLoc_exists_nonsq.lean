-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.IsLoc.exists_nonsq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:28:11.630878+00:00
-- url     : https://prove2.me/submissions/b7c6d644-9a25-4ad2-9afa-ead91faf6e86

import Definitions.hex_7a.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_SqrtO
import Definitions.hex_47.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_EvenOfNorm
import Theorems.hex_47.hex_14.Thm_UpperTheory_V_Z_Sym_Loc_IsLoc_char_ne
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
end UpperTheory.V.Z.Sym.Loc
end

set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open IsLocalRing Polynomial QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ : K}
namespace UpperTheory.V.Z.Sym.Loc
namespace IsLoc
theorem _root_.solution (L : IsLoc O Δ) : ∃ ε : Oˣ, ¬ IsSquare (algebraMap O K ε) := by
  haveI := L.frac
  haveI := L.fin
  letI := Fintype.ofFinite (ResidueField O)
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare L.char_ne
  obtain ⟨e, rfl⟩ := residue_surjective c
  have he : IsUnit e := by
    rw [← residue_ne_zero_iff_isUnit]
    intro h0
    apply hc
    rw [h0]
    exact ⟨0, by simp⟩
  refine ⟨he.unit, ?_⟩
  rintro ⟨t, ht⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨x, z, hz, rfl⟩ := IsFractionRing.div_surjective (A := O) t
  have hz0 : z ≠ 0 := nonZeroDivisors.ne_zero hz
  have hz' : algebraMap O K z ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hz
  rw [IsUnit.unit_spec] at ht
  have h0 : x ^ 2 - e * z ^ 2 = 0 := by
    apply IsFractionRing.injective O K
    simp only [map_sub, map_mul, map_pow, map_zero, ht]
    field_simp
    ring
  obtain ⟨k, x', z', hx, hz2, hu⟩ := exists_common_pow_factor_coprime_units hπ x z (Or.inr hz0)
  have hw := isUnit_sq_sub_mul_sq_of_not_isSquare_residue e hc x' z' hu
  have e3 : π ^ (2 * k) * (x' ^ 2 - e * z' ^ 2) = 0 := by
    rw [← h0, hx, hz2]
    ring
  rcases mul_eq_zero.1 e3 with h | h
  · exact pow_ne_zero _ hπ.ne_zero h
  · exact hw.ne_zero h
end IsLoc
end UpperTheory.V.Z.Sym.Loc
