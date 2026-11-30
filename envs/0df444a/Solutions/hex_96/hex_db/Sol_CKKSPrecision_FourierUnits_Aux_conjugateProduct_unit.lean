-- Prove2me | solution 1 for CKKSPrecision.FourierUnits.Aux.conjugateProduct_unit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:43:18.004401+00:00
-- url     : https://prove2.me/submissions/ce7f4351-507a-4a56-9c74-d986c7359d79

import Definitions.hex_45.hex_3d.Def_CKKSPrecision_FourierUnits_fourier_construction

set_option autoImplicit false

namespace CKKSAux_fldU

open CKKSPrecision.FourierUnits

theorem zeta_prim (m : ℕ+) : IsPrimitiveRoot (zeta m) (m : ℕ) :=
  IsCyclotomicExtension.zeta_spec (m : ℕ) ℚ (K m)

theorem zeta_mem (m : ℕ+) : zeta m ∈ R m := Algebra.subset_adjoin rfl

theorem zeta_pow_mem (m : ℕ+) (n : ℕ) : zeta m ^ n ∈ R m := Subalgebra.pow_mem _ (zeta_mem m) n

theorem zeta_inv_mem (m : ℕ+) : (zeta m)⁻¹ ∈ R m := by
  have h := (zeta_prim m).pow_eq_one
  have hne : zeta m ≠ 0 := (zeta_prim m).ne_zero (NeZero.ne _)
  have : (zeta m)⁻¹ = zeta m ^ ((m : ℕ) - 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel m.pos, h]
  rw [this]; exact zeta_pow_mem m _

theorem aut_mem (m : ℕ+) (σ : K m ≃ₐ[ℚ] K m) {x : K m} (hx : x ∈ R m) : σ x ∈ R m := by
  have hle : R m ≤ (R m).comap (σ : K m →+* K m).toIntAlgHom := by
    apply Algebra.adjoin_le
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    show σ (zeta m) ∈ R m
    rw [← (zeta_prim m).autToPow_spec ℚ σ]
    exact zeta_pow_mem m _
  exact hle hx

/-- integral units inside `Kˣ` -/
def G (m : ℕ+) : Subgroup (K m)ˣ where
  carrier := {u | (u : K m) ∈ R m ∧ ((u⁻¹ : (K m)ˣ) : K m) ∈ R m}
  mul_mem' := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]; exact Subalgebra.mul_mem _ ha.1 hb.1
    · rw [mul_inv_rev, Units.val_mul]; exact Subalgebra.mul_mem _ hb.2 ha.2
  one_mem' := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_one]; exact Subalgebra.one_mem _
    · rw [inv_one, Units.val_one]; exact Subalgebra.one_mem _
  inv_mem' := by
    intro a ha
    exact ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

theorem map_mem (m : ℕ+) (σ : K m ≃ₐ[ℚ] K m) {u : (K m)ˣ} (hu : u ∈ G m) :
    Units.map (σ : K m →* K m) u ∈ G m := by
  refine ⟨?_, ?_⟩
  · rw [Units.coe_map]; exact aut_mem m σ hu.1
  · rw [← map_inv, Units.coe_map]; exact aut_mem m σ hu.2

end CKKSAux_fldU

open CKKSPrecision.FourierUnits CKKSAux_fldU in
theorem solution (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q)
    (n : Fin (r : ℕ) → ℤ) :
    ∃ u : (R (conductor r))ˣ, ((u : R (conductor r)) : K (conductor r)) = conjugateProduct r n := by
  set m := conductor r with hm
  have hmv : (m : ℕ) = 4 * (r : ℕ) := rfl
  have hζ := zeta_prim m
  set ζ := zeta m with hζdef
  have hζne : ζ ≠ 0 := hζ.ne_zero (NeZero.ne _)
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by omega)
  have h1ζ : (1 : K m) - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ1)
  -- coprimality of 5 with m
  have hcop : Nat.Coprime 5 (m : ℕ) := by
    obtain ⟨q, hq⟩ := hp
    rw [hmv, hq, show 4 * 2 ^ q = 2 ^ (q + 2) by rw [pow_add]; ring]
    exact Nat.Coprime.pow_right _ (by decide)
  obtain ⟨b, -, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega)
  have hζ5b : (ζ ^ 5) ^ b = ζ := by
    rw [← pow_mul, pow_eq_pow_mod _ hζ.pow_eq_one, hb, pow_one]
  -- u0 and its inverse in R
  set w : K m := ζ ^ 2 * ∑ i ∈ Finset.range b, (ζ ^ 5) ^ i with hw
  have hc5 : c m 5 = ∑ i ∈ Finset.range 5, ζ ^ i := by
    unfold c
    rw [← hζdef, div_eq_iff h1ζ]
    have := geom_sum_mul ζ 5
    linear_combination this
  have hu0w : initialUnit r * w = 1 := by
    have hs := geom_sum_mul (ζ ^ 5) b
    rw [hζ5b] at hs
    unfold initialUnit
    rw [hw]
    change ζ ^ (-2 : ℤ) * c m 5 * (ζ ^ 2 * ∑ i ∈ Finset.range b, (ζ ^ 5) ^ i) = 1
    unfold c
    rw [← hζdef]
    have e2 : ζ ^ (-2 : ℤ) * ζ ^ 2 = 1 := by
      rw [zpow_neg, zpow_ofNat, inv_mul_cancel₀ (pow_ne_zero _ hζne)]
    have hS : (1 - ζ ^ 5) * ∑ i ∈ Finset.range b, (ζ ^ 5) ^ i = 1 - ζ := by linear_combination -hs
    calc ζ ^ (-2 : ℤ) * ((1 - ζ ^ 5) / (1 - ζ)) * (ζ ^ 2 * ∑ i ∈ Finset.range b, (ζ ^ 5) ^ i)
        = (ζ ^ (-2 : ℤ) * ζ ^ 2) * ((1 - ζ ^ 5) * ∑ i ∈ Finset.range b, (ζ ^ 5) ^ i) / (1 - ζ) := by ring
      _ = 1 := by rw [e2, hS, one_mul, div_self h1ζ]
  have hu0R : initialUnit r ∈ R m := by
    unfold initialUnit
    rw [← hζdef, hc5, zpow_neg, zpow_ofNat, ← inv_pow]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (zeta_inv_mem m) 2)
      (Subalgebra.sum_mem _ fun i _ => zeta_pow_mem m i)
  have hwR : w ∈ R m :=
    Subalgebra.mul_mem _ (zeta_pow_mem m 2)
      (Subalgebra.sum_mem _ fun i _ => by rw [← pow_mul]; exact zeta_pow_mem m _)
  have hu0ne : initialUnit r ≠ 0 := left_ne_zero_of_mul_eq_one hu0w
  set U0 : (K m)ˣ := Units.mk0 (initialUnit r) hu0ne with hU0
  have hU0G : U0 ∈ G m := by
    refine ⟨hu0R, ?_⟩
    rw [hU0, Units.val_inv_eq_inv_val, Units.val_mk0, inv_eq_of_mul_eq_one_right hu0w]
    exact hwR
  set P : (K m)ˣ := ∏ k : Fin (r : ℕ),
    (Units.map (((tau r) ^ (-(k.val : ℤ)) : K m ≃ₐ[ℚ] K m) : K m →* K m) U0) ^ n k with hP
  have hPG : P ∈ G m :=
    Subgroup.prod_mem _ fun k _ => Subgroup.zpow_mem _ (map_mem m _ hU0G) _
  refine ⟨⟨⟨(P : K m), hPG.1⟩, ⟨((P⁻¹ : (K m)ˣ) : K m), hPG.2⟩, ?_, ?_⟩, ?_⟩
  · apply Subtype.ext; simp
  · apply Subtype.ext; simp
  · simp only [hP, conjugateProduct, Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.coe_map,
      hU0, Units.val_mk0]
    rfl
