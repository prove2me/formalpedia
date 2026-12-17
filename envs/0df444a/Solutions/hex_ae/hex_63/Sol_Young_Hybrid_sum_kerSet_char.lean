-- Prove2me | solution 1 for Young.Hybrid.sum_kerSet_char
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:42:00.82991+00:00
-- url     : https://prove2.me/submissions/7db340bc-5002-4b28-bb71-ba93b482e95f

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Mathlib

/-!
# Detecting primitivity (Theorem 1.5, stage C: Lemma 4.5)

For `q ≥ 1` there are coefficients `c(u)`, `u ∈ (ℤ/q)ˣ`, with `Σ_u |c(u)| ≤ τ(q)` and
`Σ_u c(u) ψ(u) = 1[ψ primitive]` for every Dirichlet character `ψ` mod `q`.

The paper's formula (4.13) sums `ψ(1 + (q/d) y)` over all `y mod d`, which is off by the
non-units among `1 + (q/d) y` (for instance `q = 2`, `ψ` trivial). We use the units version: let
`K_m = {u ∈ (ℤ/q)ˣ : u ≡ 1 (mod m)}` for `m ∣ q`. Then `|K_m|⁻¹ Σ_{u ∈ K_m} ψ(u) = 1[cond ψ ∣ m]`
(orthogonality on the subgroup `K_m`), and Möbius inversion over `d ∣ q` with `m = q/d` gives
`Σ_{d ∣ q} μ(d) 1[cond ψ ∣ q/d] = 1[cond ψ = q]`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Young.Hybrid



variable {q : ℕ} [NeZero q]



theorem mem_kerSet_iff {m : ℕ} (hm : m ∣ q) (u : (ZMod q)ˣ) :
    u ∈ kerSet q m ↔ u ∈ (ZMod.unitsMap hm).ker := by
  rw [kerSet, mem_filter, MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_def]
  simp [ZMod.castHom_apply]













end Young.Hybrid



open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Young
open Young.Hybrid
variable {q : ℕ} [NeZero q]

/-- **Orthogonality on `K_m`**: `Σ_{u ∈ K_m} ψ(u) = |K_m| · 1[cond ψ ∣ m]`. -/
theorem solution (ψ : DirichletCharacter ℂ q) {m : ℕ} (hm : m ∣ q) :
    ∑ u ∈ kerSet q m, ψ u = if ψ.conductor ∣ m then ((kerSet q m).card : ℂ) else 0 := by
  have hiff : ψ.conductor ∣ m ↔ (ZMod.unitsMap hm).ker ≤ ψ.toUnitHom.ker := by
    rw [← DirichletCharacter.mem_conductorSet_iff_conductor_dvd ψ hm,
      DirichletCharacter.mem_conductorSet_iff, DirichletCharacter.factorsThrough_iff_ker_unitsMap hm]
  split_ifs with h
  · rw [hiff] at h
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun u hu ↦ ?_
    have := h ((mem_kerSet_iff hm u).1 hu)
    rw [MonoidHom.mem_ker] at this
    rw [← MulChar.coe_toUnitHom, this]
    simp
  · rw [hiff] at h
    set K := (ZMod.unitsMap hm).ker
    let f : K →* ℂ := (Units.coeHom ℂ).comp (ψ.toUnitHom.comp K.subtype)
    have hf : f ≠ 1 := by
      intro hf1
      apply h
      intro x hx
      have := DFunLike.congr_fun hf1 ⟨x, hx⟩
      simp only [f, MonoidHom.comp_apply, Subgroup.coe_subtype, Units.coeHom_apply,
        MonoidHom.one_apply] at this
      rw [MonoidHom.mem_ker]
      exact Units.ext this
    have h0 := sum_hom_units_eq_zero f hf
    rw [← h0]
    rw [Finset.sum_subtype (kerSet q m) (p := fun u ↦ u ∈ K) (fun u ↦ mem_kerSet_iff hm u)]
    refine sum_congr rfl fun u _ ↦ ?_
    simp [f]
