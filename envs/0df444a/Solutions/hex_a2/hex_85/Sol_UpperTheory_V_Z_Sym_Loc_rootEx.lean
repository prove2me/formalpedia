-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.rootEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:25:46.025464+00:00
-- url     : https://prove2.me/submissions/48ee7cf4-8af6-44a1-8f35-dc3f5e7f002e

import Definitions.hex_7a.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_SqrtO
import Definitions.hex_24.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_RootEx
import Theorems.hex_da.hex_d7.Thm_UpperTheory_V_Z_Sym_Loc_sqrtO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution : UpperTheory.V.Z.Sym.Loc.RootEx := by
  intro O K _ _ _ _ _ Δ τ hL τ₀ e hτ hm
  subst hτ
  have h2 : IsUnit (2 : O) := hL.two
  have eZ : ((e : ℤ)) * (e : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have he : ((e : ℤ) : O) * ((e : ℤ) : O) = 1 := by
    exact_mod_cast congrArg (fun n : ℤ => (n : O)) eZ
  have eK : ((e : ℤ) : K) * ((e : ℤ) : K) = 1 := by
    exact_mod_cast congrArg (fun n : ℤ => (n : K)) eZ
  obtain ⟨s, hs, hs2⟩ := sqrtO O K Δ hL (((e : ℤ) : O) * (τ₀ + 2 * ((e : ℤ) : O))) 2 h2 (by
    have hrw : ((e : ℤ) : O) * (τ₀ + 2 * ((e : ℤ) : O)) - 2 ^ 2
        = ((e : ℤ) : O) * (τ₀ - 2 * ((e : ℤ) : O)) := by
      linear_combination (4 : O) * he
    rw [hrw]
    exact Ideal.mul_mem_left _ _ hm)
  have hsu : IsUnit s := by
    by_contra hn
    have hsm : s ∈ IsLocalRing.maximalIdeal O :=
      (IsLocalRing.mem_maximalIdeal s).2 ((mem_nonunits_iff).2 hn)
    have h2m : (2 : O) ∈ IsLocalRing.maximalIdeal O := by
      have := Ideal.sub_mem _ hsm hs2
      rwa [sub_sub_cancel] at this
    exact ((mem_nonunits_iff).1 ((IsLocalRing.mem_maximalIdeal _).1 h2m)) h2
  set y : O := ((hsu.unit⁻¹ : Oˣ) : O) with hydef
  have hy : s * y = 1 := hsu.mul_val_inv
  have key : (τ₀ + 2 * ((e : ℤ) : O)) * y ^ 2 = ((e : ℤ) : O) := by
    linear_combination (-(τ₀ + 2 * ((e : ℤ) : O)) * y ^ 2) * he
      + (-((e : ℤ) : O) * y ^ 2) * hs + ((e : ℤ) : O) * (s * y + 1) * hy
  have kK : ((algebraMap O K) τ₀ + 2 * ((e : ℤ) : K)) * ((algebraMap O K) y) ^ 2
      = ((e : ℤ) : K) := by
    have := congrArg (algebraMap O K) key
    simpa [map_mul, map_add, map_pow, map_intCast, map_ofNat] using this
  refine ⟨((e : ℤ) : O) * y, y, Units.isUnit _, ?_, ?_⟩
  · rw [sq]
    ext
    · simp [map_mul, map_intCast]
      linear_combination ((algebraMap O K) y) ^ 2 * eK
    · simp [map_mul, map_intCast]
      linear_combination kK
  · rw [QuadraticAlgebra.norm_def]
    simp only [map_mul, map_intCast]
    linear_combination ((e : ℤ) : K) * kK + (1 - ((algebraMap O K) y) ^ 2) * eK
end UpperTheory.V.Z.Sym.Loc
