-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.One.eUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:32:49.334468+00:00
-- url     : https://prove2.me/submissions/eac2c2d1-17b8-49af-872e-a5b3380d5407

import Definitions.hex_c7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_CintIdx
import Definitions.hex_d2.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_NormEx
import Definitions.hex_85.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_NormOneIsCoboundaryUnramifiedQuadratic
import Definitions.hex_47.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_SplitUnitElements_EUnit
import Theorems.hex_01.hex_b5.Thm_UpperTheory_V_Z_Sym_Loc_algebraMap_etau
import Theorems.hex_49.hex_3b.Thm_UpperTheory_V_Z_Sym_Loc_h90L
import Theorems.hex_83.hex_77.Thm_UpperTheory_V_Z_Sym_Loc_isIntegral_star
import Theorems.hex_78.hex_f9.Thm_UpperTheory_V_Z_Sym_Loc_normEx
import Theorems.hex_48.hex_54.Thm_UpperTheory_V_Z_Sym_Loc_two_ne_zero_of_isLoc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra Matrix UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
namespace UpperTheory.V.Z.Sym.Loc.One
theorem _root_.solution :
    ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] (Δ τ : K), IsLoc O Δ →
        (∃ u : Oˣ, algebraMap O K u = τ ^ 2 - 4) → ∀ u : (Etau K τ)ˣ, (∃ ε : Oˣ, QuadraticAlgebra.norm (u : Etau K τ) = algebraMap O K ε) →
        ∃ z v : (Etau K τ)ˣ, IsIntegral O (v : Etau K τ) ∧ IsIntegral O ((v⁻¹ : (Etau K τ)ˣ) : Etau K τ) ∧ (u : Etau K τ) = quo z * v := by
  intro O K _ _ _ _ _ Δ τ L hU u hε0
  obtain ⟨U, hU⟩ := hU
  obtain ⟨ε, hε⟩ := hε0
  haveI := L.frac
  let D : K := τ ^ 2 - 4
  have L' : IsLoc O D := ⟨L.frac, L.compl, L.fin, L.two, ⟨U, 1, one_ne_zero, by simp [D, hU]⟩⟩
  have hw : ((2 : K) • (ω : Etau K τ) - algebraMap K _ τ) * ((2 : K) • ω - algebraMap K _ τ)
      = D • 1 + (0 : K) • ((2 : K) • ω - algebraMap K _ τ) := by
    ext <;> simp [D] <;> ring
  let φ : Lsq K D →ₐ[K] Etau K τ := QuadraticAlgebra.lift ⟨_, hw⟩
  have hφ : ∀ z : Lsq K D, φ z = ⟨z.re - τ * z.im, 2 * z.im⟩ := by
    intro z
    ext <;> simp [φ] <;> ring
  have hn : ∀ z : Lsq K D, QuadraticAlgebra.norm (φ z) = QuadraticAlgebra.norm z := by
    intro z
    rw [hφ]
    simp [QuadraticAlgebra.norm_def, D]
    ring
  have hs : ∀ z : Lsq K D, φ (star z) = star (φ z) := by
    intro z
    rw [hφ, hφ]
    ext <;> simp <;> ring
  obtain ⟨ν, hνi, hνn⟩ := normEx O K D L' ε
  have hv0n : QuadraticAlgebra.norm (φ ν) = algebraMap O K ε := by rw [hn, hνn]
  have hεK : IsUnit (algebraMap O K (ε : O)) := ε.isUnit.map _
  have hv0u : IsUnit (φ ν) := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by rw [hv0n]; exact hεK)
  obtain ⟨v, hv⟩ := hv0u
  have hvi : IsIntegral O (v : Etau K τ) := by
    rw [hv]
    exact IsIntegral.map (φ.restrictScalars O) hνi
  let β : Etau K τ := (u : Etau K τ) * ((v⁻¹ : (Etau K τ)ˣ) : Etau K τ)
  have hβn : QuadraticAlgebra.norm β = 1 := by
    have h1 : QuadraticAlgebra.norm (v : Etau K τ) * QuadraticAlgebra.norm ((v⁻¹ : (Etau K τ)ˣ) : Etau K τ) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hv, hv0n] at h1
    simp only [β, map_mul, hε]
    exact h1
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_isLoc L
  let β' : Lsq K D := ⟨β.re + τ * β.im / 2, β.im / 2⟩
  have hφβ : φ β' = β := by
    rw [hφ]
    ext <;> simp [β'] <;> field_simp <;> ring
  have hβ'n : QuadraticAlgebra.norm β' = 1 := by rw [← hn, hφβ, hβn]
  obtain ⟨y, hy⟩ := h90L O K D L' β' hβ'n
  let w : (Etau K τ)ˣ := Units.map (φ : Lsq K D →* Etau K τ) y
  have hw' : (w : Etau K τ) = φ y := rfl
  refine ⟨w⁻¹, v, hvi, ?_, ?_⟩
  · have e : ((v⁻¹ : (Etau K τ)ˣ) : Etau K τ)
        = star (v : Etau K τ) * algebraMap O (Etau K τ) ((ε⁻¹ : Oˣ) : O) := by
      apply Units.inv_eq_of_mul_eq_one_right
      rw [← mul_assoc, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hv, hv0n,
        algebraMap_etau (τ := τ) ((ε⁻¹ : Oˣ) : O), ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    rw [e]
    exact (isIntegral_star hvi).mul isIntegral_algebraMap
  · have hq : quo w⁻¹ = β := by
      unfold quo
      rw [inv_inv, hw', ← hs, hy, map_mul, hφβ, mul_left_comm, ← hw', Units.inv_mul, mul_one]
    rw [hq]
    simp only [β, mul_assoc, Units.inv_mul, mul_one]
end UpperTheory.V.Z.Sym.Loc.One
