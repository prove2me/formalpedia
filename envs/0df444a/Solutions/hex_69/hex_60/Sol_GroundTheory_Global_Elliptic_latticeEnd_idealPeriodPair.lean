-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.latticeEnd_idealPeriodPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:14:22.425156+00:00
-- url     : https://prove2.me/submissions/eb5581b3-34fa-403b-b61c-17b1ab93b6b5

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
import Theorems.hex_37.hex_f4.Thm_GroundTheory_Global_Elliptic_mem_idealLattice
import Theorems.hex_aa.hex_6e.Thm_GroundTheory_Global_Elliptic_map_mem_idealLattice
import Theorems.hex_34.hex_96.Thm_GroundTheory_Global_Elliptic_mem_of_map_mem_idealLattice
import Theorems.hex_01.hex_2b.Thm_GroundTheory_Global_Elliptic_idealBasis_mem
import Theorems.hex_1b.hex_c7.Thm_GroundTheory_Global_Elliptic_lattice_idealPeriodPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    latticeEnd (idealPeriodPair σ hK I) = cmRing σ := by
  ext α
  show (∀ l ∈ (idealPeriodPair σ hK I).lattice, α * l ∈ (idealPeriodPair σ hK I).lattice) ↔ _
  rw [lattice_idealPeriodPair]
  constructor
  · intro hα
    set x₀ := idealBasis hK I 0
    have hx₀ : x₀ ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := idealBasis_mem hK I 0
    have hx₀0 : x₀ ≠ 0 := (idealBasis hK I).ne_zero 0
    obtain ⟨y, -, hy⟩ := (mem_idealLattice σ).1 (hα _ (map_mem_idealLattice σ hx₀))
    set k := y / x₀
    have hαk : α = σ k := by
      rw [map_div₀, hy, mul_div_cancel_right₀ _ ((map_ne_zero σ).2 hx₀0)]
    have hkI : ∀ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K), k * x ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
      intro x hx
      apply mem_of_map_mem_idealLattice σ
      rw [map_mul, ← hαk]
      exact hα _ (map_mem_idealLattice σ hx)
    have h1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ k * (I : FractionalIdeal (𝓞 K)⁰ K) ≤ I := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := FractionalIdeal.mem_singleton_mul.1 hz
      exact hkI x hx
    have h2 : FractionalIdeal.spanSingleton (𝓞 K)⁰ k ≤ 1 := by
      calc FractionalIdeal.spanSingleton (𝓞 K)⁰ k
          = FractionalIdeal.spanSingleton (𝓞 K)⁰ k * (I : FractionalIdeal (𝓞 K)⁰ K) *
            ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
            rw [mul_assoc, Units.mul_inv, mul_one]
        _ ≤ (I : FractionalIdeal (𝓞 K)⁰ K) *
            ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) :=
            mul_le_mul_left h1 _
        _ = 1 := Units.mul_inv I
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff _).1
      (FractionalIdeal.spanSingleton_le_iff_mem.1 h2)
    exact ⟨a, by rw [RingHom.comp_apply, ha, hαk]⟩
  · rintro ⟨a, rfl⟩ l hl
    obtain ⟨x, hx, rfl⟩ := (mem_idealLattice σ).1 hl
    rw [RingHom.comp_apply, ← map_mul, ← Algebra.smul_def]
    exact map_mem_idealLattice σ (Submodule.smul_mem _ a hx)
end GroundTheory.Global.Elliptic
