-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J.is_lattice_of_fourth_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:34:57.753418+00:00
-- url     : https://prove2.me/submissions/52e2b9f1-ecb0-4466-b66c-c457f024f76f

import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JNoEig
import Definitions.hex_d4.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_FinitelyGeneratedModPow
import Definitions.hex_7b.hex_13.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_ZeroInjectionMemFourthPower
import Theorems.hex_63.hex_3a.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_slice_zero_injection
import Theorems.hex_d8.hex_d0.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_zero_injection_mem_fourth_power
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
open Formalism.L2.PairingIndexBounds.Eq.J Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq
variable {n : Type} [Fintype n]
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
theorem _root_.solution (ΛM : AddSubgroup (n → ℂ)) (g : (Fin 4 × n → ℂ) ≃ₗ[ℂ] (Fin 4 × n → ℂ))
    (h : IsLat (imgLat (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 ΛM))) : IsLat ΛM := by
  obtain ⟨hd, hs⟩ := h
  refine ⟨?_, ?_⟩
  · haveI := hd
    let φ : ΛM → imgLat (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 ΛM) :=
      fun x => ⟨g (inj0 n x), ⟨inj0 n x, zero_injection_mem_fourth_power ΛM x.2, rfl⟩⟩
    have hφc : Continuous φ := by
      apply Continuous.subtype_mk
      exact ((g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)).comp (inj0 n)).continuous_of_finiteDimensional.comp
        continuous_subtype_val
    have hφi : Function.Injective φ := by
      intro x y hxy
      have h1 := congrArg Subtype.val hxy
      have h2 := g.injective h1
      apply Subtype.ext
      have h3 := congrArg (slice 0) h2
      rwa [slice_zero_injection, slice_zero_injection, if_pos rfl, if_pos rfl] at h3
    exact DiscreteTopology.of_continuous_injective hφc hφi
  · rw [eq_top_iff]
    intro x _
    let G : (Fin 4 × n → ℂ) →ₗ[ℝ] (n → ℂ) := ((sl0 n).comp g.symm.toLinearMap).restrictScalars ℝ
    have hG : ∀ y ∈ (imgLat (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 ΛM) : Set _), G y ∈ ΛM := by
      rintro _ ⟨z, hz, rfl⟩
      show slice 0 (g.symm (g z)) ∈ ΛM
      rw [g.symm_apply_apply]
      exact hz 0
    have hmap : Submodule.map G (Submodule.span ℝ
        (imgLat (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 ΛM) : Set _)) ≤
        Submodule.span ℝ (ΛM : Set (n → ℂ)) := by
      rw [Submodule.map_span]
      exact Submodule.span_mono (by rintro _ ⟨y, hy, rfl⟩; exact hG y hy)
    rw [hs, Submodule.map_top] at hmap
    apply hmap
    refine ⟨g (inj0 n x), ?_⟩
    show slice 0 (g.symm (g (inj0 n x))) = x
    rw [g.symm_apply_apply, slice_zero_injection, if_pos rfl]
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
