-- Prove2me | solution 1 for GlobalTheory.FamSmooth.contDiff_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:05:33.518906+00:00
-- url     : https://prove2.me/submissions/c63c0703-9c48-4238-a792-77c4a61733bd

import Mathlib
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
import Definitions.hex_6e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmoothVecHeadOfDerivativeFamily
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_b6.hex_c9.Thm_GlobalTheory_TypeSum_inv_eq_UJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum GlobalTheory.TypeSum.SmoothFrechet
open scoped ContDiff
open GlobalTheory GlobalTheory.FamSmooth
variable {n : ℕ} {k : ℕ}
namespace GlobalTheory.FamSmooth
theorem _root_.solution (ε : Fin n → Bool) (φ : Mx n →ₗ[ℝ] ℝ) (X : Mx n) (B : (Fin k → ℝ) → Mx n)
    (hB : letI := Matrix.linftyOpNormedRing (n := Fin n) (α := ℂ)
      letI := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := Fin n) (α := ℂ)
      ContDiff ℝ ∞ B) (hU : ∀ t, B t ∈ UJset ε) :
    ContDiff ℝ ∞ fun t => φ ((B t)⁻¹ * X * B t) := by
  letI := Matrix.linftyOpNormedRing (n := Fin n) (α := ℂ)
  letI := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := Fin n) (α := ℂ)
  have e : (fun t => φ ((B t)⁻¹ * X * B t)) = fun t => φ (Jm ε * ctL (B t) * Jm ε * X * B t) := by
    funext t; rw [inv_eq_UJ (hU t)]; rfl
  rw [e]
  have hc : ContDiff ℝ ∞ fun t => ctL (B t) := ((LinearMap.toContinuousLinearMap ctL).contDiff.comp hB :)
  exact (LinearMap.toContinuousLinearMap φ).contDiff.comp
    ((((contDiff_const.mul hc).mul contDiff_const).mul contDiff_const).mul hB)
end GlobalTheory.FamSmooth
