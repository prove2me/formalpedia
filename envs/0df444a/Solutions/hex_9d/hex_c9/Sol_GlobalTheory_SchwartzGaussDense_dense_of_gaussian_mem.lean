-- Prove2me | solution 1 for GlobalTheory.SchwartzGaussDense.dense_of_gaussian_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:17:26.962564+00:00
-- url     : https://prove2.me/submissions/91a55192-2f64-4330-9940-622da8e3c0e7

import Mathlib
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_e9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivEuclideanPiMulNormSqEqReStatement
import Definitions.hex_4d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzDensityTransportLinearEquivChirpStatement
import Definitions.hex_2f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFourierStableGaussianSubmoduleStatement
import Definitions.hex_8a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzClosureStableLinearFormFourierStatement
import Definitions.hex_52.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfClosedSubmoduleGaussianConvolutionStatement
import Definitions.hex_65.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAllGaussianWidthsOfFourierStableSchwartzStatement
import Definitions.hex_e5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureWideGaussianMulSchwartzStatement
import Definitions.hex_4f.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NarrowGaussConvolutionDenseStatement
import Definitions.hex_3d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSubmoduleEqTopOfGaussianMemDerivStable
import Theorems.hex_a4.hex_d1.Thm_GlobalTheory_SchwartzGaussDense_dense_of_stdGaussian_mem
import Theorems.hex_9e.hex_cb.Thm_GlobalTheory_T_exists_euclidean_equiv_pi_mul_norm_sq_eq_re
import Theorems.hex_db.hex_4b.Thm_GlobalTheory_T_schwartz_density_transport_linearEquiv_chirp
import Theorems.hex_4e.hex_66.Thm_GroundTheory_Global_gaussianSchwartz_apply
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FourierTransform MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.SchwartzGaussDense
theorem solution : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (N : Submodule ℂ (SchwartzMap V ℂ))
    (g : SchwartzMap V ℂ) (Q : V →L[ℝ] V →L[ℝ] ℂ) (c : ℝ), 0 < c → (∀ x, c * ‖x‖ ^ 2 ≤ (Q x x).re) →
    (∀ x, g x = Complex.exp (-(Q x x))) → g ∈ N →
    (∀ (v : V) (f f₁ : SchwartzMap V ℂ), f ∈ N → (∀ x, f₁ x = fderiv ℝ (⇑f) x v) → f₁ ∈ N) →
    (∀ (ℓ : V →L[ℝ] ℝ) (f f₁ : SchwartzMap V ℂ), f ∈ N → (∀ x, f₁ x = (ℓ x : ℂ) * f x) → f₁ ∈ N) →
    Dense (N : Set (SchwartzMap V ℂ)) := by
  intro V _ _ _ N g Q c hc hQ hg hgN hD hL
  obtain ⟨A, hA⟩ := GlobalTheory.T.exists_euclidean_equiv_pi_mul_norm_sq_eq_re V Q c hc hQ
  obtain ⟨N₂, hD₂, hL₂, hG₂, hdense⟩ := GlobalTheory.T.schwartz_density_transport_linearEquiv_chirp V _ A Q N hA hD hL
  apply hdense
  let G := GroundTheory.Global.gaussianSchwartz (EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))
  have hG : ∀ y, G y = Complex.exp (-((Real.pi * ‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro y
    simp only [G, GroundTheory.Global.gaussianSchwartz_apply, Complex.ofReal_exp]
    congr 1; push_cast; ring
  exact dense_of_stdGaussian_mem _ N₂ G hG (hG₂ g G hg hgN hG) hD₂ hL₂
