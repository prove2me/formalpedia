-- Prove2me | solution 1 for PositivityTheory.KB.WhittakerCocycle.actL_scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:04:32.393978+00:00
-- url     : https://prove2.me/submissions/da4d1cef-2558-4b8e-95ed-160f71e0dc04

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_b7.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_PosDefOfSphere

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL Filter Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.WhittakerCocycle
namespace PositivityTheory.KB.WhittakerCocycle
theorem _root_.solution {L : Type} [Field L] [NumberField L] {N : ℕ} (s : InfinitePlace L → ℂˣ)
    (hs : ∀ w w', ‖(s w : ℂ)‖ = ‖(s w' : ℂ)‖) :
    ∃ r : ℝ, 0 < r ∧ ∀ h : HS L N, actL (scal L N s) h = r • h := by
  by_cases hne : Nonempty (InfinitePlace L)
  · obtain ⟨w0⟩ := hne
    have hs0 : (s w0 : ℂ) ≠ 0 := (s w0).ne_zero
    refine ⟨(‖(s w0 : ℂ)‖ ^ 2)⁻¹, by positivity, fun h => HS_ext fun w => ?_⟩
    have e : ((((scal L N s) w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
        Matrix.scalar (Fin N) ((s w : ℂ)⁻¹) := by
      simp only [scal, ← map_inv, GeneralLinearGroup.coe_scalar, Units.val_inv_eq_inv_val]
    rw [mat_actL, mat_smul, e]
    have hc : star ((s w : ℂ)⁻¹) * (s w : ℂ)⁻¹ = (((‖(s w0 : ℂ)‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', norm_inv, hs w w0]
      push_cast
      ring
    ext i j
    simp only [Matrix.scalar_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.smul_apply, Pi.star_apply]
    rw [Complex.real_smul, ← hc]
    ring
  · refine ⟨1, one_pos, fun h => HS_ext fun w => absurd ⟨w⟩ hne⟩
end PositivityTheory.KB.WhittakerCocycle
