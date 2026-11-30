-- Prove2me | solution 1 for AnalyticReference.An.le_of_inv_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:44:12.654006+00:00
-- url     : https://prove2.me/submissions/01a55423-5119-48cf-b1d4-1ca7d9758601

import Mathlib
import Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg
import Theorems.hex_c7.hex_91.Thm_AnalyticReference_An_posDef_smul_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open Matrix
open scoped ComplexOrder MatrixOrder
variable {r k : ℕ}
namespace AnalyticReference.An
theorem _root_.solution {Γ : Matrix (Fin r) (Fin r) ℂ} {c : ℝ} (hc : 0 < c) (hΓ : Γ.PosDef)
    (h : (Γ⁻¹ - (c : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)).PosSemidef) :
    (((c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) - Γ).PosSemidef := by
  have hu : IsUnit Γ.det := IsUnit.mk0 _ hΓ.det_pos.ne'
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have h1 := h.conjTranspose_mul_mul_same Γ
  have h2 := (posDef_smul_one (r := r) (inv_pos.2 hc)).posSemidef.conjTranspose_mul_mul_same (1 - (c : ℂ) • Γ)
  convert h1.add h2 using 1
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hΓ.1.eq]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    nonsing_inv_mul _ hu, mul_nonsing_inv _ hu, smul_sub, smul_smul, Complex.star_def, Complex.conj_ofReal]
  push_cast
  have e1 : (c : ℂ)⁻¹ * c = 1 := by field_simp
  have e2 : (c : ℂ) * (c : ℂ)⁻¹ = 1 := by field_simp
  simp only [e1, e2, one_smul, mul_one]
  abel
end AnalyticReference.An
