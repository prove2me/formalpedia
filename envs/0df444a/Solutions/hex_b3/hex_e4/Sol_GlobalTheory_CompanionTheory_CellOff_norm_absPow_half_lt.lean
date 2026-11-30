-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellOff.norm_absPow_half_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:23:03.028161+00:00
-- url     : https://prove2.me/submissions/86d76013-7c91-42c1-a997-cf8735dcde64

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_24.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarUniformizer
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_e3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiag
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix GlobalTheory.CellScalarTwo
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellOff
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b : ℕ}
namespace GlobalTheory.CompanionTheory.CellOff
theorem _root_.solution {s : kˣ} (hs : GlobalTheory.SplitWeil.nabs k s < 1) :
    0 < ‖((absPow k (1 / 2) s : ℂˣ) : ℂ)‖ ∧ ‖((absPow k (1 / 2) s : ℂˣ) : ℂ)‖ < 1 := by
  have hv : ((absPow k (1 / 2) s : ℂˣ) : ℂ) = ((GlobalTheory.SplitWeil.nabs k s : ℝ) : ℂ) ^ ((1 : ℂ) / 2) := rfl
  have hr0 : 0 < GlobalTheory.SplitWeil.nabs k s := by
    have h1 : MeasureTheory.distribHaarChar k s * MeasureTheory.distribHaarChar k s⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    have h2 : MeasureTheory.distribHaarChar k s ≠ 0 := left_ne_zero_of_mul_eq_one h1
    show (0 : ℝ) < ((MeasureTheory.distribHaarChar k s : NNReal) : ℝ)
    exact_mod_cast pos_iff_ne_zero.2 h2
  have e2 : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hv, e2, ← Complex.ofReal_cpow hr0.le, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
  exact ⟨Real.rpow_pos_of_pos hr0 _, Real.rpow_lt_one hr0.le hs (by norm_num)⟩
end GlobalTheory.CompanionTheory.CellOff
