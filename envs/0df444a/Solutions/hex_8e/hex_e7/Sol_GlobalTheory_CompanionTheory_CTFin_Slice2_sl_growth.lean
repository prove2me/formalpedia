-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.Slice2.sl_growth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:44:34.348535+00:00
-- url     : https://prove2.me/submissions/c2482442-f516-4add-9210-5e22854473cc

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
import Theorems.hex_24.hex_46.Thm_GlobalTheory_CompanionTheory_CTFin_Slice2_height_lev_le
import Theorems.hex_06.hex_06.Thm_GlobalTheory_CompanionTheory_CTFin_Slice2_height_mul_le
import Theorems.hex_9c.hex_45.Thm_GlobalTheory_CompanionTheory_CTFin_Slice2_sl_inf
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_67.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LieAlgebraExponentialFamilies_one_le_height


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.Slice2
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
namespace GlobalTheory.CompanionTheory.CTFin.Slice2
theorem _root_.solution (F : Sm E (r + s))
    (a5 : ∀ g : GA E (r + s), ∃ (C : ℝ) (N : ℕ), ∀ y, ‖F.1 (g * infGL E (r + s) y)‖ ≤ C * height y ^ N)
    (m₁ : GA E r) (t : GL (Fin (r + s)) (Af E)) (κ : Kinf E (r + s)) (g : GA E s) :
    ∃ (C : ℝ) (N : ℕ), ∀ y, ‖(sl F m₁ t κ).1 (g * infGL E s y)‖ ≤ C * height y ^ N := by
  obtain ⟨C, N, h⟩ := a5 (lev (Ad E) r s (m₁, g) * finGL E (r + s) t)
  set c := bnd (Unitary.toUnits κ) with hc
  have c0 : 0 ≤ c := by
    rw [hc, bnd]; positivity
  refine ⟨|C| * (c * 3) ^ N, N, fun y => ?_⟩
  rw [sl_inf]
  have hy0 : 0 ≤ height y := zero_le_one.trans (one_le_height y)
  have h0 : 0 ≤ height (lev (Cinf E) r s (1, y) * Unitary.toUnits κ) := zero_le_one.trans (one_le_height _)
  have h1 : height (lev (Cinf E) r s (1, y) * Unitary.toUnits κ) ≤ c * 3 * height y := by
    refine (height_mul_le _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (height_lev_le y) c0
  refine (h _).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg h0 N)).trans ?_)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 N) (abs_nonneg C)
end GlobalTheory.CompanionTheory.CTFin.Slice2
