-- Prove2me | solution 1 for GlobalTheory.QuantumMinorCharts.chart_lieD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:46:51.612852+00:00
-- url     : https://prove2.me/submissions/9e1c2772-7eb5-4b60-9630-54e40d98dbf8

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
import Theorems.hex_63.hex_42.Thm_GlobalTheory_QuantumMinorCharts_lmul_apply
import Theorems.hex_41.hex_5f.Thm_GlobalTheory_QuantumMinorCharts_mulL_one
import Theorems.hex_72.hex_03.Thm_GlobalTheory_QuantumMinorCharts_chart_mul
import Theorems.hex_40.hex_4d.Thm_GlobalTheory_QuantumMinorCharts_contDiffAt_chart
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QuantumMinorCharts
open Equiv Formalism.REAL
open GlobalTheory.CuspRep NumberField
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.QuantumMinorCharts
theorem _root_.solution (φ : Sm E a) (g : GA E a) (Y : Lie E a) {x : Lie E a} (hx : IsUnit (Matrix.of x)) :
    chart (lieD Y φ.1) g x = fderiv ℝ (chart φ.1 g) x (rmul Y x) := by
  have h1 : chart (lieD Y φ.1) g x = lieD Y φ.1 (g * infGL E a hx.unit) := dif_pos hx
  rw [h1]
  unfold lieD
  have hd : HasFDerivAt (chart φ.1 g) (fderiv ℝ (chart φ.1 g) x) (lmul x (oneL E a)) := by
    rw [lmul_apply, mulL_one]
    exact ((contDiffAt_chart φ g hx).differentiableAt (by norm_num)).hasFDerivAt
  rw [chart_mul, (hd.comp _ (lmul x).hasFDerivAt).fderiv]
  rfl
end GlobalTheory.QuantumMinorCharts
