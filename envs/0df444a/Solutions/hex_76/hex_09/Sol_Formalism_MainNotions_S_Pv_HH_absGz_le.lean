-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.HH.absGz_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:55:19.961296+00:00
-- url     : https://prove2.me/submissions/4bd5013d-2d74-4d2a-891f-e619de51a7e1

import Definitions.hex_6a.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_OneLeProdMax
import Definitions.hex_d3.hex_8a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_ProdMaxGzInvLe
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_9c.hex_52.Thm_Formalism_MainNotions_GramProductBounds_absDl_le_Pt
import Theorems.hex_d6.hex_c6.Thm_Formalism_MainNotions_GramProductBounds_absDl_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.HH
open Finset NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.MainNotions.S.Pv.HH
theorem _root_.solution (Z : GramM D) {b C β T T' : ℝ} (hb : 0 < b) (hβ : 1 ≤ β) (hT0 : 0 ≤ T) (hT : T ≤ β)
    (hT0' : 0 ≤ T') (hT' : T' ≤ β) (hr : 1 ≤ D.R.rS) (τ : D.what₂.Tau) :
    |Cnt.Gz D T T' Z τ| ≤ 2 * β ^ 2 * (b ^ (C * (D.R.m : ℝ) ^ 2) * Formalism.MainNotions.GramProductBounds.Pt D b C Z τ) ^ 2 := by
  have hr1 : D.R.rS + 1 ∈ Finset.Icc 1 (D.R.rS + 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  have hr0 : D.R.rS ∈ Finset.Icc 1 (D.R.rS + 1) := Finset.mem_Icc.2 ⟨hr, by omega⟩
  have ha0 := Formalism.MainNotions.GramProductBounds.absDl_nonneg D Z (D.R.rS + 1) τ
  have hd0 := Formalism.MainNotions.GramProductBounds.absDl_nonneg D Z D.R.rS τ
  have ha := Formalism.MainNotions.GramProductBounds.absDl_le_Pt D (C := C) hb Z τ hr1
  have hd := Formalism.MainNotions.GramProductBounds.absDl_le_Pt D (C := C) hb Z τ hr0
  set X := b ^ (C * (D.R.m : ℝ) ^ 2) * Formalism.MainNotions.GramProductBounds.Pt D b C Z τ
  have hX0 : 0 ≤ X ^ 2 := sq_nonneg _
  have ha2 := pow_le_pow_left₀ ha0 ha 2
  have hd2 := pow_le_pow_left₀ hd0 hd 2
  have hc0 : 0 ≤ T * T' := mul_nonneg hT0 hT0'
  have hc : T * T' ≤ β ^ 2 := by rw [sq]; exact mul_le_mul hT hT' hT0' (by linarith)
  have hβ2 : 1 ≤ β ^ 2 := one_le_pow₀ hβ
  have hcd : T * T' * absDl D Z D.R.rS τ ^ 2 ≤ β ^ 2 * X ^ 2 := mul_le_mul hc hd2 (sq_nonneg _) (by positivity)
  have hcd0 : 0 ≤ T * T' * absDl D Z D.R.rS τ ^ 2 := by positivity
  have hXβ : X ^ 2 ≤ β ^ 2 * X ^ 2 := le_mul_of_one_le_left hX0 hβ2
  unfold Cnt.Gz
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (absDl D Z (D.R.rS + 1) τ)]
end Formalism.MainNotions.S.Pv.HH
