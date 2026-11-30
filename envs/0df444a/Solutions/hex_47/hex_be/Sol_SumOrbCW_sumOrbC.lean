-- Prove2me | solution 1 for SumOrbCW.sumOrbC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:21:21.207261+00:00
-- url     : https://prove2.me/submissions/d764a66e-5bbd-45c8-b7b0-4e0fb50f59b7

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_a1.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitSumCount_TauPlBijective
import Definitions.hex_9a.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitSumCount_SizeGe
import Theorems.hex_51.hex_77.Thm_SumOrbCW_size_ge
import Theorems.hex_13.hex_29.Thm_SumOrbCW_NN_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
import Theorems.hex_27.hex_86.Thm_SumOrbCW_sum_wPl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open SumOrbCW
variable {D : D7}
namespace SumOrbCW
theorem _root_.solution (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (ce : ErrC) (E : Formalism.MainNotions.OrbitPlaces.Ent D) (C6 C : ℝ)
    (hS : Formalism.MainNotions.OrbitPlaces.Shape D L X E) (hC : Formalism.MainNotions.OrbitPlaces.CLarge C6 C K ce) : Formalism.MainNotions.OrbitPlaces.ValuationSumBound E L ce C := by
  intro p hp hp5 hc0 hh hpX u i hi
  have hp5' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hq : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  have hp1 : (1 : ℝ) < p := by linarith

  have ha1 := hS.xa
  have hpa : (p : ℝ) ≤ L.sc.a := le_trans hpX ha1.1
  have hLg : 1 ≤ Real.logb p L.sc.a := by
    rw [Real.le_logb_iff_rpow_le hp1 (by linarith), Real.rpow_one]; exact hpa
  have hlog2 : Real.logb p (L.sc.a ^ 2) = 2 * Real.logb p L.sc.a := by
    unfold Real.logb; rw [Real.log_pow]; push_cast; ring

  set S := ∑ τ : D.what₂.Tau, wj D (i + 1) τ with hSdef
  have hFI : FInert D (i + 1) p = ((D.R.k : ℝ) - 1) * S / ((p : ℝ) ^ 2 - 1) := by
    unfold FInert; rw [if_pos ⟨hc0, hh⟩, hSdef, Finset.mul_sum, Finset.sum_div]
  have hS0 : 0 ≤ S := by
    rw [hSdef, ← sum_wPl D (i + 1)]
    exact Finset.sum_nonneg fun z _ => (hS.wpos i hi z).le
  have hsz : ((D.R.k : ℝ) - 1) * S ≤ ∑ z : Bool × HH D, E.size u i z := by
    rw [hSdef, ← sum_wPl D (i + 1), Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => size_ge hS u i hi z

  have hCL : C * (2 * Real.logb p L.sc.a + 1) ≤ ce.dig * Real.logb p L.sc.a := by
    have e1 : C * (2 * Real.logb p L.sc.a + 1) ≤ 3 * C * Real.logb p L.sc.a := by
      nlinarith [mul_nonneg hC.nonneg (sub_nonneg.2 hLg)]
    have e2 : 3 * C * Real.logb p L.sc.a ≤ ce.dig * Real.logb p L.sc.a :=
      mul_le_mul_of_nonneg_right hC.dig (by linarith)
    linarith
  have hNN := NN_le (D := D) i hi
  have hf : (0 : ℝ) ≤ D.R.f := by positivity
  have hB : (D.R.f : ℝ) * D.R.N i * D.R.N (i + 1) * (C * (2 * Real.logb p L.sc.a + 1)) ≤
      ((D.R.f : ℝ) * Nm D ^ 2) * (ce.dig * Real.logb p L.sc.a) := by
    rw [mul_assoc (D.R.f : ℝ)]
    refine mul_le_mul (mul_le_mul_of_nonneg_left hNN hf) hCL
      (by nlinarith [hC.nonneg, hLg]) (by positivity)
  unfold EatC Formalism.MainNotions.product_zeroth_first_parts.rho
  rw [hFI, hlog2]
  have hdiv : ((D.R.k : ℝ) - 1) * S / ((p : ℝ) ^ 2 - 1) ≤ 1 / ((p : ℝ) ^ 2 - 1) * ∑ z : Bool × HH D, E.size u i z := by
    rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hsz hq.le
  have hS1 : 0 ≤ S / ((p : ℝ) ^ 2 - 1) := div_nonneg hS0 hq.le
  nlinarith [hdiv, hS1, hB]
end SumOrbCW
