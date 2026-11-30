-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.threshold_bound_even_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:36:14.756775+00:00
-- url     : https://prove2.me/submissions/1c04cedb-aae2-43eb-8f7e-bfbe93332f59

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt MeasureTheory
open scoped ENNReal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (r q : ℕ) (d : Fin (r + 2) → ℝ) (H B Y Z : ℝ) (hH : 1 ≤ H) (hd0 : d 0 ≤ H)
    (hB0 : 0 ≤ B) (hBH : B ≤ H) (hZ : 0 ≤ Z) (h0 : Y ≤ Z) (h : ∀ l, Y * d l ^ (2 * q) ≤ Z * B ^ (2 * q)) :
    Y ≤ Z * (∏ l, max 1 (d l / H)) ^ (-(2 * (q : ℝ) / ((r : ℝ) + 1))) := by
  have hH0 : 0 < H := by linarith
  obtain ⟨ls, -, hls⟩ := Finset.exists_max_image Finset.univ d ⟨0, Finset.mem_univ _⟩
  rcases le_or_gt (d ls) H with hc | hc
  · have : ∏ l, max 1 (d l / H) = 1 := Finset.prod_eq_one (fun l _ =>
      max_eq_left ((div_le_one hH0).2 (le_trans (hls l (Finset.mem_univ _)) hc)))
    rw [this, Real.one_rpow, mul_one]
    exact h0
  · have ht1 : 1 < d ls / H := (one_lt_div hH0).2 hc
    have ht0 : 0 < d ls / H := by linarith
    have hf : ∀ l, max 1 (d l / H) ≤ d ls / H := fun l =>
      max_le ht1.le (div_le_div_of_nonneg_right (hls l (Finset.mem_univ _)) hH0.le)
    have hsz : ∏ l, max 1 (d l / H) ≤ (d ls / H) ^ (r + 1) := by
      rw [Fin.prod_univ_succ, max_eq_left ((div_le_one hH0).2 hd0), one_mul]
      calc ∏ i : Fin (r + 1), max 1 (d i.succ / H) ≤ ∏ _i : Fin (r + 1), d ls / H :=
            Finset.prod_le_prod (fun i _ => le_trans zero_le_one (le_max_left _ _)) (fun i _ => hf _)
        _ = (d ls / H) ^ (r + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hs1 : 0 < ∏ l, max 1 (d l / H) :=
      Finset.prod_pos (fun l _ => lt_of_lt_of_le one_pos (le_max_left _ _))
    have he : ((d ls / H) ^ (r + 1)) ^ (-(2 * (q : ℝ) / ((r : ℝ) + 1))) = ((d ls / H) ^ (2 * q))⁻¹ := by
      rw [← Real.rpow_natCast (d ls / H) (r + 1), ← Real.rpow_mul ht0.le, ← Real.rpow_natCast (d ls / H) (2 * q),
        ← Real.rpow_neg ht0.le]
      congr 1
      push_cast
      field_simp
    have hmono : ((d ls / H) ^ (r + 1)) ^ (-(2 * (q : ℝ) / ((r : ℝ) + 1))) ≤
        (∏ l, max 1 (d l / H)) ^ (-(2 * (q : ℝ) / ((r : ℝ) + 1))) :=
      Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by
        have : (0 : ℝ) ≤ 2 * (q : ℝ) / ((r : ℝ) + 1) := by positivity
        linarith) (Set.mem_Ioi.2 hs1) (Set.mem_Ioi.2 (lt_of_lt_of_le hs1 hsz)) hsz
    have hdl : 0 < d ls := by linarith
    have h1 : Y ≤ Z * ((d ls / H) ^ (2 * q))⁻¹ := by
      have hp : 0 < d ls ^ (2 * q) := by positivity
      have h3 : Y ≤ Z * B ^ (2 * q) / d ls ^ (2 * q) := by rw [le_div_iff₀ hp]; exact h ls
      refine h3.trans ?_
      rw [div_pow, inv_div, mul_div_assoc]
      have h4 : B ^ (2 * q) ≤ H ^ (2 * q) := pow_le_pow_left₀ hB0 hBH _
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4 hp.le) hZ
    calc Y ≤ Z * ((d ls / H) ^ (2 * q))⁻¹ := h1
      _ = Z * ((d ls / H) ^ (r + 1)) ^ (-(2 * (q : ℝ) / ((r : ℝ) + 1))) := by rw [he]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono hZ
end Formalism.MainNotions.BridgeLemma
