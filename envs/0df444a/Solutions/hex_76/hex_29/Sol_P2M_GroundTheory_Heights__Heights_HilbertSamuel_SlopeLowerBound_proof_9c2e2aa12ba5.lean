-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SlopeLowerBound_proof_9c2e2aa12ba5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:43:21.362105+00:00
-- url     : https://prove2.me/submissions/a574ee7b-3306-42e3-a0d4-7c9b96f5d2c7

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_c8.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibre
import Definitions.hex_93.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsRank
import Definitions.hex_67.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDegreePositive
import Definitions.hex_4f.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSlopeLowerBound
import Theorems.hex_22.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SlopeLowerBound_succ_rpow_isLittleO_fadfceb3df87
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SlopeLowerBound
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SlopeLowerBound
theorem _root_.solution (hHSM : TheoremHSM.Statement) (hRank : RankOfSections.Statement)
    (hGen : GenericFibre.Statement) (hRk : SectionsRank.Statement) (hPos : DegreePositive.Statement) :
    SlopeLowerBound.Statement := by
  intro D Ω _ _ κ _ I d hI ε hε
  obtain ⟨hqP, hqd⟩ := hGen Ω κ d.x D d.arith
  obtain ⟨C, hC⟩ := hRank κ ((coordIdeal ℤ d.x).map (MvPolynomial.map (Int.castRingHom ℚ))) D hqP hqd
  have hδ0 := hPos ℚ κ ((coordIdeal ℤ d.x).map (MvPolynomial.map (Int.castRingHom ℚ))) D hqP hqd
  have hg : genDeg (ι := GlobalTheory κ) (coordIdeal ℤ d.x) D 1 =
      GroundTheory.Heights₂.Heights.NumbersDVR.intNum ℚ ((coordIdeal ℤ d.x).map (MvPolynomial.map (Int.castRingHom ℚ)))
        (fun _ : Fin D => fun _ => (1 : ℤ)) := by
    unfold genDeg
    convert rfl
    simp
  have hδ : (0 : ℝ) < (genDeg (ι := GlobalTheory κ) (coordIdeal ℤ d.x) D 1 : ℝ) := by rw [hg]; exact_mod_cast hδ0
  have hrank : ∀ n : ℕ, |(Module.finrank ℤ (sec ℤ d.x n) : ℝ) -
      (genDeg (ι := GlobalTheory κ) (coordIdeal ℤ d.x) D 1 : ℝ) * (n : ℝ) ^ D / D.factorial| ≤
        C * ((n : ℝ) + 1) ^ ((D : ℝ) - 1) := by
    intro n
    have e : (GroundTheory.Heights₂.Heights.NumbersDVR.hilbFn (ι := GlobalTheory κ)
        ((coordIdeal ℤ d.x).map (MvPolynomial.map (Int.castRingHom ℚ))) (fun _ => (n : ℤ)) : ℝ) =
        (Module.finrank ℤ (sec ℤ d.x n) : ℝ) := by exact_mod_cast hRk Ω κ d.x n
    rw [← e, hg]
    exact hC n
  set δ : ℝ := (genDeg (ι := GlobalTheory κ) (coordIdeal ℤ d.x) D 1 : ℝ) with hδdef
  set T : ℝ := top I d.x d.m D with hTdef
  set r : ℕ → ℝ := fun n => (Module.finrank ℤ (sec ℤ d.x n) : ℝ) with hrdef
  have hfD : (0 : ℝ) < D.factorial := by exact_mod_cast Nat.factorial_pos D
  have hfac : ((D + 1).factorial : ℝ) = ((D : ℝ) + 1) * D.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  set c : ℝ := T / (((D : ℝ) + 1) * δ) with hcdef

  have hR : (fun n : ℕ => r n - δ * (n : ℝ) ^ D / D.factorial) =o[atTop] fun n : ℕ => (n : ℝ) ^ D := by
    refine IsBigO.trans_isLittleO ?_ (succ_rpow_isLittleO D d.one_le)
    refine IsBigO.of_bound C (Eventually.of_forall fun n => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact hrank n

  have hH : (fun n : ℕ => resChi d n - T * (n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) =o[atTop] pw D :=
    (hHSM D Ω κ I d hI).1

  have hE : (fun n : ℕ => resChi d n - c * n * r n) =o[atTop] pw D := by
    have h2 : (fun n : ℕ => (c * (n : ℝ)) * (r n - δ * (n : ℝ) ^ D / D.factorial)) =o[atTop] pw D := by
      refine (((isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).const_mul_left c).mul_isLittleO hR).congr
        (fun _ => rfl) ?_
      intro n; simp only [pw]; ring
    refine (hH.sub h2).congr (fun n => ?_) (fun _ => rfl)
    rw [hcdef, hfac]
    field_simp
    ring

  have hlow : ∀ᶠ n : ℕ in atTop, δ / (2 * D.factorial) * (n : ℝ) ^ D ≤ r n := by
    filter_upwards [hR.def (show 0 < δ / (2 * D.factorial) by positivity)] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ D)] at hn
    have h1 := neg_abs_le (r n - δ * (n : ℝ) ^ D / D.factorial)
    have e : δ * (n : ℝ) ^ D / D.factorial = 2 * (δ / (2 * D.factorial) * (n : ℝ) ^ D) := by
      field_simp
    linarith
  filter_upwards [hlow, hE.def (show 0 < ε * (δ / (2 * D.factorial)) by positivity), eventually_ge_atTop 1]
    with n hn hEn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hrpos : 0 < r n := lt_of_lt_of_le (by positivity) hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ pw D n)] at hEn
  have hslope : T * n / (((D : ℝ) + 1) * δ) = c * n := by rw [hcdef]; ring
  show T * n / (((D : ℝ) + 1) * δ) - ε * n ≤ resChi d n / r n
  rw [hslope, le_div_iff₀ hrpos]
  have h1 : ε * n * (δ / (2 * D.factorial) * (n : ℝ) ^ D) ≤ ε * n * r n :=
    mul_le_mul_of_nonneg_left hn (by positivity)
  have h2 := neg_abs_le (resChi d n - c * n * r n)
  have h4 : ε * (δ / (2 * D.factorial)) * pw D n = ε * n * (δ / (2 * D.factorial) * (n : ℝ) ^ D) := by
    simp only [pw]; ring
  linarith
end GroundTheory.Heights₂.Heights.HilbertSamuel.SlopeLowerBound
