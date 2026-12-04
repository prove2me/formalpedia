-- Prove2me | solution 1 for GlobalTheory.poincareForm_normalCrossings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:38:42.750303+00:00
-- url     : https://prove2.me/submissions/da8820c2-316b-43f5-8387-9f2e3a23c05e

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_0f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryNormZeroIffOpenComplStatement
import Definitions.hex_57.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarBoundsOfNormLeOneStatement
import Definitions.hex_10.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothInChartStatement
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisorStatement
import Definitions.hex_6d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormulaStatement
import Definitions.hex_b6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcBoundaryPotentialEqFormStatement
import Definitions.hex_21.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotentialStatement
import Definitions.hex_a1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradientBoundaryPotentialBoundStatement
import Definitions.hex_2a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincarePotentialIsPotentialStatement
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormBoundOfDdcStatement
import Definitions.hex_9d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormTwoSidedBoundStatement
import Definitions.hex_ef.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalSectionSmoothPolydiscStatement
import Definitions.hex_17.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialComparableTsumStatement
import Definitions.hex_d9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricLocalBoundStatement
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPolydiscExistsAtStatement
import Definitions.hex_ad.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialExtendsAcrossBoundaryStatement
import Definitions.hex_46.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatement
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_11.hex_d9.Thm_GlobalTheory_T_adapted_polydisc_exists_at
import Theorems.hex_3e.hex_17.Thm_GlobalTheory_T_boundary_norm_zero_iff_open_compl
import Theorems.hex_b5.hex_35.Thm_GlobalTheory_T_boundary_potential_comparable_tsum
import Theorems.hex_f7.hex_5e.Thm_GlobalTheory_T_ddc_boundary_potential_eq_form
import Theorems.hex_49.hex_9c.Thm_GlobalTheory_T_form_bounded_by_positive_potential
import Theorems.hex_bd.hex_13.Thm_GlobalTheory_T_gradient_boundary_potential_bound
import Theorems.hex_df.hex_00.Thm_GlobalTheory_T_poincare_form_bound_of_ddc
import Theorems.hex_58.hex_3a.Thm_GlobalTheory_T_poincare_form_two_sided_bound
import Theorems.hex_4d.hex_52.Thm_GlobalTheory_T_poincare_metric_local_bound
import Theorems.hex_e5.hex_a8.Thm_GlobalTheory_T_poincare_potential_is_potential
import Theorems.hex_76.hex_39.Thm_GlobalTheory_T_potential_extends_across_boundary
import Theorems.hex_66.hex_26.Thm_GlobalTheory_T_scalar_bounds_of_norm_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : PoincareFormStatement := by
  intro e X _ _ _ _ _ A K hK hKp m L s D hB
  obtain ⟨hzero, hopen⟩ := GlobalTheory.T.boundary_norm_zero_iff_open_compl A L s D hB
  have hnorm1 : ∀ i y, normSec (L i) (s i) y ≤ 1 := fun i y => (hB i).2.2.2 y
  have hne : ∀ y, y ∉ ⋃ i, D i → ∀ i, normSec (L i) (s i) y ≠ 0 := fun y hy i h =>
    hy (Set.mem_iUnion.2 ⟨i, (hzero i y).1 h⟩)
  have hSB := GlobalTheory.T.scalar_bounds_of_norm_le_one L s D hnorm1 hne
  have ha : ∀ ψ : OpenPartialHomeomorph X (Fin e → ℂ), IsCompatChart A ψ → ∀ z ∈ ψ.target, ∀ w,
      0 ≤ formAt ψ K z w := by
    obtain ⟨C, hC, h⟩ := GlobalTheory.T.form_bounded_by_positive_potential A K K hK hK hKp
    intro ψ hψ z hz w
    have h1 := h ψ hψ z hz w
    have h2 := abs_nonneg (formAt ψ K z w)
    by_contra hneg
    push_neg at hneg
    nlinarith
  have hCi : ∀ i : Fin m, ∃ C : ℝ, 0 < C ∧ ∀ ψ : OpenPartialHomeomorph X (Fin e → ℂ),
      IsCompatChart A ψ → ∀ z ∈ ψ.target, ∀ w, |formAt ψ (L i) z w| ≤ C * formAt ψ K z w :=
    fun i => GlobalTheory.T.form_bounded_by_positive_potential A (L i) K (hB i).1 hK hKp
  choose Cf hCf hCfb using hCi
  set Kc : ℝ := 1 + ∑ i, Cf i with hKcdef
  have hKc : 0 < Kc := by
    have : 0 ≤ ∑ i, Cf i := Finset.sum_nonneg fun i _ => (hCf i).le
    linarith
  have hchern : ∀ (i : Fin m) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)), IsCompatChart A ψ →
      ∀ z ∈ ψ.target, ψ.symm z ∉ ⋃ j, D j → ∀ w,
      |ddcAt ψ (rComp L s i) z w| ≤ Kc * formAt ψ K z w := by
    intro i ψ hψ z hz hzD w
    have hzi : ψ.symm z ∉ D i := fun h => hzD (Set.mem_iUnion.2 ⟨i, h⟩)
    rw [GlobalTheory.T.ddc_boundary_potential_eq_form A L s D hB i ψ hψ z hz hzi w]
    have h1 := hCfb i ψ hψ z hz w
    have h0 := ha ψ hψ z hz w
    have hle : Cf i ≤ Kc := by
      have : Cf i ≤ ∑ j, Cf j :=
        Finset.single_le_sum (f := Cf) (fun j _ => (hCf j).le) (Finset.mem_univ i)
      linarith
    calc |formAt ψ (L i) z w| ≤ Cf i * formAt ψ K z w := h1
      _ ≤ Kc * formAt ψ K z w := mul_le_mul_of_nonneg_right hle h0
  obtain ⟨C7, hC7, h7⟩ := GlobalTheory.T.gradient_boundary_potential_bound A K L s D hK hKp hB
  have h7' : ∀ (i : Fin m) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)), IsCompatChart A ψ →
      ∀ z ∈ ψ.target, ψ.symm z ∉ ⋃ j, D j → ∀ w,
      gradSqAt ψ (rComp L s i) z w ≤ C7 * Real.exp (rComp L s i (ψ.symm z)) * formAt ψ K z w :=
    fun i ψ hψ z hz hzD w => h7 i ψ hψ z hz (fun h => hzD (Set.mem_iUnion.2 ⟨i, h⟩)) w
  have hTS : ∀ c : ℝ, 0 < c → c ≤ Real.exp 1 / (2 * (m + 1) * Kc) → TwoSided A K L s D c := by
    intro c hc hcs
    apply GlobalTheory.T.poincare_form_bound_of_ddc A K L s D Kc c hK hB hKc hchern ha hc
    have hm : (0 : ℝ) < 2 * (m + 1) * Kc := by positivity
    have h1 : c * (2 * (m + 1) * Kc) ≤ Real.exp 1 := by
      rwa [le_div_iff₀ hm] at hcs
    have h2 : 0 ≤ c * Kc := by positivity
    nlinarith [Real.exp_pos 1]
  refine ⟨Real.exp 1 / (2 * (m + 1) * Kc), by positivity, hopen, hSB, ?_, ?_⟩
  · intro c hc hcs
    have hT := hTS c hc hcs
    refine ⟨GlobalTheory.T.poincare_potential_is_potential A K L s D c hK hB, hT,
      GlobalTheory.T.poincare_form_two_sided_bound A K L s D Kc C7 c hK hB hopen hSB hKc hchern ha hC7 h7' hc hT, ?_⟩
    apply GlobalTheory.T.potential_extends_across_boundary A (poincarePot K L s c) D hopen (GlobalTheory.T.poincare_potential_is_potential A K L s D c hK hB)
      (GlobalTheory.T.adapted_polydisc_exists_at A L s D hB)
    intro ψ σ hψ
    obtain ⟨ρ, hρ, -, h⟩ := GlobalTheory.T.poincare_metric_local_bound A K L s D ψ σ hK hKp hB hψ
    exact ⟨ρ, hρ, h c hc hT⟩
  · intro ψ σ hψ
    obtain ⟨ρ, hρ, hρ2, hP2⟩ := GlobalTheory.T.poincare_metric_local_bound A K L s D ψ σ hK hKp hB hψ
    obtain ⟨C3, hC3, h3⟩ := GlobalTheory.T.boundary_potential_comparable_tsum A L s D ψ σ hB hψ
    refine ⟨ρ, hρ, hρ2, ⟨C3, hC3, fun z hz hzD => h3 z (Metric.ball_subset_ball hρ2 hz) hzD⟩,
      fun c hc hcs => hP2 c hc (hTS c hc hcs)⟩
end GlobalTheory
