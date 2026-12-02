-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.rootTower_proportional_of_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:29:58.85583+00:00
-- url     : https://prove2.me/submissions/e51b07d1-eda3-432b-afdc-ddc72941ca9e

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeWeightFormula
import Definitions.hex_3a.hex_79.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PolarizationPolynomialCoeffBoundStatement
import Definitions.hex_74.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeLinearFunctionalsStatement
import Definitions.hex_67.hex_38.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerGeometricAgreementStatement
import Definitions.hex_ed.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerProportional
import Theorems.hex_33.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealProp_map_monomial_eq_zero
import Theorems.hex_e4.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealProp_rhoWt_regDominant
import Theorems.hex_74.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealProp_RealTie_n_pos
import Theorems.hex_62.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealProp_lin_eq_zero
import Theorems.hex_06.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealProp_degree_mapDomain_some
import Theorems.hex_3d.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealProp_geoFun_monomial_of_ne
import Theorems.hex_56.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealProp_neg_sum_eq_linA
import Theorems.hex_d0.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealProp_exists_geoFun_eq
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree
import Theorems.hex_3c.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_Top_flagDeg_eq_weyl
import Theorems.hex_03.hex_4a.Thm_GlobalTheory_T_flag_degree_linear_functionals
import Theorems.hex_c3.hex_c0.Thm_GlobalTheory_T_real_tower_geometric_agreement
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
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open RealProp
namespace GlobalTheory.CompanionTheory.Ar.Top
theorem _root_.solution : PB.Proportional → PB.Inputs → ∀ II : IntersectionSystem,
    IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) [Nonempty Ψ] (T : RootTower Ψ N)
    (R : RealTower T), R.Unif → T.Proportional := by
  intro hProp hI II hII Ψ _ _ N _ T R hU
  have hrho : 0 < flagDeg (rhoWt : Wt Ψ N) := (flagDeg_eq_weyl Ψ N rhoWt).2.1 (rhoWt_regDominant Ψ N)
  have hvol : ∀ c : T.Comp, ∃ κ : ℝ, 0 < κ ∧ T.vol c = κ ∧ ∀ (B : ℕ) (lam : Wt Ψ N),
      (T.M B c).geoFun (toA (linRoot lam ^ dimFl Ψ N)) = κ * flagDeg lam := by
    intro c
    obtain ⟨κ, hκ, h⟩ := exists_geoFun_eq hProp hI II hII R hU c
    refine ⟨κ, hκ, ?_, h⟩
    rw [RootTower.vol, h, mul_div_assoc, div_self hrho.ne', mul_one]
  obtain ⟨Φd, hΦd⟩ := (GlobalTheory.T.flag_degree_linear_functionals Ψ N).1
  refine ⟨fun c => ?_, fun B c F => ?_, fun B B' c => ?_⟩
  · obtain ⟨κ, hκ, hv, -⟩ := hvol c
    rw [hv]
    exact hκ
  · obtain ⟨κ, -, hv, h⟩ := hvol c
    rw [hv]
    have hL : (T.M B c).geoFun ∘ₗ (rename (R := ℝ) (Option.some : Ψ × Fin N → Option (Ψ × Fin N))).toLinearMap
        - κ • Φd = 0 := by
      apply lin_eq_zero
      intro m
      by_cases hm : m.degree = dimFl Ψ N
      · refine map_monomial_eq_zero (dimFl Ψ N) _ (fun a => ?_) m hm
        have hlin : (-∑ x, C (a x) * X x : MvPolynomial (Ψ × Fin N) ℝ) = linRoot (fun τ i => a (τ, i)) := rfl
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
          hΦd, smul_eq_mul]
        rw [hlin]
        have h1 := h B (fun τ i => a (τ, i))
        simp only [toA] at h1
        rw [h1, flagDeg, sub_self]
      · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
          hΦd, smul_eq_mul, rename_monomial]
        rw [geoFun_monomial_of_ne _ _ (by rwa [degree_mapDomain_some]),
          (GlobalTheory.T.flag_degree_linear_functionals Ψ N).2.2.2 _ _ (isHomogeneous_monomial _ rfl) hm, mul_zero, sub_zero]
    have h2 := LinearMap.congr_fun hL F
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
      hΦd, smul_eq_mul, LinearMap.zero_apply] at h2
    simp only [toA]
    exact sub_eq_zero.mp h2
  · have hnR : (0 : ℝ) < (R.n c : ℝ) := by exact_mod_cast RealTie_n_pos (R.tie 0 c)
    have hL : (T.M B c).geoFun - (T.M B' c).geoFun = 0 := by
      apply lin_eq_zero
      intro m
      by_cases hm : m.degree = dimFl Ψ N
      · refine map_monomial_eq_zero (dimFl Ψ N) _ (fun a => ?_) m hm
        rw [LinearMap.sub_apply, sub_eq_zero, neg_sum_eq_linA]
        have k1 := GlobalTheory.T.real_tower_geometric_agreement hI II hII Ψ N (T.M B c) (R.Sys c) (R.n c) (R.tie B c)
          (fun τ i => a (some (τ, i))) (-a none)
        have k2 := GlobalTheory.T.real_tower_geometric_agreement hI II hII Ψ N (T.M B' c) (R.Sys c) (R.n c) (R.tie B' c)
          (fun τ i => a (some (τ, i))) (-a none)
        rw [R.kA_eq B B' c, ← k2] at k1
        exact mul_left_cancel₀ hnR.ne' k1
      · rw [LinearMap.sub_apply, geoFun_monomial_of_ne _ _ hm, geoFun_monomial_of_ne _ _ hm, sub_zero]
    exact sub_eq_zero.mp hL
end GlobalTheory.CompanionTheory.Ar.Top
