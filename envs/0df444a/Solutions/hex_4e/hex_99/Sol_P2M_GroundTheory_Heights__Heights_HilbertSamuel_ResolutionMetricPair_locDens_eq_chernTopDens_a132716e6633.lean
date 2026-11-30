-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionMetricPair_locDens_eq_chernTopDens_a132716e6633
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:13:34.435141+00:00
-- url     : https://prove2.me/submissions/351fd86b-a550-4ca0-a469-a21137c514e6

import Mathlib
import Definitions.hex_71.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionMetricPair
import Definitions.hex_9f.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensChartSum
import Definitions.hex_9c.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionPotentials
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_0e.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeStA
import Definitions.hex_ec.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionMetricPair
import Theorems.hex_e0.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionMetricPair_isSmoothMetric_interp_9434fb374392
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_34.hex_94.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isPotential_resPot_e2d0b2970065
import Theorems.hex_45.hex_7b.Thm_P2M_ReciprocityTheory_AnForm_M_hessC_const_mul__03a5d330ff52
import Theorems.hex_1e.hex_31.Thm_ReciprocityTheory_AnForm_A_mdisc_const
import Theorems.hex_7e.hex_f2.Thm_ReciprocityTheory_AnForm_M_hessCGerm
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_05.hex_8d.Thm_ReciprocityTheory_AnForm_M_locDensBase
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_3a.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gaamix_ne_zero_of_mcPts
import Theorems.hex_8e.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_interp_rho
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter
  Topology Set
open scoped ContDiff ENNReal
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionMetricPair
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] (d : HSMDatum D Ω κ)
variable {r : ℕ} (pt : Fin r → d.R.X) (hcov : ∀ x, ∃ i, x ∈ nbhd d (pt i))
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionMetricPair
theorem _root_.solution (m₁ : ConeMetric ℂ (Ix κ)) (hm₁ : IsSmoothMetric m₁) (t : ℝ) (j : Fin r)
    {y : Fin D → ℂ} (hy : y ∈ ((atlas d pt hcov).chart j).target) :
    locDens (atlas d pt hcov) (fun _ => resPot d (interp d.m m₁ t)) j y =
      chernTopDens ((weight d pt hcov d.m d.smooth).lerp (weight d pt hcov m₁ hm₁) t) j y := by
  obtain ⟨hy1, hyU⟩ := mem_atlas_target d pt hcov hy
  have hΦ : ∀ _ : Fin D, IsPotential d.R.A (resPot d (interp d.m m₁ t)) :=
    fun _ => isPotential_resPot d (isSmoothMetric_interp d.smooth hm₁ t)
  have hbase := locDensBase d.R.A (fun _ => resPot d (interp d.m m₁ t)) hΦ (chartIdx d.R.A (pt j)) y hy1
    (fun _ => pt j) (fun _ => hyU)
  set ψ : (Fin D → ℂ) → ℝ :=
    fun y' => Real.log ((interp d.m m₁ t).ρ (d.R.lift (pt j) (((atlas d pt hcov).chart j).symm y'))) with hψ
  have hL : locDens (atlas d pt hcov) (fun _ => resPot d (interp d.m m₁ t)) j y = maDens (fun _ => ψ) y :=
    hbase
  have hgerm : ((weight d pt hcov d.m d.smooth).lerp (weight d pt hcov m₁ hm₁) t).φ j ∘
      ((atlas d pt hcov).chart j).symm =ᶠ[𝓝 y] fun y' => 2 * ψ y' := by
    filter_upwards [((atlas d pt hcov).chart j).open_target.mem_nhds hy] with y' hy'
    have hne := gaamix_ne_zero_of_mcPts (d.R.mem (pt j) _ (mem_atlas_target d pt hcov hy').2)
    have h0 := d.m.pos _ hne
    have h1 := m₁.pos _ hne
    simp only [Function.comp_apply, Weight.lerp, weight, hψ, interp_rho]
    rw [Real.log_mul (Real.rpow_pos_of_pos h0 _).ne' (Real.rpow_pos_of_pos h1 _).ne', Real.log_rpow h0,
      Real.log_rpow h1]
    ring
  rw [hL]
  unfold chernTopDens maDens
  rw [hessCGerm _ _ y hgerm, hessC_const_mul', ReciprocityTheory.AnForm.A.mdisc_const, smul_smul, Matrix.det_smul,
    Fintype.card_fin]
  have hc : ((1 / Real.pi : ℝ) : ℂ) * ((2 : ℝ) : ℂ) = ((2 / Real.pi : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hc, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionMetricPair
