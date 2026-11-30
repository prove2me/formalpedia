-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_liftF_onto_53789ed30ed3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:34:33.139205+00:00
-- url     : https://prove2.me/submissions/0fa65ab6-943d-461c-ad37-6aee7a28a911

import Mathlib
import Definitions.hex_99.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResToAnalyticRes
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
import Definitions.hex_06.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiSymMeasure
import Definitions.hex_ad.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MemCoordIdealOfIsHomogeneous
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_0d.hex_45.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeIntB
import Definitions.hex_c2.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAnResToAnalyticRes
import Theorems.hex_2c.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_sameOrbit_iff_3e557fbd8f06
import Theorems.hex_0f.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_sameOrbit_trans_72491b7147db
import Theorems.hex_4b.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_mem_pts_iff_c141d76b276e
import Theorems.hex_e9.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_lift_mdiff_5e8ad912ff69
import Theorems.hex_5d.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_liftF_eq_smul_737cc8cfe36e
import Theorems.hex_c3.hex_36.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_pts_subset_closure_8708aa1765d9
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_65.hex_d7.Thm_ReciprocityTheory_AnForm_M_dI_secondCountable
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ]
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] (d : HSMDatum D Ω κ)
attribute [local instance] cs
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
theorem _root_.solution (hND : NonvanishingDense.Statement) (z : Ix κ → ℂ) (hz : z ∈ pts (coordIdeal ℤ d.x)) :
    ∃ q, ∃ c : ℂ, c ≠ 0 ∧ z = c • liftF d q := by
  have hcl := pts_subset_closure d hND hz
  obtain ⟨w, hwS, hwlim⟩ := mem_closure_iff_seq_limit.1 hcl
  have hsurj : ∀ n, ∃ x, SameOrbit (ι := GlobalTheory κ) (d.R.lift x x) (w n) := fun n =>
    d.R.surj (w n) (mem_pts_iff.1 (hwS n).1) (fun h => (hwS n).2 ⟨(hwS n).1, h⟩)
  choose xs hxs using hsurj
  have := dI_secondCountable d.R.A
  obtain ⟨a, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := xs) (fun n => Set.mem_univ _)
  set L := d.R.lift a
  have hLlim : Tendsto (fun n => L (xs (φ n))) atTop (𝓝 (L a)) :=
    (lift_mdiff d a a (d.R.mem_U a)).continuousAt.tendsto.comp hlim
  have hev : ∀ᶠ n in atTop, xs (φ n) ∈ d.R.U a := hlim ((d.R.isOpen_U a).mem_nhds (d.R.mem_U a))
  have horb : ∀ᶠ n in atTop, ∃ b : ℂ, b ≠ 0 ∧ L (xs (φ n)) = b • w (φ n) := by
    filter_upwards [hev] with n hn
    exact sameOrbit_iff.1 (sameOrbit_trans (d.R.compat a _ _ ⟨hn, d.R.mem_U _⟩) (hxs (φ n)))
  have hz0 : z ≠ 0 := hz.1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz0
  replace hi : z i ≠ 0 := hi
  have hwφ : Tendsto (fun n => w (φ n)) atTop (𝓝 z) := hwlim.comp hφ.tendsto_atTop
  have hwi : Tendsto (fun n => w (φ n) i) atTop (𝓝 (z i)) :=
    ((continuous_apply i).tendsto z).comp hwφ
  have hwi0 : ∀ᶠ n in atTop, w (φ n) i ≠ 0 := hwi.eventually_ne hi
  have heq : (fun n => (L (xs (φ n)) i / w (φ n) i) • w (φ n)) =ᶠ[atTop] fun n => L (xs (φ n)) := by
    filter_upwards [horb, hwi0] with n hb hn
    obtain ⟨b, -, hb⟩ := hb
    rw [hb]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_assoc, div_self hn, mul_one]
  have hlim2 : Tendsto (fun n => (L (xs (φ n)) i / w (φ n) i) • w (φ n)) atTop (𝓝 ((L a i / z i) • z)) :=
    ((((continuous_apply i).tendsto _).comp hLlim).div hwi hi).smul hwφ
  have hLa : L a = (L a i / z i) • z := tendsto_nhds_unique hLlim (hlim2.congr' heq)
  have hLa0 : L a ≠ 0 := (mem_pts_iff.2 (d.R.mem a a (d.R.mem_U a))).1
  have hc0 : L a i / z i ≠ 0 := by
    intro h
    rw [h, zero_smul] at hLa
    exact hLa0 hLa
  obtain ⟨b, hb, hfb⟩ := liftF_eq_smul d a
  generalize L a i / z i = c0 at hLa hc0
  refine ⟨a, (b * c0)⁻¹, inv_ne_zero (mul_ne_zero hb hc0), ?_⟩
  rw [hfb, show resPt d a = L a from rfl, hLa, smul_smul, smul_smul, mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero hb hc0), one_smul]
end GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
