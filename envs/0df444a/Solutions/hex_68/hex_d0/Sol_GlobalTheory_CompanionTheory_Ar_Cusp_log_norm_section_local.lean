-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.log_norm_section_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:40:21.670393+00:00
-- url     : https://prove2.me/submissions/f73795bd-b04c-4984-814c-6991d5459baa

import Mathlib
import Definitions.hex_45.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PositionPot
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_c6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralModelFormulaStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Definitions.hex_46.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedHodgeHeightLimit
import Theorems.hex_cf.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_continuousOn_of_holoOn
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_51.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_ReHolAt_add
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M
variable {e : ℕ} {X : Type} [TopologicalSpace X] {I : Type} [Fintype I]
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution (A : FinHolAtlas e X) {U : Set X} (hU : IsOpen U) {s : X → I → ℂ}
    (hs : ∀ p, A.HoloOn U fun y => s y p) {y₀ : X} (hy₀ : y₀ ∈ U) {T : (I → ℂ) → ℂ}
    (hT : AnalyticAt ℂ T (s y₀)) (hT0 : T (s y₀) ≠ 0) {Q : (I → ℂ) → Prop}
    (hQ : ∀ᶠ z in 𝓝 (s y₀), Q z) :
    ∃ U' : Set X, IsOpen U' ∧ y₀ ∈ U' ∧ U' ⊆ U ∧ (∀ y ∈ U', Q (s y)) ∧ ∃ G : X → ℂ, A.HoloOn U' G ∧
      ∀ y ∈ U', Real.log ‖T (s y)‖ = (G y).re := by
  set L : (I → ℂ) → ℂ := fun z => Complex.log (T z / T (s y₀)) with hL
  have hLa : AnalyticAt ℂ L (s y₀) := by
    refine (hT.div analyticAt_const hT0).clog ?_
    simp [hT0]
  have hev : ∀ᶠ z in 𝓝 (s y₀), AnalyticAt ℂ L z ∧ T z ≠ 0 ∧ Q z :=
    hLa.eventually_analyticAt.and ((hT.continuousAt.eventually_ne hT0).and hQ)
  obtain ⟨N, hNsub, hNo, hzN⟩ := mem_nhds_iff.1 hev
  have hc := continuousOn_of_holoOn A hU hs
  refine ⟨U ∩ s ⁻¹' N, hc.isOpen_inter_preimage hU hNo, ⟨hy₀, hzN⟩, Set.inter_subset_left,
    fun y hy => (hNsub hy.2).2.2, fun y => L (s y) + (Real.log ‖T (s y₀)‖ : ℂ), ?_, ?_⟩
  · intro j w hw
    have hsw : AnalyticAt ℂ (fun w => s ((A.chart j).symm w)) w :=
      analyticAt_pi_iff.2 fun p => hs p j w ⟨hw.1, hw.2.1⟩
    have hcomp : AnalyticAt ℂ (fun w => L (s ((A.chart j).symm w))) w :=
      AnalyticAt.comp' (hNsub hw.2.2).1 hsw
    exact hcomp.add analyticAt_const
  · intro y hy
    have hTy := (hNsub hy.2).2.1
    simp only [hL, Complex.add_re, Complex.ofReal_re, Complex.log_re, norm_div]
    rw [Real.log_div (norm_ne_zero_iff.2 hTy) (norm_ne_zero_iff.2 hT0)]
    ring
end GlobalTheory.CompanionTheory.Ar.Cusp
