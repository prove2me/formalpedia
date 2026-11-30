-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.sum_log_vertFactor_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:48:48.462643+00:00
-- url     : https://prove2.me/submissions/54bb5a0f-f8d8-4967-9cce-234560502a59

import Mathlib
import Definitions.hex_45.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PositionPot
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_c6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralModelFormulaStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Definitions.hex_46.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedHodgeHeightLimit
import Theorems.hex_68.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_log_norm_section_local
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_51.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_ReHolAt_add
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
import Theorems.hex_7a.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_NbarLeviChartReg_vertFactor_local_f447c4f60e19
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution (D : ComponentData II Ψ K J Ω W) (M : XModel D) (F : Finset ℕ)
    (hF : ∀ p ∈ F, p ∈ D.S) {U : Set M.Xc} (hU : IsOpen U) {s : M.Xc → (Σ k, J k) → ℂ}
    (hs : ∀ y ∈ U, s y ∈ mcPts (mCoordIdeal D.y)) (hh : ∀ p, M.atlas.HoloOn U fun y => s y p)
    {y₀ : M.Xc} (hy₀ : y₀ ∈ U) :
    ∃ U' : Set M.Xc, IsOpen U' ∧ y₀ ∈ U' ∧ U' ⊆ U ∧ ∃ G : M.Xc → ℂ, M.atlas.HoloOn U' G ∧
      ∀ y ∈ U', ∑ p ∈ F, Real.log (D.vertFactor p (s y)) = (G y).re := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨U, hU, hy₀, subset_rfl, fun _ => 0, fun j w _ => analyticAt_const, fun y _ => by simp⟩
  | insert p F hp ih =>
    obtain ⟨U₁, hU₁, hy₁, hs₁, G₁, hG₁, hre₁⟩ := ih fun q hq => hF q (Finset.mem_insert_of_mem hq)
    obtain ⟨T, hT, hT0, hev⟩ := GroundTheory.Heights₂.Heights.NineStatements.NbarLeviChartReg.vertFactor_local D
      (hF p (Finset.mem_insert_self p F)) (hs y₀ hy₀)
    obtain ⟨U₂, hU₂, hy₂, hs₂, hQ, G₂, hG₂, hre₂⟩ := log_norm_section_local M.atlas hU hh hy₀ hT hT0 hev
    refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hy₁, hy₂⟩, fun y hy => hs₁ hy.1, fun y => G₂ y + G₁ y, ?_, ?_⟩
    · intro j w hw
      exact (hG₂ j w ⟨hw.1, hw.2.2⟩).add (hG₁ j w ⟨hw.1, hw.2.1⟩)
    · intro y hy
      rw [Finset.sum_insert hp, hQ y hy.2 (hs y (hs₂ hy.2)), hre₂ y hy.2, hre₁ y hy.1, Complex.add_re]
end GlobalTheory.CompanionTheory.Ar.Cusp
