-- Prove2me | solution 2 for GlobalTheory.ThetaNeZero.mem_perGrp_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:27:03.509359+00:00
-- url     : https://prove2.me/submissions/d5081c6d-1585-4747-8f40-d6e3adeb02ac

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_0d.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContDiffOfDifferentiableFd
import Definitions.hex_bf.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_L2NormFundamentalDomain
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_f4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockHxDifferentiable
import Definitions.hex_8f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaValueStandardLatticeEqClassicalThetaStatement
import Definitions.hex_cc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfSelfD
import Definitions.hex_3b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIntegralHarmonicNeZeroAndIsHomogeneous
import Definitions.hex_a9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRuleExistsAndEval
import Definitions.hex_1a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAnalyticDataUnitFrameFramedPointStatement
import Definitions.hex_09.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaFunctionIsogenyRestrictionStatement
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_c9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemPerGrpOfIntegral
import Theorems.hex_d2.hex_ec.Thm_GlobalTheory_ThetaNeZero_hf_add_left
import Theorems.hex_3a.hex_e0.Thm_GlobalTheory_ThetaNeZero_hf_add_right
import Theorems.hex_cf.hex_79.Thm_GlobalTheory_ThetaNeZero_eq_zero_of_im
import Theorems.hex_f5.hex_27.Thm_GlobalTheory_Dict_SelfTorus_perf
import Theorems.hex_c4.hex_15.Thm_GlobalTheory_Dict_span_image_pv
import Theorems.hex_1a.hex_c2.Thm_GlobalTheory_SW_TensLat_EF_swap
import Theorems.hex_27.hex_94.Thm_GlobalTheory_SW_TensLat_span_of_selfD
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_41.hex_4b.Thm_GlobalTheory_ThFr_hermForm_Hm_pos
import Theorems.hex_4a.hex_03.Thm_GlobalTheory_ThFr_im_hermForm_Hm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.ThetaNeZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r) (x : Frame X.Ψ r)
variable {x}
namespace GlobalTheory.ThetaNeZero
theorem _root_.solution (hs : IsSympl X bas) (hx : x ∈ X.dom) {L : Lt E r} (hL : SelfD X L)
    {v : Fin g → ℂ}
    (hv : ∀ u ∈ L, ∃ k : ℤ, (hermForm (ThFr.Hm X bas idx x) (pv X idx x u) v).im = k) : v ∈ perGrp idx x L := by
  choose k hk using hv
  let φ : L →+ ℤ := AddMonoidHom.mk' (fun u => k u u.2) fun a b => by
    have h : (hermForm (ThFr.Hm X bas idx x) (pv X idx x ((a : Fin r → E) + b)) v).im = k _ (a + b).2 :=
      hk _ (a + b).2
    rw [pv_add', hf_add_left, add_im, hk _ a.2, hk _ b.2] at h
    exact_mod_cast h.symm
  obtain ⟨u₀, hu₀, hφ⟩ := SelfTorus.perf hs hL φ
  have h0 : v + pv X idx x u₀ = 0 := by
    refine eq_zero_of_im _ (fun z hz => hermForm_Hm_pos idx hs hx hz)
      (span_image_pv idx hs hx L (TensLat.span_of_selfD X hL)) ?_
    rintro _ ⟨u, hu, rfl⟩
    have h1 : (hermForm (ThFr.Hm X bas idx x) (pv X idx x u) (pv X idx x u₀)).im = (EF X u u₀ : ℝ) :=
      im_hermForm_Hm idx hs hx u u₀
    have h2 : ((k u hu : ℤ) : ℚ) = EF X u₀ u := hφ ⟨u, hu⟩
    rw [hf_add_right, add_im, hk u hu, h1, TensLat.EF_swap, ← h2]
    push_cast
    ring
  rw [eq_neg_of_add_eq_zero_left h0]
  exact neg_mem ⟨u₀, hu₀, rfl⟩
end GlobalTheory.ThetaNeZero
