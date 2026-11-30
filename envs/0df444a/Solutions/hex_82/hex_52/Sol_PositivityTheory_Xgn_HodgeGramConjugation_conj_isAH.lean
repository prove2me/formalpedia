-- Prove2me | solution 1 for PositivityTheory.Xgn.HodgeGramConjugation.conj_isAH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:43:30.800059+00:00
-- url     : https://prove2.me/submissions/4d935564-2ba8-47fd-af66-0fa11b5822c9

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_03.hex_38.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HodgeGramComplexConjugate
import Theorems.hex_e0.hex_73.Thm_PositivityTheory_Xgn_HodgeGramConjugation_form_star
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.HodgeGramConjugation
open scoped CategoryTheory.Obj
variable {A A' : Over (Sp ℂ)} [GrpObj A] [GrpObj A'] {φ : A'.left ⟶ A.left} [IsIso φ]
namespace PositivityTheory.Xgn.HodgeGramConjugation
theorem _root_.solution (h : IsGrpPullback A' A cj φ) {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
    {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ} (H : u.IsAH Hm χ) :
    (conjUnif h u).IsAH (Hm.map star) (fun l => star (χ ⟨star l.1, l.2⟩)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := H
  refine ⟨h₁.map _ (fun _ => rfl), fun z hz => ?_, fun l => by rw [norm_star, h₃], fun l J z hz => ?_⟩
  · rw [form_star, Complex.star_def, Complex.conj_re]
    exact h₂ _ (star_ne_zero.2 hz)
  · have e := h₄ ⟨star l.1, l.2⟩ (J PUnit.unit) (star z) ((top_le_tw_pull h L _ J).1 hz)
    show star (u.fr _ (star z)) = _ * star (u.fr _ (star (z + l.1)))
    rw [e, form_star, form_star, star_add]
    simp only [Complex.star_def, map_mul, ← Complex.exp_conj, map_add, map_div₀, Complex.conj_ofReal, map_ofNat]
end PositivityTheory.Xgn.HodgeGramConjugation
