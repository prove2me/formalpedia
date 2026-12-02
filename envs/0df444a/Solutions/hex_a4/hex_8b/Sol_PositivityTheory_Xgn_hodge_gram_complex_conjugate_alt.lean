-- Prove2me | solution 1 for PositivityTheory.Xgn.hodge_gram_complex_conjugate_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:10:08.179094+00:00
-- url     : https://prove2.me/submissions/3afcbaeb-6a1e-4e15-91c9-ccdd15a2214c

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
import Theorems.hex_82.hex_52.Thm_PositivityTheory_Xgn_HodgeGramConjugation_conj_isAH
import Theorems.hex_7e.hex_02.Thm_PositivityTheory_Xgn_HodgeGramConjugation_twVec_comp
import Theorems.hex_ea.hex_fa.Thm_PositivityTheory_Xgn_HodgeGramConjugation_conj_isDiff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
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
open PositivityTheory.Xgn.HodgeGramConjugation
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] (L : LB G.left) (x x' : Sp ℂ ⟶ S) (k : ℕ) (v : Fin k → (epsAt x ⟶ G)) (v' : Fin k → (epsAt x' ⟶ G)) (Γ : Matrix (Fin k) (Fin k) ℂ), x' = spMap (starRingEnd ℂ) ≫ x → (∀ a, (v' a).left = spMap (dualMap (starRingEnd ℂ)) ≫ (v a).left) → IsHodgeGram G L x v Γ → IsHodgeGram G L x' v' (Γ.map star) := by
  intro S G _ L x x' k v v' Γ hx hv ⟨Q, ψ, t, u, Hm, χ, W, hψ, hL, hAH, ht, hΓ⟩
  have : IsIso cj := ⟨cj, cj_cj, cj_cj⟩
  have h : IsGrpPullback (pullPol cj Q).A Q.A cj (pullback.fst Q.A.hom cj) := isGrpPullback_pullback Q.A cj
  have : IsIso (X := (pullPol cj Q).A.left) (pullback.fst Q.A.hom cj) :=
    inferInstanceAs (IsIso (pullback.fst Q.A.hom cj))
  refine ⟨pullPol cj Q, pullback.fst Q.A.hom cj ≫ ψ, fun i => twVec h (t i), conjUnif h u, Hm.map star, _,
    fun i => star (W i), (h.comp hψ).congr hx.symm rfl, ?_, conj_isAH h u hAH,
    fun i => ⟨?_, conj_isDiff h u (ht i).2⟩, fun i j => ?_⟩
  · exact hL.chartPull (chartPullSame L _ _ _ (pullback.fst Q.A.hom cj) fun _ => rfl) (chartPullPull Q.L _ _ rfl)
  · rw [hv, ← (ht i).1]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ) (twVec_comp h (t i))).trans (Category.assoc _ _ _))
  · have e : hermForm (Hm.map star) (star (W i)) (star (W j)) = star (hermForm Hm (W i) (W j)) := by
      unfold hermForm
      rw [form_star]
      simp only [star_star]
    refine Eq.trans ?_ (congrArg ((Real.pi : ℂ) * ·) e).symm
    rw [Matrix.map_apply, hΓ, star_mul', Complex.star_def, Complex.conj_ofReal]
end PositivityTheory.Xgn
