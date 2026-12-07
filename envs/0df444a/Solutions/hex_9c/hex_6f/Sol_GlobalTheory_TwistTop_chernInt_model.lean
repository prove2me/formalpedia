-- Prove2me | solution 1 for GlobalTheory.TwistTop.chernInt_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:13:36.392399+00:00
-- url     : https://prove2.me/submissions/335edad7-0e1d-4393-91a1-d2c424ee33fb

import Mathlib
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Definitions.hex_90.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericallySmoothModelStatement
import Definitions.hex_ba.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AnalyticWeightLinearCombStatement
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BijectiveCompAlgebraMap
import Theorems.hex_2f.hex_b2.Thm_GlobalTheory_TwistTop_exists_homeomorph
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_32.hex_87.Thm_GlobalTheory_CxPts_secondCountableTopology_of_isProjOver
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_c6.hex_e5.Thm_GlobalTheory_T_analytic_weight_linear_comb
import Theorems.hex_47.hex_fe.Thm_GlobalTheory_T_generically_smooth_model
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TwistTop
namespace GlobalTheory.TwistTop
theorem _root_.solution (hd : GlobalTheory.Published.ChernDegree) {F : Type} [Field F] [NumberField F] {Y : Var F} (M : Model Y)
    (L : HermLB M.p) {Δ : Y.Dv} {r : (L.B.pull M.j).ι → Y.Fnˣ} (h : Presents Δ (L.B.pull M.j) r) (σ : F →+* ℂ) :
    (L.φ (σ.comp (algebraMap (𝓞 F) F))).chernInt Y.dim Set.univ (fun _ => 1) = (Y.inter (fun _ => Δ) : ℝ) := by
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph F Y M σ
  have := CxPts.secondCountableTopology_of_isProjOver (σ.comp (algebraMap (𝓞 F) F)) M.ar.isProjOver
  obtain ⟨h₁, h₂⟩ := GlobalTheory.T.analytic_weight_linear_comb _ _ _ _ M.p Y.str _ σ Y.dim M.j Φ hΦ (GlobalTheory.T.generically_smooth_model F Y M _) inferInstance _ _ (L.cInf _)
  exact h₂.symm.trans (hd F Y σ Δ _ r h _ h₁).2
end GlobalTheory.TwistTop
