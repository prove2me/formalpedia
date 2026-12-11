-- Prove2me | solution 1 for GlobalTheory.FinalJoin2.FullExt.exists_delta_xiAt_noVol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-11T05:02:08.893045+00:00
-- url     : https://prove2.me/submissions/7283000c-f525-47f8-85a3-759545617020

import Mathlib
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_NormComparisonConstants
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_66.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ShortGenIndepConnection
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_e3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCoeffDeltaOKOfCover
import Definitions.hex_ab.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSpecialPrimeLevelCoverOfFieldConditionsStatement
import Definitions.hex_17.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LawsShortOfDeltaOK
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPsiTieOfValues
import Definitions.hex_ac.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSecCharVal
import Definitions.hex_5e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFullDataExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_20.hex_5c.Thm_GlobalTheory_T_exists_specialPrime_levelCover_of_fieldConditions
import Theorems.hex_4c.hex_77.Thm_GlobalTheory_TwistTie_exists_psiTie_of_xiAt
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_XiFun_exists_fun_xiAt
import Theorems.hex_80.hex_92.Thm_GlobalTheory_exists_coeff_deltaOK_of_cover
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.RunJoin GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.CompRat GlobalTheory.Member
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinalJoin2 GlobalTheory.FinalJoin2.FullExt
namespace GlobalTheory.FinalJoin2.FullExt
theorem _root_.solution (D : D7) (J : CoreJ D) (hJ : LawsJ J) (hP : J.Q.Pins) (hC : J.Q.Canon) (p : ℕ) (hF : FieldOK0 D p)
    (P : HeightOneSpectrum (𝓞 D.host.K)) (hp : ((p : ℕ) : 𝓞 D.host.K) ∈ P.asIdeal) (xi : (AfE D)ˣ →* ℂˣ)
    (hxi : XiOK D p xi) (j : ℕ) (hj : InR D j) :
    ∃ e : ∀ n, DeltaDat (J.Q.Xo j) J.Q.c n, ∀ n, (∃ φ, e n = GlobalTheory.FormTies.withCoeff (e 0) φ) ∧
      DeltaOK (e n) p (P.asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E))) ∧ XiAt J j (e n) xi := by
  obtain ⟨hpr, -, hd⟩ := GlobalTheory.T.exists_specialPrime_levelCover_of_fieldConditions D J.Q hP hC p hF P hp
  obtain ⟨d, hc, ha⟩ := hd j hj
  obtain ⟨f, hc', hr', hx⟩ := GlobalTheory.XiFun.exists_fun_xiAt D J hJ j hj p _ d xi hc ha hxi
  have ht := GlobalTheory.TwistTie.exists_psiTie_of_xiAt D J hJ j hj p _ { d with cδ := f } xi hpr hc' ha hxi hx
  obtain ⟨φ, hφ⟩ := GlobalTheory.exists_coeff_deltaOK_of_cover _ _ _ _ _ _ _ p _ hc' hr' ht
  exact ⟨fun n => GlobalTheory.FormTies.withCoeff { d with cδ := f } (φ n), fun n => ⟨⟨φ n, rfl⟩, hφ n, hx⟩⟩
end GlobalTheory.FinalJoin2.FullExt
