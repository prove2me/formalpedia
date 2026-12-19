-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Rig.regPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T02:12:03.313789+00:00
-- url     : https://prove2.me/submissions/baa0ec1b-7020-4ac5-96b8-521ee4657dc0

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_ThetaOfCsdR
import Definitions.hex_01.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgebraicWeightOfAutomorphicDefiniteUnitarStatement
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_fb.hex_43.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_AscSeedHolds2
import Definitions.hex_f6.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_LWeightEx
import Theorems.hex_1a.hex_26.Thm_PositivityTheory_Rg_BcB_F_Rig_infOfWeight_reg
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_a6.hex_85.Thm_GlobalTheory_CompanionTheory_ThetaGLLen_FullRank_IsLevel_inf
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_db.hex_df.Thm_GlobalTheory_FiltrationEquivalenceRelation_KSt_inf
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_52.hex_71.Thm_GlobalTheory_LengthCommensurable_inf
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_20.hex_b9.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_inf
import Theorems.hex_a3.hex_df.Thm_PI_TCS_Tr_inf
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.F
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rig
namespace PositivityTheory.Rg.BcB.F.Rig
theorem _root_.solution : RegPart := by
  intro E _ _ _ n D hr i τ
  obtain ⟨lam, hlam⟩ := hr τ
  have hle : D.m i τ ≤ infOfWeight lam := by
    rw [← hlam, ← Finset.add_sum_erase Finset.univ (fun j => D.m j τ) (Finset.mem_univ i)]
    exact Multiset.le_add_right _ _
  obtain ⟨h1, h2⟩ := infOfWeight_reg lam
  exact ⟨D.m i τ, D.inf i τ, Multiset.nodup_of_le hle h1, fun x hx => h2 x (Multiset.subset_of_le hle hx)⟩
end PositivityTheory.Rg.BcB.F.Rig
