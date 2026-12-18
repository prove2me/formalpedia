-- Prove2me | solution 1 for UpperTheory.HeckeLevelFrameExistence.levOff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T00:59:21.438895+00:00
-- url     : https://prove2.me/submissions/acda19b8-5848-41a1-b968-9c378b2af970

import Definitions.hex_6f.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_FrameMatching_HeckeEigenvalueFiniteness_PowEigAlt
import Definitions.hex_ce.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_CompFixSAlt
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_92.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedVectorGivesLocalComponentSphericalVectStatement
import Definitions.hex_21.hex_81.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_FrameMatching_HeckeEigenvalueFiniteness_KUEqKLOfNotMemBad
import Theorems.hex_f3.hex_4f.Thm_UpperTheory_HeckeLevelFrameExistence_loc_KU_eq_iwU_of_mem
import Theorems.hex_6c.hex_21.Thm_UpperTheory_HeckeLevelFrameExistence_KU_off
import Theorems.hex_21.hex_65.Thm_UpperTheory_HeckeLevelFrameExistence_KU_eq_KL_of_not_mem_bad
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_be.hex_25.Thm_GlobalTheory_CompanionTheory_IwLevels_isOpen_iwU
import Theorems.hex_4b.hex_a7.Thm_GlobalTheory_CompanionTheory_IwLevels_iwU_le_KL
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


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
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
  PositivityTheory.Rg.BcB.F.Choice PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.FX
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.HeckeLevelFrameExistence
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {hR : Rd.ReadLimit} {π : Submodule ℂ (UA E n → ℂ)}
  {S : Finset (Pl E)} (F₀ : Frame0 hR π S) (T' : Finset (Pl E)) (c : Pl E → (Fin n → ℤ) →₀ ℂ) (e : ∀ w : Pl E, GLw n w → ℂ)
  (b : ∀ w : Pl E, GLw n w)
namespace UpperTheory.HeckeLevelFrameExistence
theorem _root_.solution (hT : ∀ w ∈ T', w ∈ F₀.Sec ∧ IsWitt n w (b w)) :
    U.LevelOff F₀.Sec (F₀.loc T' c e b).B (F₀.loc T' c e b).KU := by
  refine ⟨fun w hw => ?_, ⟨fun w => ?_, ?_⟩, fun w hw => ?_⟩
  · rcases Finset.mem_union.1 (Finset.mem_coe.1 hw) with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact (hT w h).1
      · exact (F₀.S₀ w h).1
    · exact (F₀.bad w h).1
  · by_cases hw : w ∈ T'
    · rw [loc_KU_eq_iwU_of_mem F₀ T' c e b hw]
      exact ⟨GlobalTheory.CompanionTheory.IwLevels.isOpen_iwU n w _, GlobalTheory.CompanionTheory.IwLevels.iwU_le_KL n w _ (hT w hw).2.1, fun k hk => hk⟩
    · rw [KU_off F₀ T' c e b hw]
      exact F₀.levFam.1 w
  · filter_upwards [F₀.levFam.2, T'.finite_toSet.compl_mem_cofinite] with w h1 h2
    rw [KU_off F₀ T' c e b h2, h1]
  · have h1 : w ∉ T' := fun h => hw (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have h2 : w ∉ F₀.d₀.S₀ := fun h => hw (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have h3 : w ∉ F₀.d₀.Bad := fun h => hw (Finset.mem_union_right _ h)
    rw [KU_off F₀ T' c e b h1, KU_eq_KL_of_not_mem_bad F₀ h2 h3]
end UpperTheory.HeckeLevelFrameExistence
