-- Prove2me | solution 1 for GlobalTheory.ThmECorA.closing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T08:22:25.154833+00:00
-- url     : https://prove2.me/submissions/d408f8be-f70e-493f-9894-38031148ecc9

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalCorollaryConstant
import Definitions.hex_5e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecordCaseA
import Definitions.hex_0d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFullFaithfulExactPsiStatement
import Definitions.hex_d6.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitGenExists
import Definitions.hex_cd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineAndDecompletion
import Definitions.hex_bf.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLiftingTheoremEHypothesesAdmittedStatement
import Definitions.hex_06.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremECorollaryAClosingAllData
import Theorems.hex_64.hex_77.Thm_Formalism_MainNotions_N_Ln03_local_corollary_of_de_rham
import Theorems.hex_bd.hex_31.Thm_GlobalTheory_Decompl_fontaine_and_decompletion
import Theorems.hex_22.hex_e8.Thm_GlobalTheory_Per_DdREqDcris_record_caseA
import Theorems.hex_6b.hex_ce.Thm_GlobalTheory_T_fontaine_fullFaithful_exact_psi
import Theorems.hex_76.hex_9e.Thm_GlobalTheory_T_localLifting_theoremE_hypotheses_admitted
import Theorems.hex_73.hex_94.Thm_GlobalTheory_WachUnit_unitGen_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.ThmECorA
open Formalism.BasicNotions.Loc
namespace GlobalTheory.ThmECorA
theorem _root_.solution (hBK : GlobalTheory.Published.BlochKatoLocal) (hTD : Formalism.GaloisCohomology.LocalTateDualityK)
    (hEC : Formalism.GaloisCohomology.LocalEulerCharK) :
    ∃ C₀ : ℝ, ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F),
      WachCoordinates.Conclusion1 D 800 ∧ ∀ C₂ : ℝ, C₀ ≤ C₂ → WachCoordinates.Conclusion2 D C₂ := by
  refine ⟨Formalism.MainNotions.N.Ln03.localCorollaryConstant, fun D HW F Cm => ?_⟩
  have hDdR := fun (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (h : CaseA K LL) =>
    GlobalTheory.Per.DdREqDcris.record_caseA D l K LL h
  have h9 := GlobalTheory.Decompl.fontaine_and_decompletion D HW F
  have hFont := GlobalTheory.T.fontaine_fullFaithful_exact_psi D HW F
  have hUG : ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (h : CaseA K LL), 5 ≤ l →
      ∃ e, Formalism.MainNotions.WachCoordinates.Br.UnitGen ((HW l).W K 1 LL h.2.2) e :=
    fun l _ K LL h _ => GlobalTheory.WachUnit.unitGen_exists D HW F l K 1 LL h.2.2
  have hA := GlobalTheory.T.localLifting_theoremE_hypotheses_admitted hBK hTD hEC D HW F Cm
  refine ⟨(Formalism.MainNotions.N.Ln03.local_corollary_of_de_rham D HW F Cm 10 800 _ rfl le_rfl hDdR h9 hFont hUG hA).1, fun C₂ hC₂ => ?_⟩
  exact (Formalism.MainNotions.N.Ln03.local_corollary_of_de_rham D HW F Cm 10 800 C₂ rfl hC₂ hDdR h9 hFont hUG hA).2
end GlobalTheory.ThmECorA
