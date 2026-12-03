-- Prove2me | solution 1 for GlobalTheory.HeightsClauseCompare.heights_iff_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:32:52.914269+00:00
-- url     : https://prove2.me/submissions/078d61a8-a111-4cb6-a48f-7438bc1fc22c

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_a8.hex_fd.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_LocalRingStructure
import Definitions.hex_98.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LetterSandwichOfFrobMatrices
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_cd.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CriterionWithoutRoot
import Definitions.hex_e8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapLocRing
import Theorems.hex_8f.hex_6d.Thm_GlobalTheory_HeightsClauseCompare_jumps_iff
import Theorems.hex_47.hex_70.Thm_GlobalTheory_HeightsClauseCompare_partC_iff
import Theorems.hex_a3.hex_ab.Thm_GlobalTheory_HeightsClauseCompare_letterMax_eq
import Theorems.hex_55.hex_83.Thm_GlobalTheory_HeightsClauseCompare_partAB_iff_good
import Theorems.hex_b5.hex_7f.Thm_GlobalTheory_WachLettersCompare_Q_pow_smul_cancel
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_WachLettersCompare_letE_mul_self
import Theorems.hex_36.hex_07.Thm_GlobalTheory_WachLettersCompare_letE_smul_mem
import Theorems.hex_04.hex_52.Thm_GlobalTheory_WachLettersCompare_mem_Nl_iff
import Theorems.hex_07.hex_72.Thm_GlobalTheory_WachLettersCompare_neZero_letters
import Theorems.hex_ba.hex_3e.Thm_P2M_GlobalTheory_WachLettersCompare__D_smulA_1d6e3a28cb08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightsClauseCompare
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.LocalRingStructure
open GlobalTheory.WachLettersCompare (mem_Nl_iff letE_smul_mem φD_smulA neZero_letters Q_pow_smul_cancel
  letE_mul_self)
namespace GlobalTheory.HeightsClauseCompare
theorem _root_.solution (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (H : LocHW l P)
    (F : LocFon l P AI H) (C : LocCmpT l P AI H F) :
    HeightsFromJumps l P AI H F C ↔
      (∀ (K : FinExt l) (s : ℕ) (LL : FinExt l) (hg : Good K s LL), P5W (H.W K s LL hg)) ∧
      (∀ (K : FinExt l) (s : ℕ) (LL : FinExt l) (hg : Good K s LL),
        WachInfiniteLevelBound (H.W K s LL hg) (F.E K s LL hg).tie) := by
  constructor
  · intro h
    refine ⟨fun K s LL hg T M h' hT hJ => ?_, fun K s LL hg T M h' hT hJ => ?_⟩
    · have := h K s LL hg T hT M h' ((jumps_iff _ T M h').2 hJ)
      exact (partAB_iff_good H K s LL hg T hT M h').1 ⟨this.1, this.2.1⟩
    · have := (h K s LL hg T hT M h' ((jumps_iff _ T M h').2 hJ)).2.2
      rwa [letterMax_eq, letterMax_eq, partC_iff] at this
  · rintro ⟨h1, h2⟩ K s LL hg T hT M h' hJ
    have hJ' := (jumps_iff _ T M h').1 hJ
    have := (partAB_iff_good H K s LL hg T hT M h').2 (h1 K s LL hg T M h' hT hJ')
    refine ⟨this.1, this.2, ?_⟩
    rw [letterMax_eq, letterMax_eq, partC_iff]
    exact h2 K s LL hg T M h' hT hJ'
end GlobalTheory.HeightsClauseCompare
