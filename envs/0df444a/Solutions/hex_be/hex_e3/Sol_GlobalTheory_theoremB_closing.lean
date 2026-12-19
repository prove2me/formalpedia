-- Prove2me | solution 1 for GlobalTheory.theoremB_closing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T08:25:32.430499+00:00
-- url     : https://prove2.me/submissions/03e2c4ca-11b9-4791-ba6b-cb7036b9a3e6

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_42.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremBOfLocalFilteredHypothesesStatement
import Definitions.hex_6e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLiftingTheoremBHypothesesAdmittedStatement
import Definitions.hex_f9.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OnePlaceAdmissibleOfGapConstantLe
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EigenvalueProductMapsLetterLatticeOfConclusionsAStatement
import Definitions.hex_3b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeLaterClausesHoldStatement
import Definitions.hex_11.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpsExactAdm
import Definitions.hex_bb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLiftingTheoremBOfBlochKatoTateDualityEulerC
import Theorems.hex_b1.hex_c5.Thm_GlobalTheory_FontaineIneq_one_place_admissible_of_gap_constant_le
import Theorems.hex_1e.hex_89.Thm_GlobalTheory_T_letterConditionGlobal_of_N1used
import Theorems.hex_70.hex_98.Thm_GlobalTheory_T_localLifting_theoremB_hypotheses_admitted
import Theorems.hex_ca.hex_97.Thm_GlobalTheory_T_theoremB_of_localFilteredHypotheses
import Theorems.hex_69.hex_68.Thm_GlobalTheory_T_wachLattice_laterClauses_hold
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_jumps_exact_adm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK →
    Formalism.GaloisCohomology.LocalEulerCharK → ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F), ∀ C : ℝ, (320 : ℝ) ≤ C → ArcLiftingSetup.aux₃ D HW F C := by
  intro hBK hTD hEC D HW F Cm C hC
  have h22 : CrystallineLiftingBounds.adm22 D HW F := GlobalTheory.FontaineIneq.one_place_admissible_of_gap_constant_le D HW F
  have h23 : CrystallineLiftingBounds.adm23 D HW F := (GlobalTheory.jumps_exact_adm D HW F).1
  have hN1 : Formalism.MainNotions.DeltaInvariantLattices.DeltaInvariantNormBound D HW F Cm := GlobalTheory.T.wachLattice_laterClauses_hold D HW F Cm
  have hC4 : Formalism.MainNotions.N.LetterConditionGlobal D HW F := GlobalTheory.T.letterConditionGlobal_of_N1used D HW F Cm hN1
  exact GlobalTheory.T.theoremB_of_localFilteredHypotheses D HW F Cm C 10 23 32 32 8 hC h22 h23 hC4 (GlobalTheory.T.localLifting_theoremB_hypotheses_admitted hBK hTD hEC D HW F Cm)
end GlobalTheory
