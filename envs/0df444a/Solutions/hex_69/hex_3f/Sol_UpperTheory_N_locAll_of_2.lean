-- Prove2me | solution 2 for UpperTheory.N.locAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T07:24:01.600477+00:00
-- url     : https://prove2.me/submissions/46c36ed0-731d-4a19-8dff-d9b73cdf46c7

import Mathlib
import Definitions.hex_03.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiesAndInputsOfDualityEuler
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineAtAll
import Definitions.hex_e1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineRestrictFiniteExtensionJumpsStatement
import Definitions.hex_3e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrysOnCondOfEveryDatumStatement
import Definitions.hex_14.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoLocalAllOfTateDualityEulerCharStatement
import Definitions.hex_7f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremTbOfLocalBlochKatoDualityEulerStatement
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionExponentKillsInvariantsNoJumpZeroStatement
import Definitions.hex_0f.hex_17.Def_Development_AutomorphicArithmetic_ResidueCharacters_LiftKOf
import Definitions.hex_a8.hex_8e.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsKilledOverCyclotomic
import Definitions.hex_82.hex_f0.Def_Development_AutomorphicArithmetic_ResidueCharacters_TbKOf
import Definitions.hex_e0.hex_73.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistK
import Definitions.hex_eb.hex_b3.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocAllOf
import Theorems.hex_06.hex_a8.Thm_GlobalTheory_FontaineAll_fontaineAt_all
import Theorems.hex_c5.hex_e7.Thm_GlobalTheory_LocInputs_ties_and_inputs_of_duality_euler
import Theorems.hex_6b.hex_20.Thm_GlobalTheory_T_blochKatoLocal_all_of_tateDuality_eulerChar
import Theorems.hex_bd.hex_65.Thm_GlobalTheory_T_crysOnCond_of_every_datum
import Theorems.hex_2e.hex_f8.Thm_GlobalTheory_T_crystalline_restrict_finite_extension_jumps
import Theorems.hex_44.hex_ce.Thm_GlobalTheory_T_theorem_tb_of_local_blochKato_duality_euler
import Theorems.hex_ef.hex_9f.Thm_GlobalTheory_T_torsion_exponent_kills_invariants_of_good
import Theorems.hex_ac.hex_49.Thm_UpperTheory_N_TwistK_tbe_all
import Theorems.hex_df.hex_f1.Thm_UpperTheory_N_invariants_killed_over_cyclotomic_subfield_of_admissible
import Theorems.hex_20.hex_77.Thm_UpperTheory_N_liftK_of
import Theorems.hex_5f.hex_3c.Thm_UpperTheory_N_tbK_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
namespace UpperTheory.N
theorem _root_.solution (hbk : GlobalTheory.Published.BlochKatoLocal) (htd : Formalism.GaloisCohomology.LocalTateDualityK)
    (hec : Formalism.GaloisCohomology.LocalEulerCharK) (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (h54 : LiftingTheory.LiftTheoremAllCases D HW F 23 32 32)
    (hW : ∀ (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL),
      EmbeddingTypeJumps.WachHypothesisLocal (LocalSituation.sit D.loc HW l (D.locA l) K s LL h) ((F l).E K s LL h).tie) :
    UpperTheory.N.LiftK (D.loc l) ∧ UpperTheory.N.InvariantsKilledOverCyclotomic (D.loc l) ∧ UpperTheory.N.TBK (D.loc l) := by
  have hres : ElementDenominator.CrystallineRestrictionToExtension D.loc := GlobalTheory.T.crystalline_restrict_finite_extension_jumps D
  have hF := GlobalTheory.FontaineAll.fontaineAt_all D l
  obtain ⟨_J, hA⟩ := GlobalTheory.LocInputs.ties_and_inputs_of_duality_euler htd hec D HW F
  exact ⟨UpperTheory.N.liftK_of D HW F l h54 hres hF,
    UpperTheory.N.invariants_killed_over_cyclotomic_subfield_of_admissible D HW F l hW (fun K s LL h => GlobalTheory.T.torsion_exponent_kills_invariants_of_good hbk htd hec D HW F Cm l K s LL h) hres hF,
    UpperTheory.N.tbK_of D HW F l (GlobalTheory.T.theorem_tb_of_local_blochKato_duality_euler hbk htd hec D HW F Cm) (GlobalTheory.T.crysOnCond_of_every_datum D HW F) hW
      (UpperTheory.N.TwistK.tbe_all D HW F hA (GlobalTheory.T.blochKatoLocal_all_of_tateDuality_eulerChar hbk htd hec D) l) hres hF⟩
end UpperTheory.N
