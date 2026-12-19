-- Prove2me | solution 1 for GlobalTheory.TopBridge.twistedLatticeCohomology_theoremTOP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T07:23:44.268864+00:00
-- url     : https://prove2.me/submissions/6422ae80-6b98-40b4-b5d6-afd63ed49439

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_aa.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToAmbCoefH1EqCoefAmbToAmb
import Definitions.hex_de.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIndependentAdmissibleCocyclesResidue
import Definitions.hex_0d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleOfSurjective
import Definitions.hex_4d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineSumsTwistsCharactersExpectedJumps
import Definitions.hex_d3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesSubsetAdmissibleOfGoodO
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSmulEqZero
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Definitions.hex_22.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VanishOfLattice
import Definitions.hex_52.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsumCountNeg
import Definitions.hex_36.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StrictnessOfTied
import Definitions.hex_61.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPresTensor
import Definitions.hex_5b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsModThOfPres
import Definitions.hex_55.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StmtOfReal
import Definitions.hex_0e.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleUntwistedCharUnramifiedOfResidueRealis
import Definitions.hex_06.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeUsedPropertiesOfAdmittedStatement
import Definitions.hex_06.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExactLocalConditionsTopCoreStatement
import Definitions.hex_da.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH1LocalEulerFormulaStatement
import Definitions.hex_e1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedLatticeCohomologyTheoremTOP
import Theorems.hex_d9.hex_80.Thm_GlobalTheory_TopBridge_stmtAt_of_real
import Theorems.hex_81.hex_fe.Thm_GlobalTheory_BasePairs_real_of_presented
import Theorems.hex_11.hex_c7.Thm_GlobalTheory_RedFun_realD
import Theorems.hex_49.hex_cc.Thm_GlobalTheory_T_exactLocalConditions_topCore
import Theorems.hex_d7.hex_5e.Thm_GlobalTheory_T_wachLattice_usedProperties_of_admitted
import Theorems.hex_10.hex_6e.Thm_GlobalTheory_TopSteps_CharVanish_stmt_of_real
import Theorems.hex_a6.hex_e2.Thm_GlobalTheory_TopSteps_CrysRules_crysCalc
import Theorems.hex_94.hex_5e.Thm_GlobalTheory_TopSteps_admissibleUntwistedCharUnramified_of_residueRealisation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions
open GlobalTheory.PhiGam GlobalTheory.Models
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.TopBridge
namespace GlobalTheory.TopBridge
theorem _root_.solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F),
    tableLineDegreeTwo.Stmt D HW F Cm := by
  intro D HW F Cm hA l _ K LL hK lam hlam
  have htied : Nonempty (LocTied l (D.loc l) (D.locA l)) := ⟨D.locT l⟩
  have h18 := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h19 := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hreal : ∀ S : TopSit (D.loc l), S.Real := fun S =>
    GlobalTheory.BasePairs.real_of_presented (D.locA l) (HW l) (F l) S
      (GlobalTheory.RedFun.realD (D.locA l) (HW l) (F l) S)
      (GlobalTheory.T.wachLattice_usedProperties_of_admitted D HW F Cm hA l S.K S.LL S.hyp.1.2.1)
      (GlobalTheory.TopSteps.CrysRules.crysCalc (D.locA l) htied S)
  exact GlobalTheory.T.exactLocalConditions_topCore (D.loc l) (D.locA l) htied (HW l)
    (stmtAt_of_real h18.1 h18.2 (D.loc l) (D.locA l) htied hreal (fun K' LL' hc => h19 l K' LL' hc))
    (GlobalTheory.TopSteps.CharVanish.stmt_of_real (D.loc l) (D.locA l) htied hreal)
    (GlobalTheory.TopSteps.admissibleUntwistedCharUnramified_of_residueRealisation (D.loc l) (D.locA l) htied hreal)
    K LL hK lam hlam
end GlobalTheory.TopBridge
