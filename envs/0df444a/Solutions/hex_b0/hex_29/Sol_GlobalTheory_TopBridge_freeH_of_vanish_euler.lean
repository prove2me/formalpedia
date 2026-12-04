-- Prove2me | solution 1 for GlobalTheory.TopBridge.freeH_of_vanish_euler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:31:34.45389+00:00
-- url     : https://prove2.me/submissions/5cccde8f-df81-429e-8d3a-83c94dae90a9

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
import Theorems.hex_49.hex_ef.Thm_GlobalTheory_AdmClasses_not_isUnit_integers
import Theorems.hex_a2.hex_20.Thm_GlobalTheory_CoefInt_integers_laws
import Theorems.hex_78.hex_62.Thm_GlobalTheory_FreeCoh_free_and_tensIso_gal
import Theorems.hex_de.hex_1b.Thm_GlobalTheory_FreeCoh_pow_mul_mem_nhds
import Theorems.hex_94.hex_13.Thm_GlobalTheory_LocalIntegers_isOpen_integers
import Theorems.hex_b2.hex_00.Thm_GlobalTheory_T_card_H1_local_euler_formula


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
theorem _root_.solution : Formalism.GaloisCohomology.LocalEulerCharK →
    ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P), S.Vanish → S.FreeH := by
  intro heul l _ P S hV
  obtain ⟨hs, ht, -, -, -⟩ := S.hyp
  obtain ⟨hDVR, -, -, hA, hF, hFr⟩ := GlobalTheory.CoefInt.integers_laws l S.LL
  haveI := hDVR
  haveI := hFr
  exact GlobalTheory.FreeCoh.free_and_tensIso_gal S.Γ hs.2.2.2.2.2 hA hF
    (GlobalTheory.LocalIntegers.isOpen_integers l S.LL)
    (fun U hU => GlobalTheory.FreeCoh.pow_mul_mem_nhds S.LL S.Γ.lam hs.2.2.2.2.2 U hU)
    ht.2.2.1.1 (GlobalTheory.AdmClasses.not_isUnit_integers l S.LL) hV.1 hV.2 ht.1 hs.2.2.1
    (fun M _ _ _ π hlm hlc h0 h2 => GlobalTheory.T.card_H1_local_euler_formula heul l S.K S.O M π hlm hlc h0 h2)
end GlobalTheory.TopBridge
