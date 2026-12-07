-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TrueColsTest.law0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:50:04.476321+00:00
-- url     : https://prove2.me/submissions/1f726666-7481-4f81-8f16-0937fca69739

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_f9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsAll
import Definitions.hex_96.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChainsSatisfyConditions
import Definitions.hex_7b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDataOkOfTrueColumnChoices
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnsPeriodMapDatumOkAndOverLevelPrime
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_74.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassSumPosHerm
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_07.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpacesNormHasFrame
import Definitions.hex_25.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsHypJetsAll
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ModelLamPDef
import Definitions.hex_db.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicPointDecoratedLatticeAllTwists
import Definitions.hex_b3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrime
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Theorems.hex_e8.hex_4e.Thm_GlobalTheory_Mem_Col2_TrueColsTest_forms_equiv
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ec.hex_ea.Thm_GlobalTheory_Mem_Col2_ClsZero_stepZero_classes_bijective_same_deco


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
  GlobalTheory.Mem.Col2.TC Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TrueColsTest
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
set_option maxHeartbeats 1600000
namespace GlobalTheory.Mem.Col2.TrueColsTest
theorem _root_.solution (h : I.Ok) (l : I.Laws) : I.Law0 l := by
  intro u a
  obtain ⟨e, h1, h2⟩ := forms_equiv B.fields.emb B.embLL (lamT (B.hcW u) 0) (I.stp u I.mu0 0) (I.stp u a 0)
    (l.lev u _).free0 (l.lev u a).free0
    ((l.fmL u I.mu0).fam 0) ((l.fmL u a).fam 0) (I.eCls0 l u a)
    fun c => congrArg (fun d : DecoSet B.fields.E (B.R.N 0) ((B.primes X).vT u) (B.primes X).vGs => d.1.Lsh)
      ((ClsZero.stepZero_classes_bijective_same_deco I h u a _).2 c)
  exact ⟨e, h1, h2⟩
end GlobalTheory.Mem.Col2.TrueColsTest
