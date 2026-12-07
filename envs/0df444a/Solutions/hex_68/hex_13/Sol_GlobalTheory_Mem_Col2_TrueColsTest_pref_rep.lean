-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TrueColsTest.pref_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:50:23.260421+00:00
-- url     : https://prove2.me/submissions/80aaa717-104a-41b3-a425-82045111dc04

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
import Theorems.hex_05.hex_f0.Thm_GlobalTheory_Mem_Col2_TrueColsTest_exists_pref
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_d0.hex_f2.Thm_GlobalTheory_Mem_Col2_pref_prefRep
import Theorems.hex_31.hex_f4.Thm_GlobalTheory_PadicFourierLattice_exists_rep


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
namespace GlobalTheory.Mem.Col2.TrueColsTest
theorem _root_.solution (u : B.Word) (a : I.ι) (j : ℕ) (hj : j ≠ B.R.m) (c : (I.stp u a j).Cl) : I.pref u a j c.1 ((I.stp u a j).rep c) := by
  obtain ⟨b, c⟩ := c
  obtain ⟨q, rfl⟩ := Quotient.exists_rep c
  obtain ⟨g, hg⟩ := exists_pref u a j hj b q
  have hp := @pref_prefRep _ _ _ ((I.stp0 u a j).actD b) (I.pref u a j b) _ hg
  have e : (I.stp0 u a j).rp b = (I.stp0 u a j).rp b → Quotient.mk (@MulAction.orbitRel _ _ _ ((I.stp0 u a j).actD b))
      ((I.stp0 u a j).act b g q) = Quotient.mk _ q := fun _ => Quotient.sound ⟨g, rfl⟩
  rw [e rfl] at hp
  exact hp
end GlobalTheory.Mem.Col2.TrueColsTest
