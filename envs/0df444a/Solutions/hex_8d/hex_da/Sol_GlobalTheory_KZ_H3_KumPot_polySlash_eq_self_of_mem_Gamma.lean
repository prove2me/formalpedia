-- Prove2me | solution 1 for GlobalTheory.KZ.H3.KumPot.polySlash_eq_self_of_mem_Gamma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:07:19.417907+00:00
-- url     : https://prove2.me/submissions/a09c177c-a970-4c23-a7af-36866c093758

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoVarPolySubstMatrixBasicLaws
import Definitions.hex_73.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BinaryMonomialDegreeSubstExpansionStatement
import Definitions.hex_13.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BinaryFormCoeffOfGamma1CapGamma0InvariantStatement
import Definitions.hex_87.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCharactersInvariantCompatibleFamilyStatement
import Definitions.hex_4a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelAddZeroCongrStatement
import Definitions.hex_a3.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelPadicIntSmulStatement
import Definitions.hex_8a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPadicCocycleOfCompatiblePolyFamilyStatement
import Definitions.hex_dc.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEichlerShimuraPotentialOfHomogeneousPolyCoStatement
import Definitions.hex_87.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraPotentialSubmoduleAndBaseChangeStatement
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerPotentialRelationLinearHeckeStableStatement
import Definitions.hex_51.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKummerPotentialRelationPadic
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_36.hex_f6.Thm_GlobalTheory_KZ_SlPLaws_polySlash_congr
import Theorems.hex_28.hex_e5.Thm_P2M_GlobalTheory_KZ_SlPLaws_polySlash_one__68dd633a4f63
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3 GlobalTheory.KZ.H3.KumPot
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.H3.KumPot
theorem _root_.solution (l n : ℕ) {δ : SL(2, ℤ)} (hδ : δ ∈ CongruenceSubgroup.Gamma (l ^ n))
    (p : MvPolynomial (Fin 2) (ZMod (l ^ n))) : slP (δ : Matrix (Fin 2) (Fin 2) ℤ) p = p := by
  obtain ⟨a, b, c, e⟩ := CongruenceSubgroup.Gamma_mem.1 hδ
  rw [GlobalTheory.KZ.SlPLaws.polySlash_congr _ 1 p, GlobalTheory.KZ.SlPLaws.polySlash_one']
  intro i j
  fin_cases i <;> fin_cases j <;> simp [a, b, c, e]
end GlobalTheory.KZ.H3.KumPot
