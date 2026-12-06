-- Prove2me | solution 1 for GlobalTheory.SqTop.refl_of_functionalEquation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:07:24.302452+00:00
-- url     : https://prove2.me/submissions/660a3dc8-17f5-4eea-8b4b-9943900c3a57

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxRealStatement
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_24.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulPowIntegral
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_bb.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateLocalEpsilonFactorMulTameCharStatement
import Definitions.hex_e5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEpsilonFactorTameFiniteOrderTwistStatement
import Definitions.hex_72.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinprodNuValuesTwistOnlyRamifiedEqOneStatement
import Definitions.hex_32.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistAndNuRamifiedPlaceDegreeOneExponentTwoStatement
import Definitions.hex_66.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistOnlyRamifiedPlacePrimeResidueDvdNormStatement
import Definitions.hex_d3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReflectionOfFunctionalEquation
import Theorems.hex_86.hex_61.Thm_GlobalTheory_SqTop_refl_square
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HeckeEps
open GlobalTheory GlobalTheory.SqTop
open Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.ReflVal
open Formalism.L2.Host (unif atFin)
namespace GlobalTheory.SqTop
theorem _root_.solution : GlobalTheory.Published.HeckeTateFunctionalEquation → FieldDat → LNe → Refl := by
  intro hFE hFD _
  obtain ⟨CF0, h⟩ := hFD
  refine ⟨CF0, fun ε CF hCF => ?_⟩
  obtain ⟨C0, x₀, h'⟩ := h ε CF hCF
  refine ⟨C0, x₀, fun C hC D large₂ he hx hR T Lc μ₀ hL G => ?_⟩
  obtain ⟨hCM, -, hFd, hb, -⟩ := h' C hC D large₂ he hx hR T Lc μ₀ hL G
  obtain ⟨-, -, -, -, -, -, hφ, -⟩ := hFd
  intro W S hN i j t Λ Λ₀ hΛ hΛ₀ s hs1 hs0
  exact refl_square hFE hφ hL G hb hN.chars hN.roots i j t hΛ hΛ₀ s hs1 hs0
end GlobalTheory.SqTop
