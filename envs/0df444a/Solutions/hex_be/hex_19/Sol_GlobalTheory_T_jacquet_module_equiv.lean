-- Prove2me | solution 1 for GlobalTheory.T.jacquet_module_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:51:20.536203+00:00
-- url     : https://prove2.me/submissions/3b9f8fda-4b36-470d-9504-c2411e348920

import Mathlib
import Definitions.hex_3a.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleEquiv
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_a6.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleEquivStatement
import Theorems.hex_27.hex_8c.Thm_GlobalTheory_CompanionTheory_JacquetEquiv_nonempty_jacquetRep_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory.SmGL
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (γ : Fin n → ℕ) {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (π : Representation ℂ (GL (Fin n) F) V) (π' : Representation ℂ (GL (Fin n) F) V'), π.Equiv π' → Nonempty ((jacquetRep F n γ π).Equiv (jacquetRep F n γ π')) := by
  first | exact @GlobalTheory.CompanionTheory.JacquetEquiv.nonempty_jacquetRep_equiv | exact GlobalTheory.CompanionTheory.JacquetEquiv.nonempty_jacquetRep_equiv | (intros; apply GlobalTheory.CompanionTheory.JacquetEquiv.nonempty_jacquetRep_equiv <;> assumption)
end _root_.GlobalTheory.T
