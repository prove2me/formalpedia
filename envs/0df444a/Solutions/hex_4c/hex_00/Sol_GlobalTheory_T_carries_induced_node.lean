-- Prove2me | solution 1 for GlobalTheory.T.carries_induced_node
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:37:01.927558+00:00
-- url     : https://prove2.me/submissions/1cce2d54-f447-46a8-9537-eae21f5a0bcc

import Mathlib
import Definitions.hex_b6.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesInducedNode
import Definitions.hex_b4.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NodeFunctionLeviDecompositionStatement
import Definitions.hex_29.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatNodeFunctionStatement
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_6c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesInducedNodeStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_CompanionTheory_LimV_NodeCarry_carries_nodeFn
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ} (e₁ : GA E r → ℂ) (e₂ : GA E s → ℂ) (U₁ U₁' : Submodule ℂ (Sm E r)) (U₂ U₂' : Submodule ℂ (Sm E s)), FlatFn e₁ → FlatFn e₂ → FinStable U₁ → FinStable U₁' → FinStable U₂ → FinStable U₂' → Carries e₁ U₁ U₁' → Carries e₂ U₂ U₂' → Carries (nodeFn e₁ e₂) (indSpan U₁ U₂) (indSpan U₁' U₂') := by
  first | exact @GlobalTheory.CompanionTheory.LimV.NodeCarry.carries_nodeFn | exact GlobalTheory.CompanionTheory.LimV.NodeCarry.carries_nodeFn | (intros; apply GlobalTheory.CompanionTheory.LimV.NodeCarry.carries_nodeFn <;> assumption)
end _root_.GlobalTheory.T
