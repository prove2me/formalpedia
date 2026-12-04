-- Prove2me | solution 1 for GlobalTheory.T.inducedFunction_parabolic_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:48:42.243155+00:00
-- url     : https://prove2.me/submissions/02a41578-58b3-487c-9a7f-baa21f8df120

import Mathlib
import Definitions.hex_28.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionParabolicEquivariant
import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_fc.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionParabolicEquivariantStatement
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_31.hex_77.Thm_GlobalTheory_CompanionTheory_ModelS_FMul_fRaw_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → ∀ lev : Fin n → ℕ, IsLev lam lev → ∀ p ∈ GlobalTheory.CompanionTheory.ModelS.Pb lev, ∀ g ∈ GLs n, GlobalTheory.CompanionTheory.ModelS.fRaw lam lev (p * g) = GlobalTheory.CompanionTheory.ModelS.fRaw lam lev p * GlobalTheory.CompanionTheory.ModelS.fRaw lam lev g := by
  first | exact @GlobalTheory.CompanionTheory.ModelS.FMul.fRaw_mul | exact GlobalTheory.CompanionTheory.ModelS.FMul.fRaw_mul | (intros; apply GlobalTheory.CompanionTheory.ModelS.FMul.fRaw_mul <;> assumption)
end _root_.GlobalTheory.T
