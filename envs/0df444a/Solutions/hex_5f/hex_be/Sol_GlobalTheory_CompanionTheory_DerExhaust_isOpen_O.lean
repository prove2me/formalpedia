-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DerExhaust.isOpen_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:57:48.943761+00:00
-- url     : https://prove2.me/submissions/36754d0a-50d2-4f84-8cf9-9f128cad5b9c

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_1f.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentFiniteSetCompactSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir ValuativeRel
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DerExhaust
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.DerExhaust
theorem _root_.solution : IsOpen (𝒪[k] : Set k) := Valuation.isOpen_integer
end GlobalTheory.CompanionTheory.DerExhaust
