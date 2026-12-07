-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.UnrDens.HermSp.mem_perp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:24.699127+00:00
-- url     : https://prove2.me/submissions/1d144241-e00e-4d50-8546-1fdce330a55f

import Mathlib
import Definitions.hex_00.hex_af.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_LocalDefs
import Definitions.hex_dd.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResAlgSplitTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.PfSWUS.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnrDens
variable {E : Type} [CommRing E] {τ : E →+* E}
variable {V : Type} [AddCommGroup V] [Module E V]
open GlobalTheory.CompanionTheory.UnrDens.HermSp
variable (B : HermSp E τ V)
theorem solution {w v : V} : v ∈ B.perp w ↔ B.h v w = 0 := by 
  exact Iff.rfl
