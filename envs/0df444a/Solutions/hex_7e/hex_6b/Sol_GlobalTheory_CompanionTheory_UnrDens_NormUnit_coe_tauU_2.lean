-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.UnrDens.NormUnit.coe_tauU
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:00:49.49112+00:00
-- url     : https://prove2.me/submissions/0a84ab12-9723-437f-9730-3654e7a908dc

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResAlgSplitTwo
import Definitions.hex_e8.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFibreCardNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.PfSWUS.Loc GlobalTheory.CompanionTheory.UnrDens
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnrDens GlobalTheory.CompanionTheory.UnrDens.NormUnit
variable {E : Type} [CommRing E] {τ : E →+* E} {q : ℕ} {ε : ℤ}
theorem solution (b : Eˣ) : ((tauU τ b : Eˣ) : E) = τ b := by 
  rfl
