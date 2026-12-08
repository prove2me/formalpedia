-- Prove2me | solution 2 for GlobalTheory.TorFin.mem_nilRad
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:44:02.355631+00:00
-- url     : https://prove2.me/submissions/ceca803b-226a-4f84-8dca-573deadef128

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open GlobalTheory GlobalTheory.TorFin
variable {n : ℕ} {G : Type} [Group G]
theorem solution {J Y : Matrix (Fin n) (Fin n) ℂ} {x : Fin n → ℂ} : Y ∈ nilRad J x ↔
    Y *ᵥ x = 0 ∧ (star x ᵥ* J) ᵥ* Y = 0 ∧ ∀ v, (star x ᵥ* J) ⬝ᵥ v = 0 → ∃ a : ℂ, Y *ᵥ v = a • x := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
