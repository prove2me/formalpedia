-- Prove2me | solution 1 for GlobalTheory.EdgeAlg.zcong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:26:57.228137+00:00
-- url     : https://prove2.me/submissions/6c599bae-82f5-46d8-a13a-db9de174c5f2

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_12.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricLevelH1CoboundaryStatement
import Definitions.hex_4e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeClassCupProductGeometric
import Theorems.hex_ed.hex_51.Thm_GlobalTheory_K5_Basic_isInt_intCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EdgeAlg
open GlobalTheory.K5.Basic
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.EdgeAlg
theorem _root_.solution (n : ℕ) (A B : ℤ) (h : (A : ZMod (p ^ n)) = B) : Cong p n (A : Ω) (B : Ω) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨((-k : ℤ) : Ω), isInt_intCast _, ?_⟩
  have := congrArg (Int.cast : ℤ → Ω) hk
  push_cast at this ⊢
  linear_combination -this
end GlobalTheory.EdgeAlg
