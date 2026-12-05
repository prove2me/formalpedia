-- Prove2me | solution 1 for GlobalTheory.TorFin.WordSpan.map_one_of_isMulOn
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:09:29.040615+00:00
-- url     : https://prove2.me/submissions/77ccd36f-2b1f-4552-9c2e-3d5f1f930d04

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_4f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingAlgebraLineWords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.WordSpan
variable {n : ℕ} {G : Type} [Group G]
theorem solution {J : Matrix (Fin n) (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ → G}
    (hs : IsMulOn J s) : s 1 = 1 := by
  have h1 : IsUni J (1 : Matrix (Fin n) (Fin n) ℂ) := by simp [IsUni]
  have h := hs 1 1 h1 h1
  rw [mul_one] at h
  exact mul_left_cancel (a := s 1) (by rw [mul_one]; exact h.symm)
