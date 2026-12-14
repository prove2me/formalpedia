-- Prove2me | solution 3 for TCS500.Atlas.TCS7167
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:04:45.445177+00:00
-- url     : https://prove2.me/submissions/dd715ef4-7d5e-4dba-aa6c-abde5c645990
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_34.hex_92.Thm_TCS7167BinaryISIS_inversion_transfer
import Theorems.hex_68.hex_c7.Thm_TCS7167BinaryISIS_candidate_fp
import Theorems.hex_ac.hex_89.Thm_TCS7167BinaryISIS_isis_hard

open Atlas500.B TCS7167BinaryISIS

theorem solution : Atlas500.B.tcs7167 := by
  refine ⟨candidate, candidate_fp, ?_⟩
  intro I hI ad _ had
  have ha : ad = fun _ => [] := funext (had rfl)
  subst ad
  intro d hd
  obtain ⟨A, hA⟩ := isis_hard I hI (d+1) (by omega)
  obtain ⟨B, hB⟩ := inversion_transfer.1 (d+1) (by omega)
  refine ⟨max 2 (max A B), fun N hN => ?_⟩
  have h := (inversion_transfer.2 I N).trans (add_le_add (hA N (by omega)) (hB N (by omega)))
  simp only [Bool.false_eq_true, false_implies, true_and]
  apply h.trans
  have hN₂ : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hN₀ : (0:ℝ) < N := by linarith
  rw [pow_succ]
  field_simp
  linarith
