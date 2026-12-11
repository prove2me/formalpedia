-- Prove2me | solution 1 for UniversalCommutatorClosureRicci.suN_cartan_berger_universal_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:31:08.514422+00:00
-- url     : https://prove2.me/submissions/672b29e7-5676-410e-af0f-754acb2b827e

import Definitions.hex_8f.hex_af.Def_UniversalCommutatorClosureRicci_8MPV18

open UniversalCommutatorClosureRicci

theorem solution (N lam : Int) (hN : 2 ≤ N) (hlam : 0 < lam) :
    (suNCartanBergerHom N lam (N + 2) 2 = -16 * (N - 1) * (N - 1)) ∧
    (suNCartanBergerHom N lam (N + 2) 2 < 0) ∧
    (suNCartanBergerHom N lam (N * N - 2 * N + 4) (2 * N) =
      16 * N * (N - 1) * (N + 2) * lam * (lam + N - 2)) ∧
    (0 < suNCartanBergerHom N lam (N * N - 2 * N + 4) (2 * N)) := by
  have hNm1 : 0 < (N - 1) * (N - 1) := Int.mul_pos (by omega) (by omega)
  have hfac1 : 0 < 16 * N * (N - 1) * (N + 2) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hfac2 : 0 < lam * (lam + N - 2) := Int.mul_pos hlam (by omega)
  have hprod : 0 < (16 * N * (N - 1) * (N + 2)) * (lam * (lam + N - 2)) :=
    Int.mul_pos hfac1 hfac2
  refine ⟨by unfold suNCartanBergerHom; grind, ?_, by unfold suNCartanBergerHom; grind, ?_⟩
  · have heq : suNCartanBergerHom N lam (N + 2) 2 = -16 * ((N - 1) * (N - 1)) := by
      unfold suNCartanBergerHom; grind
    omega
  · have heq : suNCartanBergerHom N lam (N * N - 2 * N + 4) (2 * N) =
        (16 * N * (N - 1) * (N + 2)) * (lam * (lam + N - 2)) := by
      unfold suNCartanBergerHom; grind
    omega
