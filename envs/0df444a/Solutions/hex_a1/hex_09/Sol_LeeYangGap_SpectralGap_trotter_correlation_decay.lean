-- Prove2me | solution 1 for LeeYangGap.SpectralGap.trotter_correlation_decay
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:20:06.408371+00:00
-- url     : https://prove2.me/submissions/72b75d21-9adf-41e9-a85a-f6548e5606fa

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
import Theorems.hex_c5.hex_63.Thm_LeeYangGap_SpectralGap_log_partition_correlator
import Theorems.hex_51.hex_95.Thm_LeeYangGap_SpectralGap_log_combination_bound
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

theorem solution {n : ℕ} (hn : 0 < n) (B : System n) (hLY : IsLeeYang B)
    (h : ℝ) (hh : 0 < h) (β : ℝ) (hβ : 0 < β) (S : Finset (Fin n)) (hS : S.Nonempty) (M : ℕ) (hM : 2 ≤ M) (k : ℕ) (hk : 1 ≤ k) (hkM : k < M)
    (hε : stepSize β M * h ≤ 2) :
    ‖trotterConnected B h β M S k‖ ≤
      128 * cStar B β / (stepSize β M * h) *
        Real.exp (-stepSize β M * h * layerDistance M k) := by
  obtain ⟨-, h2, hsmall⟩ := log_partition_correlator hn B hLY h hh β hβ S hS M hM k hk hkM
  have hu := log_combination_bound hn B hLY h hh β hβ S M hM k hk hkM hε
  set Bd := 64 * cStar B β / (stepSize β M * h) * Real.exp (-stepSize β M * h * layerDistance M k)
    with hBd
  have heq : 128 * cStar B β / (stepSize β M * h) *
      Real.exp (-stepSize β M * h * layerDistance M k) = 2 * Bd := by rw [hBd]; ring
  rw [heq]
  by_cases hB : Bd ≤ 1
  · have := hsmall (hu.trans hB)
    linarith
  · push Not at hB
    linarith
