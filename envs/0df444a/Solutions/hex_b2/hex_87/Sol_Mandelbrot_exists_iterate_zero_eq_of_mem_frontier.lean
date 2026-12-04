-- Prove2me | solution 1 for Mandelbrot.exists_iterate_zero_eq_of_mem_frontier
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @LG
-- created : 2026-12-04T21:21:16.940084+00:00
-- url     : https://prove2.me/submissions/8a2132db-623f-4b57-ad43-9019fe99f0f2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_8f.hex_17.Def_mandelbrot_sets
import Theorems.hex_21.hex_81.Thm_Mandelbrot_exists_analytic_sqrt_of_isSimplyConnected
import Theorems.hex_07.hex_97.Thm_Mandelbrot_exists_iterated_preimage_family
import Theorems.hex_fd.hex_2e.Thm_Mandelbrot_mandelbrotSet_mem_nhds_of_forall_iterate_ne

open Topology Set Function Filter Bornology Metric MeasureTheory Mandelbrot

theorem solution (c₀ : ℂ) (hc₀ : c₀ ∈ frontier mandelbrotSet) (a : ℂ → ℂ)
    (ha : AnalyticAt ℂ a c₀) (V : Set ℂ) (hV : V ∈ 𝓝 c₀) :
    ∃ c ∈ V, ∃ N : ℕ, (fun z ↦ z ^ 2 + c)^[N] 0 = a c := by
  by_contra hcon
  push_neg at hcon
  exact Set.disjoint_left.mp disjoint_interior_frontier
    (mem_interior.mpr (mem_nhds_iff.mp
      (mandelbrotSet_mem_nhds_of_forall_iterate_ne c₀ a ha V hV hcon))) hc₀
