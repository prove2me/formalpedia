-- Prove2me | solution 1 for logDeriv_zetaF_add_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-10T02:19:53.791223+00:00
-- url     : https://prove2.me/submissions/1ee8108e-0363-413e-bdc5-b01e114835b3

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
import Theorems.hex_56.hex_e3.Thm_zetaFacts_rect_gtail_book

open Complex Metric
open scoped Real Topology
open Helfgott

abbrev C1 := zetaFacts_rect_gtail_book

theorem logDeriv_zetaF_eq_l {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv zetaF s = 1 / (s - 1) + logDeriv riemannZeta s := by
  have hev : zetaF =ᶠ[𝓝 s] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using C1.1.2.2.2.2.2 t ht
  have hd : deriv zetaF s = 1 * riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [hev.deriv_eq]
    exact (((hasDerivAt_id s).sub_const 1).mul
      (differentiableAt_riemannZeta hs).hasDerivAt).deriv
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  rw [logDeriv_apply, logDeriv_apply, hd]
  simp only [C1.1.2.2.2.2.2 s hs]
  field_simp

theorem logDeriv_sub_one_l (s : ℂ) :
    logDeriv (fun s : ℂ => s - 1) s = 1 / (s - 1) := by
  rw [logDeriv_apply]
  have hd : deriv (fun s : ℂ => s - 1) s = 1 := by
    simpa using ((hasDerivAt_id s).sub_const (1 : ℂ)).deriv
  rw [hd, one_div]

theorem solution :
    ∀ s : ℂ, s ≠ 1 → riemannZeta s ≠ 0 →
      logDeriv zetaF s = logDeriv (fun s : ℂ => s - 1) s + logDeriv riemannZeta s := by
  intro s hs hz
  rw [logDeriv_sub_one_l, logDeriv_zetaF_eq_l hs hz]
