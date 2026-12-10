-- Prove2me | solution 2 for logDeriv_zetaF_add_book
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:20:34.965026+00:00
-- url     : https://prove2.me/submissions/716565a3-5bda-4580-bd36-8b479a2aa4f4

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI

open Complex Metric
open scoped Real Topology
open Helfgott

theorem solution :
    ∀ s : ℂ, s ≠ 1 → riemannZeta s ≠ 0 →
      logDeriv zetaF s = logDeriv (fun s : ℂ => s - 1) s + logDeriv riemannZeta s := by
  intro s hs hz
  have hev : zetaF =ᶠ[𝓝 s] fun t => (t - 1) * riemannZeta t := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    simp [zetaF, Function.update_of_ne ht]
  have hval : zetaF s = (s - 1) * riemannZeta s := hev.eq_of_nhds
  have hd : deriv zetaF s = 1 * riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [hev.deriv_eq]
    exact (((hasDerivAt_id s).sub_const 1).mul
      (differentiableAt_riemannZeta hs).hasDerivAt).deriv
  have hd1 : deriv (fun t : ℂ => t - 1) s = 1 := by
    simpa using ((hasDerivAt_id s).sub_const (1 : ℂ)).deriv
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  rw [logDeriv_apply, logDeriv_apply, logDeriv_apply, hd, hd1, hval]
  field_simp
