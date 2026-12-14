-- Prove2me | solution 1 for BoundedPrimeGap.zhang_S2_deviation_estimate
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-14T13:26:38.531897+00:00
-- url     : https://prove2.me/submissions/4eadbb66-b3d7-4f6c-8303-c3243b138ac0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Theorems.hex_8f.hex_e6.Thm_BoundedPrimeGap_zhangTheorem2_smooth_modulus_distribution
import Theorems.hex_fd.hex_41.Thm_BoundedPrimeGap_zhang_S2_mainterm_from_error

open Filter
open BoundedPrimeGap

theorem solution {h : Fin 3500000 → ℕ} (hh : IsAdmissible h)
    (R : ℕ) (lam : (Fin 3500000 → ℕ) → ℝ)
    (C κ2 : ℝ) (hC : 0 < C) (hκ2nonneg : 0 ≤ κ2) :
    ∀ᶠ x : ℕ in atTop,
      |(∑ n ∈ Finset.Ioc x (2 * x),
      (∑ i : Fin 3500000, if (n + h i).Prime then Real.log (n + h i : ℝ) else 0) *
        (zhangW h R lam n) ^ 2) -
          (((722 : ℝ) / 181) * (3500000 : ℝ) / 3500361) * zhangMainTerm x C|
        ≤ κ2 * ((((722 : ℝ) / 181) * (3500000 : ℝ) / 3500361) * zhangMainTerm x C) := by
  exact zhang_S2_mainterm_from_error hh
    (zhangTheorem2_smooth_modulus_distribution hh) R lam C κ2 hC hκ2nonneg

