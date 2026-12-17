-- Prove2me | solution 1 for Young.Hybrid.sum_moduli_eq_shift
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:22:31.979066+00:00
-- url     : https://prove2.me/submissions/25909c10-5086-475f-af26-eaa3f6cb92bd

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_09.hex_f7.Thm_Young_Hybrid_mellin_shift_zCont
import Theorems.hex_23.hex_d7.Thm_Young_Hybrid_sum_moduli_eq_tsum
import Mathlib

/-!
# The moduli sum of `S_{≤Y}` as a `Z_{c,d}` series (blueprint, Prop. 5.3)

Fix `r_k = r` (with every prime of `r` dividing `k`), the primitive conductor `c = q'*` and the
coprimality modulus `g`. The sum over moduli `q = r q'` with `c ∣ q'` and `(q', g) = 1` of
`w(q/Q) · q'/φ(q')` is `(c/φ(c)) Σ_m zCoef_{c, kg}(m) w(m/X)` with `X = Q/(rc)`
(`sum_moduli_eq_tsum`). This is the series that `mellin_shift_zCont` evaluates.

* `kPart_mul_eq`, `kCompl_mul_eq`: `q = a b` with `a` `k`-smooth and `(b, k) = 1` has
  `r_k = a`, `q' = b`.
* `div_totient_eq_prod`: `n/φ(n) = ∏_{p ∣ n} p/(p - 1)`.
* `mul_zCoef_eq`: `(c/φ(c)) zCoef_{c,d}(m) = cm/φ(cm)` when `(m, d) = 1`.
-/

open Finset

namespace Young.Hybrid





















end Young.Hybrid



open Finset
open Young
open Young.Hybrid

open scoped Classical in
/-- **Prop 5.3 for one `(r_k, q'*, g)`**: the moduli sum is the residue term
`(c/φ(c)) w̃(1) (Q/(rc)) P(1) ν_c(1) δ_{kg}(1)` plus the integral on `Re s = ε`. -/
theorem solution (w : YWeight) {Q ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hε1 : ε < 1)
    {k r c g : ℕ} (hk : k ≠ 0) (hg : g ≠ 0) (hr0 : r ≠ 0) (hr : ∀ p, p.Prime → p ∣ r → p ∣ k)
    (hc0 : c ≠ 0) (hcd : Nat.Coprime c (k * g)) :
    ∑ q ∈ moduliW Q, (if kPart q k = r ∧ c ∣ kCompl q k ∧ Nat.Coprime (kCompl q k) g then
        (w.w (q / Q) : ℂ) * ((kCompl q k : ℂ) / ((kCompl q k).totient : ℂ)) else 0) =
      (c : ℂ) / (c.totient : ℂ) *
        (mellinW w 1 * ((Q / (r * c) : ℝ) : ℂ) * (eProd 1 * nuFac c 1 * deltaFac c (k * g) 1) +
          1 / (2 * Real.pi) * ∫ y : ℝ, mellinW w (ε + y * Complex.I) *
            ((Q / (r * c) : ℝ) : ℂ) ^ (ε + y * Complex.I) * zCont c (k * g) (ε + y * Complex.I)) := by
  rw [sum_moduli_eq_tsum w hQ hr0 hr hc0 hcd]
  congr 1
  have hX : (0 : ℝ) < Q / (r * c) := div_pos hQ (by positivity)
  exact (mellin_shift_zCont w hX hε hε1 hc0 (mul_ne_zero hk hg)).tsum_eq
