-- Prove2me | solution 1 for OffPlatformThreats.Leakage.a9_i_upper_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:20.459771+00:00
-- url     : https://prove2.me/submissions/963bb81f-2f89-4680-9b06-78f63268ba24

import Mathlib
import Definitions.hex_11.hex_1e.Def_OffPlatformThreats_Leakage_Market
import Definitions.hex_af.hex_73.Def_OffPlatformThreats_Leakage_g2
import Definitions.hex_8e.hex_15.Def_OffPlatformThreats_Leakage_bLeak

open OffPlatformThreats.Leakage

theorem solution (m : Market) (hc : 0 < m.c) (hphi : 0 < m.phi) (hmu : 0 < m.mu)
    (hK : 0 ≤ m.K) (hRo : 0 ≤ m.Ro) (hRov : m.Ro ≤ m.v) :
    (m.K < g2 m 1 (m.v - m.Ro) ↔ m.Ro < bLeak m) ∧
    (g2 m 1 (m.v - m.Ro) = m.K ↔ m.Ro = bLeak m) := by
  let d := m.c * m.phi
  let q := Real.sqrt (m.K / (d * m.mu))
  have hd : 0 < d := mul_pos hc hphi
  have hD := mul_pos hd hmu
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have h1q : 0 ≤ 1 + q := add_nonneg zero_le_one hq
  have hx : 1 ≤ 1 + (m.v - m.Ro) / d :=
    le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hRov) hd.le)
  have ht := sub_nonneg.mpr (Real.one_le_sqrt.mpr hx)
  have hk : m.K = d * m.mu * q ^ 2 := by
    unfold q
    rw [Real.sq_sqrt (div_nonneg hK hD.le), mul_div_cancel₀ _ hD.ne']
  have hg : g2 m 1 (m.v - m.Ro) =
      d * m.mu * (Real.sqrt (1 + (m.v - m.Ro) / d) - 1) ^ 2 := by
    rw [g2, div_one, one_mul, mul_right_comm m.c m.mu m.phi]
  have hb : bLeak m = m.v + d * (1 - (1 + q) ^ 2) := rfl
  rw [hg, hb, hk]
  constructor
  · rw [mul_lt_mul_iff_right₀ hD, sq_lt_sq₀ hq ht, lt_sub_iff_add_lt',
      Real.lt_sqrt h1q, ← sub_lt_iff_lt_add', lt_div_iff₀' hd]
    constructor <;> intro h <;> linarith only [h]
  · rw [mul_right_inj' hD.ne', sq_eq_sq₀ ht hq, sub_eq_iff_eq_add',
      Real.sqrt_eq_iff_eq_sq (zero_le_one.trans hx) h1q, eq_comm,
      ← sub_eq_iff_eq_add', eq_div_iff hd.ne']
    constructor <;> intro h <;> linarith only [h]
