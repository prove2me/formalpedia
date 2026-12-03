-- Prove2me | solution 1 for MarketplaceLeakage.Communication.seller_prefers_high_price_iff
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:02:03.462382+00:00
-- url     : https://prove2.me/submissions/e0c4b079-1034-4f2d-8023-dd830e6a2617

import Definitions.hex_e2.hex_9e.Def_MarketplaceLeakage_Communication_highPriceThreshold
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MarketplaceLeakage.Communication

theorem solution {q v c η f : ℝ} (hη1 : η < 1) :
    (1 - η + η * q) * (q * v - c - f) < η * q * (v - c - f) ↔
      highPriceThreshold q v c η < f := by
  unfold highPriceThreshold
  rw [sub_lt_iff_lt_add, div_lt_iff₀ (sub_pos.mpr hη1)]
  constructor <;> intro h <;> nlinarith only [h]
