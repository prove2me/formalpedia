-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.biased_krawtchouk_pascal_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:03:00.203193+00:00
-- url     : https://prove2.me/submissions/667f2407-4f19-4427-9341-5206db2fc221

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_19.hex_0d.Thm_Airr_8DCR4W_DerandSunflowerSharp_biased_krawtchouk_pascal_gap

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (a b n k : Nat) :
    biasedSum a b (n + 1) (k + 1) =
      (a + b) * biasedSum a b n k + binom n (k + 1) * a ^ (k + 1) := by
  change b * biasedSum a b (n + 1) k + binom (n + 1) (k + 1) * a ^ (k + 1) = _
  have hpas : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
  rw [hpas, Nat.add_mul, ← Nat.add_assoc, ← biased_krawtchouk_pascal_gap a b n k]
