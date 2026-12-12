-- Prove2me | solution 1 for HarmonicFrameUncertainty.finSum_natAbs_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:45:38.505888+00:00
-- url     : https://prove2.me/submissions/16c8b001-0981-4495-b831-7306ed3f1e9e

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution :
    ∀ (n : Nat) (f : Fin n -> Int),
      (finSum n f).natAbs ≤ finSumNat n (fun i => (f i).natAbs)
  | 0, _ => Nat.le_refl 0
  | n + 1, f => by
    simp only [finSum, finSumNat]
    have ih := solution n (fun i => f i.castSucc)
    have htri := Int.natAbs_add_le (finSum n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)
    omega
