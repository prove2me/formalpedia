-- Prove2me | solution 1 for CongestionPoA.AsymMax.theorem5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T06:03:08.245837+00:00
-- url     : https://prove2.me/submissions/4fe89a05-4571-4cc4-aa08-f3e5e297d11e

import Definitions.hex_ee.hex_e1.Def_CongestionPoA_AsymMax_Model
import Theorems.hex_18.hex_52.Thm_CongestionPoA_AsymMax_max_poa_theta_sqrt

set_option autoImplicit false
namespace CongestionPoA.AsymMax

/-- Christodoulou and Koutsoupias, STOC 2005, Theorem 5 and proof, PDF p. 4.
Formalization Note: `Fin N` has at least one player; the bound is the explicit coefficient
in the proof. It holds for affine nonnegative latencies and every feasible comparison
profile. Pure Nash uses costs, corresponding to negative payoffs in `AGT.IsPureNash`. -/
theorem _root_.solution (N : ℕ) (hN : 1 ≤ N) :
    letI : Nonempty (Fin N) := ⟨⟨0, Nat.zero_lt_of_lt hN⟩⟩
    ∀ (E : Type) [Fintype E] [DecidableEq E]
      (G : CongestionGame (Fin N) E) (A P : Fin N → Finset E),
      IsLinear G → IsPureNash G A → IsProfile G P →
        maxCost G A ≤ (1 + Real.sqrt ((5 / 2 : ℝ) * N)) * maxCost G P := by
  first
  | exact ((CongestionPoA.AsymMax.max_poa_theta_sqrt).1 N hN)
  | (intros; exact ((CongestionPoA.AsymMax.max_poa_theta_sqrt).1 N hN))
  | (apply CongestionPoA.AsymMax.max_poa_theta_sqrt <;> first | assumption | infer_instance)

end CongestionPoA.AsymMax
