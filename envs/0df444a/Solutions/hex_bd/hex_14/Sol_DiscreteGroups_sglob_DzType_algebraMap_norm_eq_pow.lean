-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.algebraMap_norm_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:51:46.938837+00:00
-- url     : https://prove2.me/submissions/dcf4f9f0-7873-4e6d-942a-f34ef9f582ee

import Mathlib
import Definitions.hex_9b.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {g n : ℕ} [Fact g.Prime] {K : Type} [Field K] [Algebra (ZMod g) K]
    (hK : Nat.card K = g ^ n) (x : K) :
    algebraMap (ZMod g) K (Algebra.norm (ZMod g) x) = x ^ ((g ^ n - 1) / (g - 1)) := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; exact pow_ne_zero _ (Fact.out : g.Prime).ne_zero)
  rw [FiniteField.algebraMap_norm_eq_pow, hK, Nat.card_zmod]
end DiscreteGroups.sglob.DzType
