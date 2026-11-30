-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFp.eq_zero_of_eq_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:07:43.580896+00:00
-- url     : https://prove2.me/submissions/520d1b0c-f02a-4b75-80c5-da8a3bb76003

import Mathlib
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
import Definitions.hex_ea.hex_7e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpSupp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {k : Type} [Field k]
namespace DiscreteGroups.sglob.DzFp
theorem _root_.solution {ψ : AddChar k Circle} {s : k} (hs : ψ s ≠ 1) {z : ℂ}
    (h : z = (((ψ s)⁻¹ : Circle) : ℂ) * z) : z = 0 := by
  have hc : ((ψ s)⁻¹ : Circle) ≠ 1 := by rwa [ne_eq, inv_eq_one]
  have hc' : (((ψ s)⁻¹ : Circle) : ℂ) ≠ 1 := fun h' => hc (Circle.ext (by rw [h', Circle.coe_one]))
  have h0 : ((((ψ s)⁻¹ : Circle) : ℂ) - 1) * z = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hc')
end DiscreteGroups.sglob.DzFp
