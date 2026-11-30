-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.dsum_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:04:56.902186+00:00
-- url     : https://prove2.me/submissions/b3ffccdc-b42b-4db4-8c92-76056b7aaef0

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Theorems.hex_31.hex_d5.Thm_DiscreteGroups_sglob_Stick_dsum_legendre
import Theorems.hex_de.hex_7f.Thm_DiscreteGroups_sglob_Stick_pow_mul_mod
import Theorems.hex_06.hex_3f.Thm_DiscreteGroups_sglob_Stick_geom_sum_mul_pred

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
namespace DiscreteGroups.sglob.Stick
theorem _root_.solution {p : ℕ} (hp : 2 ≤ p) {f a : ℕ} (ha : a < p ^ f - 1) :
    (p - 1) * ∑ i ∈ Finset.range f, p ^ i * a % (p ^ f - 1) = (p ^ f - 1) * dsum p a := by
  have hS : ∑ i ∈ Finset.range f, a / p ^ (f - i) = ∑ j ∈ Finset.range f, a / p ^ (j + 1) := by
    rw [← Finset.sum_range_reflect (fun j => a / p ^ (j + 1)) f]
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    congr 2
    omega
  have hT : ∑ i ∈ Finset.range f, p ^ i * a % (p ^ f - 1)
      + (p ^ f - 1) * ∑ j ∈ Finset.range f, a / p ^ (j + 1)
      = (∑ i ∈ Finset.range f, p ^ i) * a := by
    rw [← hS, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    exact pow_mul_mod hp ha (Finset.mem_range.mp hi).le
  have hL := dsum_legendre hp f a (by omega)
  have hG := geom_sum_mul_pred p f hp
  set T := ∑ i ∈ Finset.range f, p ^ i * a % (p ^ f - 1)
  set S := ∑ j ∈ Finset.range f, a / p ^ (j + 1)
  set G := ∑ i ∈ Finset.range f, p ^ i
  set M := p ^ f - 1
  set k := p - 1
  have key : k * T + M * (k * S) = M * dsum p a + M * (k * S) := by
    calc k * T + M * (k * S) = k * (T + M * S) := by ring
      _ = (k * G) * a := by rw [hT]; ring
      _ = M * (k * S + dsum p a) := by rw [hG, hL]
      _ = M * dsum p a + M * (k * S) := by ring
  exact Nat.add_right_cancel key
end DiscreteGroups.sglob.Stick
