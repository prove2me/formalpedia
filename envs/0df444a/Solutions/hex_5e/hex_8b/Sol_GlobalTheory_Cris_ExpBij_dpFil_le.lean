-- Prove2me | solution 1 for GlobalTheory.Cris.ExpBij.dpFil_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:48:45.048515+00:00
-- url     : https://prove2.me/submissions/429a1c0e-0dcb-4251-84bf-e864d1d10bc2

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.ExpBij
variable {B : Type} [CommRing B] {J : Ideal B}
variable (δ : DividedPowers J)
set_option autoImplicit false
open DividedPowers
variable {B : Type} [CommRing B] {J : Ideal B}
variable (δ : DividedPowers J)
namespace GlobalTheory.Cris.ExpBij
namespace _root_.GlobalTheory.Cris.ExpBij
theorem _root_.solution {m : ℕ} (hm : 1 ≤ m) : _root_.GlobalTheory.Cris.ExpBij.dpFil δ m ≤ J := by
  refine Ideal.span_le.2 ?_
  rintro x ⟨l, hl, hs, rfl⟩
  have hex : ∃ p ∈ l, p.1 ≠ 0 := by
    by_contra h
    push_neg at h
    have hzero : (l.map Prod.fst).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact h p hp
    omega
  obtain ⟨p, hp, hp0⟩ := hex
  obtain ⟨c, hc⟩ := List.dvd_prod (List.mem_map.2 ⟨p, hp, rfl⟩ :
    δ.dpow p.1 p.2 ∈ l.map fun p ↦ δ.dpow p.1 p.2)
  rw [SetLike.mem_coe, hc]
  exact J.mul_mem_right _ (δ.dpow_mem hp0 (hl p hp))
end _root_.GlobalTheory.Cris.ExpBij
end GlobalTheory.Cris.ExpBij
