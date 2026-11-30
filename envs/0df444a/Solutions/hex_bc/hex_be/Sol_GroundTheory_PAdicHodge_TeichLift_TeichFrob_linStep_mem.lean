-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.linStep_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:28:22.4208+00:00
-- url     : https://prove2.me/submissions/ad49ac71-5da8-4e25-88b7-fa62f629d911

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_92.hex_08.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_____pow_mul_teich_d0e9b0fcf5d2
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_e7.hex_36.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___pow_mul_add_de69595147c6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution {α γ y x : Γ} {n : ℕ}
    (hx : α * F.φ x - γ * x - y ∈ Ideal.span {T.π ^ n}) {t : L}
    (ht : T.red α * T.red F.u ^ n * t ^ p ^ F.a - T.red γ * t +
      T.coeff (α * F.φ x - γ * x - y) n = 0) :
    α * F.φ (x + T.π ^ n * T.teich t) - γ * (x + T.π ^ n * T.teich t) - y ∈
      Ideal.span {T.π ^ (n + 1)} := by
  obtain ⟨z, hz⟩ := T.mem_span_pow.1 hx
  have he : T.coeff (α * F.φ x - γ * x - y) n = T.red z := by
    rw [hz]; simpa using T.coeff_π_pow_mul_add n z 0
  have hred : T.red (z + α * (F.u ^ n * T.teich (t ^ p ^ F.a)) - γ * T.teich t) = 0 := by
    rw [map_sub, map_add, map_mul, map_mul, map_mul, map_pow, T.red_teich, T.red_teich, ← he]
    linear_combination ht
  obtain ⟨z', hz'⟩ := T.red_eq_zero_iff.1 hred
  have : α * F.φ (x + T.π ^ n * T.teich t) - γ * (x + T.π ^ n * T.teich t) - y =
      T.π ^ (n + 1) * z' := by
    rw [map_add, F.φ_π_pow_mul_teich, pow_succ, mul_assoc, ← hz']
    linear_combination hz
  rw [this]; exact T.π_pow_mul_mem le_rfl _
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
