-- Prove2me | solution 1 for GroundTheory.ProfCoh.CyclotomicLayer.pow_dvd_addOrderOf_toZModPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:31.691763+00:00
-- url     : https://prove2.me/submissions/a7373a81-77c9-4e28-8ba5-716d30086d55

import Mathlib
import Definitions.hex_56.hex_35.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Layers
import Definitions.hex_78.hex_85.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Decomposition
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_f9.hex_f0.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
  FiniteSubfield IsDedekindDomain
open scoped GroundTheory.LocalField.Abstract Pointwise GroundTheory.Global.SemiLocal
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer
namespace GroundTheory.ProfCoh.CyclotomicLayer
theorem _root_.solution {q : ℕ} [hq : Fact q.Prime] {n e a : ℕ} (hna : n + e ≤ a)
    {x : ℤ_[q]} (hx : PadicInt.toZModPow n x ≠ 0) :
    q ^ e ∣ addOrderOf (PadicInt.toZModPow a x) := by
  have hdvd : addOrderOf (PadicInt.toZModPow a x) ∣ q ^ a := by
    have := addOrderOf_dvd_natCard (PadicInt.toZModPow a x)
    rwa [Nat.card_zmod] at this
  obtain ⟨i, -, hieq⟩ := (Nat.dvd_prime_pow hq.out).1 hdvd
  rw [hieq]
  refine Nat.pow_dvd_pow q (not_lt.1 fun hie => hx ?_)
  have h0 : (q ^ (a - n)) • PadicInt.toZModPow a x = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.1 (hieq ▸ Nat.pow_dvd_pow q (by omega))
  have h1 : PadicInt.toZModPow a ((q : ℤ_[q]) ^ (a - n) * x) = 0 := by
    rw [nsmul_eq_mul, Nat.cast_pow] at h0
    rw [map_mul, map_pow, map_natCast]
    exact h0
  have h2 : (q : ℤ_[q]) ^ a ∣ (q : ℤ_[q]) ^ (a - n) * x := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    exact h1
  have hsplit : (q : ℤ_[q]) ^ a = (q : ℤ_[q]) ^ (a - n) * (q : ℤ_[q]) ^ n := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit] at h2
  have h3 : (q : ℤ_[q]) ^ n ∣ x :=
    (mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hq.out.ne_zero))).1 h2
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact h3
end GroundTheory.ProfCoh.CyclotomicLayer
