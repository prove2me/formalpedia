-- Prove2me | solution 1 for GlobalTheory.NewPrime.LocalRing.isUnit_of_map_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:28:55.94521+00:00
-- url     : https://prove2.me/submissions/f0b3870b-bc62-4480-a85d-ccc71e0d4f51

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_78.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteLocalRingPolyDividesVarPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.NewPrime GlobalTheory.NewPrime.LocalRing
namespace GlobalTheory.NewPrime.LocalRing
theorem _root_.solution {A L : Type} [CommRing A] [Finite A] [CommRing L] [IsDomain L]
    (ψ : A →+* L) (h : ∀ x, ψ x = 0 → IsNilpotent x) {x : A} (hx : ψ x ≠ 0) : IsUnit x := by
  by_contra hu
  obtain ⟨M, hM, hxM⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  have hxM' : x ∈ M := hxM (Ideal.mem_span_singleton_self x)
  have hle : RingHom.ker ψ ≤ M := by
    intro y hy
    obtain ⟨k, hk⟩ := h y (RingHom.mem_ker.1 hy)
    exact hM.isPrime.mem_of_pow_mem k (hk ▸ M.zero_mem)
  have : Finite (A ⧸ RingHom.ker ψ) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hmax : (RingHom.ker ψ).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (A ⧸ RingHom.ker ψ))
  have hEq := hmax.eq_of_le hM.ne_top hle
  exact hx (RingHom.mem_ker.1 (hEq ▸ hxM'))
end GlobalTheory.NewPrime.LocalRing
