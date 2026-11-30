-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.TorsionKernelSumLemmas.len_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:14:44.269091+00:00
-- url     : https://prove2.me/submissions/173fa8dd-b8bc-481b-a7dd-604c7d67d809

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_dd.hex_91.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_TorsKerSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.TorsionKernelSumLemmas
open PowerSeries
variable {O : Type} [CommRing O]
namespace Formalism.KernelCokernelLengths.TorsionKernelSumLemmas
theorem _root_.solution [IsDomain O] (ℓ : O) (hℓ : ℓ ≠ 0) (k : ℕ) :
    Module.length O (O ⧸ Ideal.span {ℓ ^ k}) = (k : ℕ∞) * Module.length O (O ⧸ Ideal.span {ℓ}) := by
  induction k with
  | zero =>
    have hs : Subsingleton (O ⧸ Ideal.span {ℓ ^ 0}) :=
      Ideal.Quotient.subsingleton_iff.mpr (by rw [pow_zero, Ideal.span_singleton_one])
    rw [Module.length_eq_zero, Nat.cast_zero, zero_mul]
  | succ k ih =>

    have hle : Ideal.span {ℓ} ≤ Submodule.comap (LinearMap.mulLeft O (ℓ ^ k)) (Ideal.span {ℓ ^ (k + 1)}) := by
      intro x hx
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      exact Ideal.mem_span_singleton.mpr ⟨y, by ring⟩
    have hge : Ideal.span {ℓ ^ (k + 1)} ≤ Ideal.span {ℓ ^ k} :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow ℓ k.le_succ)
    have hk : ℓ ^ k ≠ 0 := pow_ne_zero k hℓ
    have hf : Function.Injective (Submodule.mapQ _ _ (LinearMap.mulLeft O (ℓ ^ k)) hle) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [LinearMap.mem_ker, Submodule.mapQ_apply, LinearMap.mulLeft_apply,
        Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hx
      rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      obtain ⟨c, hc⟩ := hx
      refine ⟨c, mul_left_cancel₀ hk ?_⟩
      rw [hc]
      ring
    have hg : Function.Surjective (Submodule.factor hge) := by
      intro y
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact ⟨Submodule.Quotient.mk a, rfl⟩
    have hex : Function.Exact (Submodule.mapQ _ _ (LinearMap.mulLeft O (ℓ ^ k)) hle) (Submodule.factor hge) := by
      intro y
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      constructor
      · intro h
        have h' : a ∈ Ideal.span {ℓ ^ k} := by
          rw [← Submodule.Quotient.mk_eq_zero]
          exact h
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h'
        exact ⟨Submodule.Quotient.mk c, by rw [Submodule.mapQ_apply, LinearMap.mulLeft_apply, hc]⟩
      · rintro ⟨x, hx⟩
        obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rw [← hx, Submodule.mapQ_apply, LinearMap.mulLeft_apply]
        show (Submodule.Quotient.mk (ℓ ^ k * c) : O ⧸ Ideal.span {ℓ ^ k}) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    rw [Module.length_eq_add_of_exact _ _ hf hg hex, ih]
    push_cast
    ring
end Formalism.KernelCokernelLengths.TorsionKernelSumLemmas
