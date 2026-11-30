-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.length_hom_residue_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:55:09.169646+00:00
-- url     : https://prove2.me/submissions/4a458ad4-1f85-4be5-a777-d7e75e84afdb

import Mathlib
import Definitions.hex_34.hex_07.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_CardOfIsFiniteLength

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2
open IsLocalRing
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
namespace Formalism.MainNotions.V.Pf.V2
theorem _root_.solution (p : O) (hp : maximalIdeal O = Ideal.span {p}) (hp0 : p ≠ 0) (k : ℕ) :
    Module.length O ((O ⧸ maximalIdeal O) →ₗ[O] (O ⧸ Ideal.span {p ^ k})) ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hs : Subsingleton (O ⧸ Ideal.span {p ^ 0}) := by
      rw [pow_zero, Ideal.span_singleton_one]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    have : Subsingleton ((O ⧸ maximalIdeal O) →ₗ[O] (O ⧸ Ideal.span {p ^ 0})) :=
      ⟨fun f g => LinearMap.ext fun x => Subsingleton.elim _ _⟩
    rw [Module.length_eq_zero]
    exact bot_le
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩

    let t : O ⧸ Ideal.span {p ^ (j + 1)} := Ideal.Quotient.mk _ (p ^ j)
    have ht : ∀ c ∈ maximalIdeal O, c • t = 0 := by
      intro c hc
      rw [hp, Ideal.mem_span_singleton] at hc
      obtain ⟨d, rfl⟩ := hc
      show (p * d) • (Ideal.Quotient.mk _ (p ^ j)) = 0
      rw [Algebra.smul_def]
      show Ideal.Quotient.mk _ (p * d) * Ideal.Quotient.mk _ (p ^ j) = 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨d, by ring⟩
    let φ : (O ⧸ maximalIdeal O) →ₗ[O] (O ⧸ Ideal.span {p ^ (j + 1)}) :=
      Submodule.liftQ _ (LinearMap.toSpanSingleton O _ t) (by
        intro c hc
        simpa [LinearMap.mem_ker] using ht c hc)
    let ev : ((O ⧸ maximalIdeal O) →ₗ[O] (O ⧸ Ideal.span {p ^ (j + 1)})) →ₗ[O]
        (O ⧸ Ideal.span {p ^ (j + 1)}) := LinearMap.applyₗ (1 : O ⧸ maximalIdeal O)
    have hev : Function.Injective ev := by
      intro f g hfg
      ext
      simpa [ev] using hfg
    have hran : ∀ f, ev f ∈ LinearMap.range φ := by
      intro f
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (ev f)
      have h0 : p • ev f = 0 := by
        show p • f 1 = 0
        rw [← map_smul]
        have : p • (1 : O ⧸ maximalIdeal O) = 0 := by
          rw [Algebra.smul_def, mul_one]
          show Ideal.Quotient.mk _ p = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, hp]
          exact Ideal.mem_span_singleton_self p
        rw [this, map_zero]
      rw [← hy, Algebra.smul_def] at h0
      have h1 : Ideal.Quotient.mk (Ideal.span {p ^ (j + 1)}) (p * y) = 0 := by
        rw [map_mul]; exact h0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
      obtain ⟨d, hd⟩ := h1
      have h2 : y = p ^ j * d := by
        apply mul_left_cancel₀ hp0
        rw [hd]; ring
      refine ⟨Ideal.Quotient.mk _ d, ?_⟩
      rw [← hy, h2]
      show d • t = _
      rw [Algebra.smul_def]
      show Ideal.Quotient.mk _ d * Ideal.Quotient.mk _ (p ^ j) = _
      rw [← map_mul, mul_comm]
    have h1 : Module.length O ((O ⧸ maximalIdeal O) →ₗ[O] (O ⧸ Ideal.span {p ^ (j + 1)})) ≤
        Module.length O (LinearMap.range φ) :=
      Module.length_le_of_injective (ev.codRestrict _ hran) (by
        intro f g hfg
        exact hev (congrArg Subtype.val hfg))
    have h2 : Module.length O (LinearMap.range φ) ≤ Module.length O (O ⧸ maximalIdeal O) :=
      Module.length_le_of_surjective φ.rangeRestrict φ.surjective_rangeRestrict
    have h3 : Module.length O (O ⧸ maximalIdeal O) = 1 := by
      have : IsSimpleModule O (O ⧸ maximalIdeal O) :=
        isSimpleModule_iff_quot_maximal.mpr ⟨_, inferInstance, ⟨LinearEquiv.refl _ _⟩⟩
      exact Module.length_eq_one _ _
    exact h1.trans (h2.trans h3.le)
end Formalism.MainNotions.V.Pf.V2
