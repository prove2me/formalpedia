-- Prove2me | solution 1 for PositivityTheory.Xgn.KernelRankAlgebraic.arith_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:40:31.77693+00:00
-- url     : https://prove2.me/submissions/a7cce001-461c-4297-9f6c-f21fc30d0ac9

import Mathlib
import Definitions.hex_2b.hex_27.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_JordanBasisNilpotent
import Definitions.hex_c9.hex_d0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankAlgebraicBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelRankAlgebraic
open scoped TensorProduct
namespace PositivityTheory.Xgn.KernelRankAlgebraic
theorem _root_.solution {E : Type} [Field E] [NumberField E] (p : ℕ) [hp : Fact p.Prime]
    (w : Ideal (𝓞 E)) [hw : w.IsMaximal] (hw0 : w ≠ ⊥) :
    ∃ θ : 𝓞 E, (∀ π ∈ w, ∃ N : ℕ, (p : 𝓞 E) ∣ (π * θ) ^ N) ∧ Ideal.Quotient.mk w θ ≠ 0 ∧
      ∀ y : 𝓞 E ⧸ w, y ≠ 0 → ∃ m : ℕ, y = Ideal.Quotient.mk w θ ^ m := by
  have hpne : (p : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hp0 : Ideal.span {(p : 𝓞 E)} ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨Q, hQ, c, hc⟩ : ∃ Q : Ideal (𝓞 E), w ⊔ Q = ⊤ ∧
      ∃ c : ℕ, Ideal.span {(p : 𝓞 E)} = w ^ c * Q := by
    classical
    obtain ⟨Q, h1, h2⟩ := Ideal.eq_prime_pow_mul_coprime hp0 w
    exact ⟨Q, h1, _, h2⟩
  letI : Field (𝓞 E ⧸ w) := Ideal.Quotient.field w
  haveI : Finite (𝓞 E ⧸ w) := Ideal.finiteQuotientOfFreeOfNeBot w hw0
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (𝓞 E ⧸ w)ˣ)
  obtain ⟨g0, hg0⟩ := Ideal.Quotient.mk_surjective (g : 𝓞 E ⧸ w)
  have h1 : (1 : 𝓞 E) ∈ w ⊔ Q := by rw [hQ]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h1
  have hz1 : Ideal.Quotient.mk w z = 1 := by
    have := congrArg (Ideal.Quotient.mk w) hyz
    rwa [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hy, zero_add, map_one] at this
  have hθ : Ideal.Quotient.mk w (g0 * z) = g := by rw [map_mul, hz1, mul_one, hg0]
  refine ⟨g0 * z, fun π hπ => ⟨c + 1, ?_⟩, ?_, fun y hy => ?_⟩
  · rw [← Ideal.mem_span_singleton, hc]
    have e : (π * (g0 * z)) ^ (c + 1) = π ^ c * ((π * g0 * (g0 * z) ^ c) * z) := by ring
    rw [e]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ c) (Q.mul_mem_left _ hz)
  · rw [hθ]; exact g.ne_zero
  · obtain ⟨m, hm⟩ := hg (Units.mk0 y hy)
    refine ⟨m, ?_⟩
    rw [hθ]
    have := congrArg Units.val hm
    simpa using this.symm
end PositivityTheory.Xgn.KernelRankAlgebraic
