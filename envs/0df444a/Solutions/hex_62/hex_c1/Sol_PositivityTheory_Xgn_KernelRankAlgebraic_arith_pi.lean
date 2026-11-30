-- Prove2me | solution 1 for PositivityTheory.Xgn.KernelRankAlgebraic.arith_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:46:34.46306+00:00
-- url     : https://prove2.me/submissions/fdd904e4-a184-48ad-907b-40733644b68d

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
    (w : Ideal (𝓞 E)) (hw0 : w ≠ ⊥) :
    ∃ π : 𝓞 E, π ≠ 0 ∧ π ∈ w ∧ ∀ f, Nat.card (𝓞 E ⧸ w) = p ^ f →
      padicValNat p (Algebra.norm ℤ π).natAbs = f := by
  have hpne : (p : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hp0 : Ideal.span {(p : 𝓞 E)} ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨π, hπ⟩ := IsDedekindDomain.exists_sup_span_eq
    (I := w * Ideal.span {(p : 𝓞 E)}) (J := w) (by rw [mul_comm]; exact Ideal.mul_le_right) (mul_ne_zero hw0 hp0)
  have hle : Ideal.span {π} ≤ w := le_sup_right.trans hπ.le
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 hle
  have hcop : Ideal.span {(p : 𝓞 E)} ⊔ I = ⊤ := by
    rw [hI, ← Ideal.mul_sup] at hπ
    apply mul_left_cancel₀ hw0
    rw [hπ, Ideal.mul_top]
  have h1 : (1 : 𝓞 E) ∈ Ideal.span {(p : 𝓞 E)} ⊔ I := by rw [hcop]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h1
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  have hnd : ¬ p ∣ Ideal.absNorm I := by
    intro hd
    by_cases hI0 : I = ⊥
    · rw [hI0, Ideal.mem_bot] at hz
      rw [hz, add_zero] at hyz
      have := congrArg (Algebra.norm ℤ) hyz
      rw [map_mul, map_one] at this
      have hu : IsUnit (Algebra.norm ℤ (p : 𝓞 E)) :=
        isUnit_of_dvd_one ⟨Algebra.norm ℤ a, by rw [mul_comm]; exact this.symm⟩
      have e : (p : 𝓞 E) = algebraMap ℤ (𝓞 E) (p : ℤ) := by simp
      rw [e, Algebra.norm_algebraMap, isUnit_pow_iff Module.finrank_pos.ne', Int.isUnit_iff_natAbs_eq,
        Int.natAbs_natCast] at hu
      exact hp.out.one_lt.ne' hu
    haveI : Finite (𝓞 E ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hI0
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 E ⧸ I) p hd
    have h2 : p • x = 0 := by rw [← hx]; exact addOrderOf_nsmul_eq_zero x
    have h3 : Ideal.Quotient.mk I a * (p : 𝓞 E ⧸ I) = 1 := by
      have := congrArg (Ideal.Quotient.mk I) hyz
      rwa [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hz, add_zero, map_mul, map_natCast,
        map_one] at this
    have h4 : x = 0 := by
      rw [nsmul_eq_mul] at h2
      rw [← one_mul x, ← h3, mul_assoc, h2, mul_zero]
    rw [h4, addOrderOf_zero] at hx
    exact hp.out.one_lt.ne hx
  have hN0 : Ideal.absNorm I ≠ 0 := by
    intro h; exact hnd (h ▸ dvd_zero p)
  have hI0 : I ≠ ⊥ := by
    intro h; exact hN0 (Ideal.absNorm_eq_zero_iff.2 h)
  refine ⟨π, ?_, hle (Ideal.mem_span_singleton_self π), fun f hf => ?_⟩
  · intro h
    rw [h, Ideal.span_singleton_zero] at hI
    exact mul_ne_zero hw0 hI0 hI.symm
  · rw [← Ideal.absNorm_span_singleton, hI, map_mul, Ideal.absNorm_apply w,
      Submodule.cardQuot_apply, hf, padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) hN0,
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hnd, add_zero]
end PositivityTheory.Xgn.KernelRankAlgebraic
