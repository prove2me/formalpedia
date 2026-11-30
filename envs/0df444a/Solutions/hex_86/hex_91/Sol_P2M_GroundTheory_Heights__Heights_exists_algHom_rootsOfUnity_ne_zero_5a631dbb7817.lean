-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_exists_algHom_rootsOfUnity_ne_zero_5a631dbb7817
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:44:21.033592+00:00
-- url     : https://prove2.me/submissions/e94c7c82-92d3-4b4c-a50e-d2eba6a3a0ff

import Mathlib
import Definitions.hex_19.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseLift
import Theorems.hex_75.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_exists_rootsOfUnity_eval_ne_zero_46ef9d823245

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {B : Type*} [CommRing B] [IsDomain B] [Algebra ℚ B]
    {s : ℕ} (g0 : MvPolynomial (Fin s) ℚ →ₐ[ℚ] B) (hinj : Function.Injective g0)
    (hint : g0.IsIntegral) {g : B} (hg : g ≠ 0) :
    ∃ ψ : B →ₐ[ℚ] AlgebraicClosure ℚ, ψ g ≠ 0 ∧
      ∀ j, ∃ N : ℕ, 0 < N ∧ ψ (g0 (MvPolynomial.X j)) ^ N = 1 := by
  classical
  let : Algebra (MvPolynomial (Fin s) ℚ) B := g0.toRingHom.toAlgebra
  have hmap : ∀ a, algebraMap (MvPolynomial (Fin s) ℚ) B a = g0 a := fun _ ↦ rfl
  have hInt : Algebra.IsIntegral (MvPolynomial (Fin s) ℚ) B := ⟨hint⟩

  have hI : (Ideal.span {g}).comap (algebraMap (MvPolynomial (Fin s) ℚ) B) ≠ ⊥ :=
    Ideal.comap_ne_bot_of_integral_mem hg (Ideal.mem_span_singleton_self g)
      (Algebra.IsIntegral.isIntegral g)
  obtain ⟨c, hcI, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (Ideal.mem_comap.mp hcI)

  obtain ⟨N, y, hNpos, hy, hcy⟩ := exists_rootsOfUnity_eval_ne_zero hc0
  set ev : MvPolynomial (Fin s) ℚ →+* AlgebraicClosure ℚ := (aeval y).toRingHom with hev
  have : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
  have hker : RingHom.ker (algebraMap (MvPolynomial (Fin s) ℚ) B) ≤ RingHom.ker ev := by
    intro a ha
    rw [RingHom.mem_ker, hmap] at ha
    have : a = 0 := hinj (ha.trans (map_zero g0).symm)
    rw [this]
    exact (RingHom.ker ev).zero_mem
  obtain ⟨Q, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (RingHom.ker ev) hker
  have := hQ
  set p := Q.comap (algebraMap (MvPolynomial (Fin s) ℚ) B) with hp
  have : p.IsPrime := Ideal.comap_isPrime _ Q

  have hvan : ∀ a ∈ p, ev a = 0 := fun a ha ↦ by
    rw [hQc] at ha
    exact RingHom.mem_ker.mp ha
  let evq : MvPolynomial (Fin s) ℚ ⧸ p →+* AlgebraicClosure ℚ := Ideal.Quotient.lift p ev hvan
  have hevq : Function.Injective evq :=
    RingHom.lift_injective_of_ker_le_ideal p hvan (by rw [hQc])
  let : Algebra (MvPolynomial (Fin s) ℚ ⧸ p) (AlgebraicClosure ℚ) := evq.toAlgebra
  have : Module.IsTorsionFree (MvPolynomial (Fin s) ℚ ⧸ p) (AlgebraicClosure ℚ) :=
    (Module.isTorsionFree_iff_algebraMap_injective).mpr hevq
  have : Module.IsTorsionFree (MvPolynomial (Fin s) ℚ ⧸ p) (B ⧸ Q) :=
    (Module.isTorsionFree_iff_algebraMap_injective).mpr Ideal.algebraMap_quotient_injective
  have : Algebra.IsIntegral (MvPolynomial (Fin s) ℚ ⧸ p) (B ⧸ Q) := Algebra.IsIntegral.quotient
  let ψq : (B ⧸ Q) →ₐ[MvPolynomial (Fin s) ℚ ⧸ p] AlgebraicClosure ℚ := IsAlgClosed.lift
  let ψ0 : B →+* AlgebraicClosure ℚ := ψq.toRingHom.comp (Ideal.Quotient.mk Q)
  have hψ0 : ∀ a, ψ0 (g0 a) = aeval y a := by
    intro a
    have h1 : Ideal.Quotient.mk Q (g0 a) =
        algebraMap (MvPolynomial (Fin s) ℚ ⧸ p) (B ⧸ Q) (Ideal.Quotient.mk p a) := rfl
    change ψq (Ideal.Quotient.mk Q (g0 a)) = aeval y a
    rw [h1, ψq.commutes]
    rfl
  refine ⟨ψ0.toRatAlgHom, ?_, fun j ↦ ⟨N, hNpos, ?_⟩⟩
  · intro h0
    apply hcy
    rw [← hψ0, ← hmap, ← hb]
    rw [map_mul]
    change ψ0 b * ψ0.toRatAlgHom g = 0
    rw [h0, mul_zero]
  · change ψ0 (g0 (X j)) ^ N = 1
    rw [hψ0, aeval_X]
    exact hy j
end GroundTheory.Heights₂.Heights
