-- Prove2me | solution 1 for NoLowDegTest.lemma_3_19
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:53:18.535167+00:00
-- url     : https://prove2.me/submissions/01433c58-80fd-4382-9fac-5394fa56869a

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_08.hex_c0.Def_NoLowDegTest_Degree2

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

namespace P2M_bd0398b7

lemma omegaPow_eq_std (q : ℕ) [NeZero q] (a : ZMod q) : omegaPow q a = ZMod.stdAddChar a := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  unfold omegaPow
  congr 1
  ring

lemma omegaPow_zero (q : ℕ) [NeZero q] : omegaPow q 0 = 1 := by
  rw [omegaPow_eq_std, AddChar.map_zero_eq_one]

lemma omegaPow_add (q : ℕ) [NeZero q] (a b : ZMod q) :
    omegaPow q (a + b) = omegaPow q a * omegaPow q b := by
  simp only [omegaPow_eq_std, AddChar.map_add_eq_mul]

lemma omegaPow_neg (q : ℕ) [NeZero q] (a : ZMod q) : omegaPow q (-a) = star (omegaPow q a) := by
  rw [omegaPow_eq_std, omegaPow_eq_std, AddChar.map_neg_eq_conj]
  rfl

lemma omegaPow_sum (q : ℕ) [NeZero q] {α : Type*} (s : Finset α) (f : α → ZMod q) :
    omegaPow q (∑ j ∈ s, f j) = ∏ j ∈ s, omegaPow q (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [omegaPow_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, omegaPow_add, ih]

lemma omegaPow_eq_one (q : ℕ) [NeZero q] (a : ZMod q) (h : omegaPow q a = 1) : a = 0 := by
  rw [omegaPow_eq_std, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q))] at h
  exact ZMod.injective_stdAddChar h

open Classical in
lemma char_sum_univ {q : ℕ} [Fact q.Prime] {W : Type*} [AddCommGroup W] [Module (ZMod q) W]
    [Fintype W] (ψ : W →ₗ[ZMod q] ZMod q) :
    ∑ w : W, omegaPow q (ψ w) = if ψ = 0 then (Fintype.card W : ℂ) else 0 := by
  split_ifs with h
  · simp [h, omegaPow_zero]
  · obtain ⟨w, hw⟩ : ∃ w, ψ w ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h (LinearMap.ext hc)
    set S := ∑ v : W, omegaPow q (ψ v) with hSdef
    have hS : S = S * omegaPow q (ψ w) := by
      have h2 := Equiv.sum_comp (Equiv.addRight w) (fun v : W => omegaPow q (ψ v))
      calc S = ∑ v : W, omegaPow q (ψ ((Equiv.addRight w) v)) := by
            rw [hSdef]; exact h2.symm
        _ = ∑ v : W, omegaPow q (ψ v) * omegaPow q (ψ w) := by
            apply Finset.sum_congr rfl
            intro v _
            simp only [Equiv.coe_addRight, map_add, omegaPow_add]
        _ = S * omegaPow q (ψ w) := by rw [hSdef, Finset.sum_mul]
    have hne : omegaPow q (ψ w) ≠ 1 := fun h3 => hw (omegaPow_eq_one q _ h3)
    have h4 : S * (omegaPow q (ψ w) - 1) = 0 := by rw [mul_sub, ← hS, mul_one, sub_self]
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact h5
    · exact absurd (sub_eq_zero.mp h5) hne

lemma sum_quad {m q t : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod q)) (ℓ : Fin m → ZMod q)
    (X : Fin t → (Fin m → ZMod q)) :
    ∑ j, quadPoly Q ℓ (X j) = ∑ r, ∑ s, Q r s * (colMat X * (colMat X)ᵀ) r s +
      ∑ r, ℓ r * (colMat X *ᵥ (fun _ => (1 : ZMod q))) r := by
  simp only [quadPoly, dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply, colMat,
    Matrix.of_apply, mul_one, Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro j _
    ring
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]

end P2M_bd0398b7

open P2M_bd0398b7 in
theorem solution (m q t : ℕ) [Fact q.Prime] (X Y : Fin t → (Fin m → ZMod q)) :
    rho0 m q t X Y =
      ((q : ℂ) ^ (m * t))⁻¹ *
        (if colMat X * (colMat X)ᵀ = colMat Y * (colMat Y)ᵀ ∧
            colMat X *ᵥ (fun _ => (1 : ZMod q)) = colMat Y *ᵥ (fun _ => (1 : ZMod q))
          then 1 else 0) := by
  classical
  set D := colMat X * (colMat X)ᵀ - colMat Y * (colMat Y)ᵀ with hD
  set E := colMat X *ᵥ (fun _ => (1 : ZMod q)) - colMat Y *ᵥ (fun _ => (1 : ZMod q)) with hE
  let ψ : (Matrix (Fin m) (Fin m) (ZMod q) × (Fin m → ZMod q)) →ₗ[ZMod q] ZMod q :=
    { toFun := fun p => ∑ r, ∑ s, p.1 r s * D r s + ∑ r, p.2 r * E r
      map_add' := by
        intro p p'
        simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply, Pi.add_apply, add_mul,
          Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro c p
        simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum, mul_assoc, mul_add] }
  have hψapp : ∀ Q ℓ, ψ (Q, ℓ) = ∑ r, ∑ s, Q r s * D r s + ∑ r, ℓ r * E r := fun _ _ => rfl
  have hψ : ∀ Q ℓ, ψ (Q, ℓ) = ∑ j, quadPoly Q ℓ (X j) - ∑ j, quadPoly Q ℓ (Y j) := by
    intro Q ℓ
    rw [hψapp, sum_quad, sum_quad]
    simp only [hD, hE, Matrix.sub_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have hψ0 : ψ = 0 ↔ (colMat X * (colMat X)ᵀ = colMat Y * (colMat Y)ᵀ ∧
      colMat X *ᵥ (fun _ => (1 : ZMod q)) = colMat Y *ᵥ (fun _ => (1 : ZMod q))) := by
    constructor
    · intro h
      have hD0 : D = 0 := by
        ext r0 s0
        have h1 := LinearMap.congr_fun h
          (Matrix.of fun r s => if r = r0 then (if s = s0 then (1 : ZMod q) else 0) else 0, 0)
        rw [hψapp] at h1
        simpa [Matrix.of_apply, ite_mul, Finset.sum_ite_eq'] using h1
      have hE0 : E = 0 := by
        funext r0
        have h1 := LinearMap.congr_fun h (0, Pi.single r0 (1 : ZMod q))
        rw [hψapp] at h1
        simpa [Pi.single_apply, ite_mul, Finset.sum_ite_eq'] using h1
      rw [hD] at hD0
      rw [hE] at hE0
      exact ⟨sub_eq_zero.mp hD0, sub_eq_zero.mp hE0⟩
    · rintro ⟨h1, h2⟩
      have hD0 : D = 0 := by rw [hD, h1, sub_self]
      have hE0 : E = 0 := by rw [hE, h2, sub_self]
      apply LinearMap.ext
      rintro ⟨Q, ℓ⟩
      rw [hψapp, hD0, hE0]
      simp
  have hcard : (Fintype.card (Fin m → ZMod q) : ℝ) = (q : ℝ) ^ m := by simp [ZMod.card]
  have hcc : ((Real.sqrt (Fintype.card (Fin m → ZMod q) : ℝ) : ℂ))⁻¹ ^ t *
      star (((Real.sqrt (Fintype.card (Fin m → ZMod q) : ℝ) : ℂ))⁻¹ ^ t) =
        ((q : ℂ) ^ (m * t))⁻¹ := by
    rw [star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_pow, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), hcard]
    push_cast
    rw [inv_pow, ← pow_mul]
  have hterm : ∀ (Q : Matrix (Fin m) (Fin m) (ZMod q)) (ℓ : Fin m → ZMod q),
      proj (tensorPow (phaseState (quadPoly Q ℓ)) t) X Y =
        ((q : ℂ) ^ (m * t))⁻¹ * omegaPow q (ψ (Q, ℓ)) := by
    intro Q ℓ
    simp only [proj, Matrix.vecMulVec_apply, Pi.star_apply, tensorPow, phaseState, star_prod,
      star_mul', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hψ, sub_eq_add_neg, omegaPow_add, omegaPow_sum, ← Finset.sum_neg_distrib, omegaPow_sum]
    simp only [omegaPow_neg]
    rw [← hcc]
    ring
  have hcardW : (Fintype.card (Matrix (Fin m) (Fin m) (ZMod q) × (Fin m → ZMod q)) : ℂ) =
      (q : ℂ) ^ (m * m + m) := by
    have h1 : Fintype.card (Matrix (Fin m) (Fin m) (ZMod q) × (Fin m → ZMod q)) =
        q ^ (m * m + m) := by
      rw [Fintype.card_eq_nat_card, Nat.card_prod]
      simp [Matrix, pow_add, pow_mul]
    rw [h1]; push_cast; ring
  have hq0 : (q : ℂ) ≠ 0 := by
    have := (Fact.out : q.Prime).pos
    exact_mod_cast this.ne'
  unfold rho0
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.sum_apply, hterm]
  simp only [← Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun Q ℓ => omegaPow q (ψ (Q, ℓ)))]
  simp only [Prod.mk.eta]
  rw [char_sum_univ ψ]
  by_cases h : colMat X * (colMat X)ᵀ = colMat Y * (colMat Y)ᵀ ∧
      colMat X *ᵥ (fun _ => (1 : ZMod q)) = colMat Y *ᵥ (fun _ => (1 : ZMod q))
  · rw [if_pos (hψ0.mpr h), if_pos h, hcardW]
    field_simp
  · rw [if_neg (fun h' => h (hψ0.mp h')), if_neg h]
    simp
