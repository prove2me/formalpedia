-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFinite_coord_integral_86d2a8fe1e38
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T05:29:27.571569+00:00
-- url     : https://prove2.me/submissions/22f0f325-731a-40ab-91d6-134c94f65509

import Mathlib
import Definitions.hex_ec.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_StatementsChowNorm
import Definitions.hex_c8.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PSecAlgFinite
import Theorems.hex_01.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFinite_transVar_injective_ef04c1d79d51

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Vertical
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.Vertical.SecAlgFinite
variable {k E : Type} [Field k] [Field E] [Algebra k E] {n e : ℕ}
namespace GroundTheory.Heights₂.Heights.Vertical.SecAlgFinite
theorem _root_.solution (h1 : IncidenceNull.Statement) (Q : Ideal (MvPolynomial (Fin n) k))
    (g : MvPolynomial (Fin (e + 1) × Fin n) k) (y : Par e n → E) (hy : AlgebraicIndependent k y)
    (hg : IsChowForm Q (e + 1) g) (m : Fin n) :
    IsIntegral E (secCoord (Q.map (MvPolynomial.map (algebraMap k E))) y m) := by
  set Q' := Q.map (MvPolynomial.map (algebraMap k E))
  set x := secCoord Q' y with hx
  have hC : ∀ a : E, Ideal.Quotient.mk (secIdeal Q' y) (C a) = algebraMap E (SecAlg Q' y) a :=
    fun a => rfl

  have hmk : ∀ q : MvPolynomial (Fin n) k,
      aeval x q = Ideal.Quotient.mk (secIdeal Q' y) (MvPolynomial.map (algebraMap k E) q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => rw [aeval_C, map_C, hC, ← IsScalarTower.algebraMap_apply]
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, map_X]; rfl
  have hQ : ∀ q ∈ Q, aeval x q = 0 := fun q hq => by
    rw [hmk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hq))
  have ht : ∑ j, algebraMap E (SecAlg Q' y) (y (.inr j)) * x j = 1 := by
    have h : chartForm y - 1 ∈ secIdeal Q' y :=
      Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    rw [← Ideal.Quotient.eq] at h
    simpa [chartForm, linForm, map_sum, hC, hx, secCoord] using h
  have hl : ∀ i, ∑ j, algebraMap E (SecAlg Q' y) (y (.inl (i, j))) * x j = 0 := fun i => by
    have h : secForm y i ∈ secIdeal Q' y :=
      Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
    rw [← Ideal.Quotient.eq_zero_iff_mem] at h
    simpa [secForm, linForm, map_sum, hC, hx, secCoord] using h

  set φ : MvPolynomial (Fin n ⊕ (Fin (e + 1) × Fin n)) k →ₐ[k] SecAlg Q' y :=
    aeval (Sum.elim x fun ij => Polynomial.aeval (x m) (lineSub y m ij)) with hφ
  have hker : ∀ p ∈ incIdeal Q (e + 1), φ p = 0 := by
    intro p hp
    suffices incIdeal Q (e + 1) ≤ RingHom.ker φ.toRingHom from this hp
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro q hq
      simp only [Ideal.mem_comap, RingHom.mem_ker]
      simp [hφ, aeval_rename, hQ q hq]
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker]
      induction i using Fin.cases with
      | zero =>
        have h0 : ∀ j, Polynomial.aeval (x m) (lineSub y m (0, j)) =
            algebraMap E (SecAlg Q' y) (y (.inr j)) * x m - if j = m then 1 else 0 := by
          intro j
          split_ifs with hj <;> simp [lineSub, hj]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul, hφ, aeval_X,
          Sum.elim_inr, Sum.elim_inl, h0, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [sub_eq_zero]
        conv_rhs => rw [← mul_one (x m), ← ht, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      | succ i =>
        simpa [hφ, lineSub] using hl i
  obtain ⟨M, hM⟩ := h1 k n (e + 1) Q g hg
  set P : Polynomial E := aeval (lineSub y m) g with hP
  have hG : φ (rename Sum.inr g) = Polynomial.aeval (x m) P := by
    rw [hφ, aeval_rename, Sum.elim_comp_inr, hP]
    have := DFunLike.congr_fun
      (MvPolynomial.comp_aeval (R := k) (lineSub y m) ((Polynomial.aeval (x m)).restrictScalars k)) g
    simpa using this.symm
  have hnil : IsNilpotent (Polynomial.aeval (x m) P) := by
    rw [← hG, ← mul_one (φ _), ← ht, Finset.mul_sum]
    refine isNilpotent_sum fun j _ => ?_
    have hj : IsNilpotent (φ (rename Sum.inr g) * x j) := by
      refine ⟨M, ?_⟩
      have h0 := hker _ (hM j)
      rwa [map_pow, map_mul, show φ (X (Sum.inl j)) = x j by simp [hφ]] at h0
    rw [mul_left_comm]
    exact (Commute.all _ _).isNilpotent_mul_left hj
  have hP0 : P ≠ 0 := by
    intro h0
    have h1' : Polynomial.aeval (1 : E) P = aeval y (aeval (transVar (k := k) m) g) := by
      have ha := DFunLike.congr_fun
        (MvPolynomial.comp_aeval (R := k) (lineSub y m) ((Polynomial.aeval (1 : E)).restrictScalars k)) g
      have hb := DFunLike.congr_fun
        (MvPolynomial.comp_aeval (R := k) (transVar (k := k) m) (aeval y)) g
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at ha hb
      have hfun : (fun ij => Polynomial.aeval (1 : E) (lineSub y m ij)) =
          fun ij => aeval y (transVar (k := k) m ij) := by
        funext ⟨i, j⟩
        induction i using Fin.cases with
        | zero => by_cases hj : j = m <;> simp [lineSub, transVar, hj]
        | succ i => simp [lineSub, transVar]
      rw [hP, ha, hb, hfun]
    rw [h0, map_zero] at h1'
    exact hg.1 (transVar_injective m ((hy.eq_zero_of_aeval_eq_zero _ h1'.symm).trans
      (map_zero (aeval (R := k) (transVar (k := k) (e := e) m))).symm))
  obtain ⟨N, hN⟩ := hnil
  exact isAlgebraic_iff_isIntegral.1 ⟨P ^ N, pow_ne_zero _ hP0, by rw [map_pow, hN]⟩
end GroundTheory.Heights₂.Heights.Vertical.SecAlgFinite
