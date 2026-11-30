-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.ysco_xco
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:27:34.960137+00:00
-- url     : https://prove2.me/submissions/82e56655-b054-423a-a515-96bd6e7d5ac4

import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_31.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsMeasurableSection
import Definitions.hex_fb.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SqrtDivMulEqSqrtMul
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate

namespace Aux
section alg
variable {r : ℕ} (T T' : ℝ) (Zm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)

theorem hco_add_l (a b c : Co r) : hco T' (a + b) c = hco T' a c + hco T' b c := by
  unfold hco
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem hco_smul_l (s : ℂ) (a c : Co r) : hco T' (s • a) c = s * hco T' a c := by
  unfold hco
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem hco_sym (a c : Co r) : hco T' a c = conj (hco T' c a) := by
  unfold hco
  simp only [map_add, map_sub, map_mul, map_sum, Complex.conj_conj, Complex.conj_ofReal]
  rw [add_comm (∑ x, conj (c.1 x) * a.2.1 x)]
  congr 1
  · congr 1
    · congr 1 <;> exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    · ring
  · ring

theorem hco_zero_l (c : Co r) : hco T' (0 : Co r) c = 0 := by
  simpa using hco_smul_l T' 0 (0 : Co r) c

theorem hco_sum_l {ι : Type*} (s : Finset ι) (f : ι → Co r) (c : Co r) :
    hco T' (∑ i ∈ s, f i) c = ∑ i ∈ s, hco T' (f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hco_zero_l]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hco_add_l, ih]

theorem hco_sub_l (a b c : Co r) : hco T' (a - b) c = hco T' a c - hco T' b c := by
  rw [sub_eq_add_neg, hco_add_l, ← neg_one_smul ℂ b, hco_smul_l]; ring

theorem hco_add_r (c a b : Co r) : hco T' c (a + b) = hco T' c a + hco T' c b := by
  rw [hco_sym, hco_add_l, map_add, ← hco_sym, ← hco_sym]

theorem hco_smul_r (s : ℂ) (c a : Co r) : hco T' c (s • a) = conj s * hco T' c a := by
  rw [hco_sym, hco_smul_l, map_mul, ← hco_sym]

theorem hco_sub_r (c a b : Co r) : hco T' c (a - b) = hco T' c a - hco T' c b := by
  rw [hco_sym, hco_sub_l, map_sub, ← hco_sym, ← hco_sym]

theorem hco_sum_r {ι : Type*} (s : Finset ι) (f : ι → Co r) (c : Co r) :
    hco T' c (∑ i ∈ s, f i) = ∑ i ∈ s, hco T' c (f i) := by
  rw [hco_sym, hco_sum_l, map_sum]
  exact Finset.sum_congr rfl (fun _ _ => (hco_sym _ _ _).symm)

theorem sum_kal (hT : 0 < T) (hT' : 0 < T') :
    ∑ b, kap Zm b * al T T' Zm b = -Zm.det / ((Real.sqrt (T * T') : ℝ) : ℂ) := by
  have e := congrFun (congrFun (Matrix.mul_adjugate Zm) (Fin.last r)) (Fin.last r)
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e
  rw [← e, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  unfold PBI.kap al
  ring

theorem nk_ne (hdet : Zm.det ≠ 0) : nk Zm ≠ 0 := by
  intro h
  have hz : ∀ b : Fin (r+1), Zm.adjugate b (Fin.last r) = 0 := by
    intro b
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => Complex.normSq_nonneg _)).1 h b (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.1 this
  have e := congrFun (congrFun (Matrix.mul_adjugate Zm) (Fin.last r)) (Fin.last r)
  rw [Matrix.mul_apply, Finset.sum_eq_zero (fun b _ => by rw [hz b, mul_zero]),
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e
  exact hdet e.symm

theorem nk_sum : ((nk Zm : ℝ) : ℂ) = ∑ b, conj (kap Zm b) * kap Zm b := by
  unfold nk
  push_cast
  exact Finset.sum_congr rfl (fun b _ => Complex.normSq_eq_conj_mul_self)

theorem sum_kbe (hdet : Zm.det ≠ 0) : ∑ b, kap Zm b * be T T' Zm b = ((sGT T T' Zm : ℝ) : ℂ) * ph Zm := by
  have h0 : ((nk Zm : ℝ) : ℂ) ≠ 0 := by rw [Ne, Complex.ofReal_eq_zero]; exact nk_ne Zm hdet
  have : ∑ b, kap Zm b * be T T' Zm b
      = (∑ b, conj (kap Zm b) * kap Zm b) / ((nk Zm : ℝ) : ℂ) * (((sGT T T' Zm : ℝ) : ℂ) * ph Zm) := by
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    unfold be
    ring
  rw [this, ← nk_sum, div_self h0, one_mul]

theorem ph_ne' (hdet : Zm.det ≠ 0) : ph Zm ≠ 0 := by
  unfold PBI.ph
  refine div_ne_zero hdet ?_
  rw [Ne, Complex.ofReal_eq_zero, norm_eq_zero]; exact hdet

theorem ph_conj (hdet : Zm.det ≠ 0) : ph Zm * conj (ph Zm) = 1 := by
  rw [Complex.mul_conj]
  have : Complex.normSq (ph Zm) = 1 := by
    unfold PBI.ph
    rw [Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, ← sq, div_self]
    exact pow_ne_zero _ (norm_ne_zero_iff.2 hdet)
  rw [this]; norm_num

theorem Heta_conj (b c : Fin (r+1)) : conj (Heta T T' Zm b c) = Heta T T' Zm c b := by
  unfold Heta
  simp only [map_add, map_mul, map_neg, Complex.conj_conj, Complex.conj_ofReal]
  ring

theorem Ap_conj (b c : Fin (r+1)) : conj (Ap T' b c) = Ap T' c b := by
  unfold Ap
  rw [apply_ite (conj), map_neg, Complex.conj_ofReal, map_zero]
  simp only [and_comm]

theorem Rm_herm : (Rm T T' Zm)ᴴ = Rm T T' Zm := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  unfold Rm
  simp only [Matrix.of_apply, ← starRingEnd_apply, map_sub, Ap_conj, Heta_conj]

theorem quad (hT : 0 < T) (hT' : 0 < T') (hdet : Zm.det ≠ 0) (hG : 0 < gPoly (T * T') Zm) :
    ∑ d, ∑ e, conj (kap Zm d) * Rm T T' Zm d e * kap Zm e = 0 := by
  have split : ∑ d, ∑ e, conj (kap Zm d) * Rm T T' Zm d e * kap Zm e
      = (∑ d, ∑ e, conj (kap Zm d) * Ap T' e d * kap Zm e)
        - (-(T' : ℂ) * (∑ e, kap Zm e * al T T' Zm e) * conj (∑ d, kap Zm d * al T T' Zm d)
          + (∑ e, kap Zm e * be T T' Zm e) * conj (∑ d, kap Zm d * be T T' Zm d)) := by
    have h2 : -(T' : ℂ) * (∑ e, kap Zm e * al T T' Zm e) * conj (∑ d, kap Zm d * al T T' Zm d)
          + (∑ e, kap Zm e * be T T' Zm e) * conj (∑ d, kap Zm d * be T T' Zm d)
        = ∑ d, ∑ e, conj (kap Zm d) * Heta T T' Zm e d * kap Zm e := by
      rw [map_sum, map_sum, mul_assoc, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum]
      conv_lhs => arg 1; arg 2; ext e; rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, Finset.sum_comm]
      simp only [← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
      unfold Heta
      simp only [map_mul]
      ring
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    unfold Rm
    simp only [Matrix.of_apply]
    ring
  have hA : ∑ d, ∑ e, conj (kap Zm d) * Ap T' e d * kap Zm e
      = -(T' : ℂ) * (conj (kap Zm (Fin.last r)) * kap Zm (Fin.last r)) := by
    rw [Finset.sum_eq_single (Fin.last r)]
    · rw [Finset.sum_eq_single (Fin.last r)]
      · unfold Ap; rw [if_pos ⟨rfl, rfl⟩]; ring
      · intro e _ he; unfold Ap; rw [if_neg (fun h => he h.1), mul_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro d _ hd
      refine Finset.sum_eq_zero (fun e _ => ?_)
      unfold Ap; rw [if_neg (fun h => hd h.2), mul_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hklast : kap Zm (Fin.last r) = (Zm.submatrix Fin.castSucc Fin.castSucc).det := by
    unfold PBI.kap
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Fin.val_last]
    rw [Even.neg_one_pow ⟨r, rfl⟩, one_mul]
  have hs : ((Real.sqrt (T * T') : ℝ) : ℂ) * ((Real.sqrt (T * T') : ℝ) : ℂ) = (T : ℂ) * T' := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_pos hT hT').le, Complex.ofReal_mul]
  have hg : ((sGT T T' Zm : ℝ) : ℂ) * ((sGT T T' Zm : ℝ) : ℂ) = ((gPoly (T * T') Zm : ℝ) : ℂ) / (T : ℂ) := by
    rw [← Complex.ofReal_mul]
    unfold PBI.sGT
    rw [Real.mul_self_sqrt (div_pos hG hT).le, Complex.ofReal_div]
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hTc' : (T' : ℂ) ≠ 0 := by exact_mod_cast hT'.ne'
  have t1 : (-Zm.det / ((Real.sqrt (T * T') : ℝ) : ℂ)) * conj (-Zm.det / ((Real.sqrt (T * T') : ℝ) : ℂ))
      = Zm.det * conj Zm.det / ((T : ℂ) * T') := by
    rw [map_div₀, map_neg, Complex.conj_ofReal, div_mul_div_comm, hs, neg_mul_neg]
  have t2 : (((sGT T T' Zm : ℝ) : ℂ) * ph Zm) * conj (((sGT T T' Zm : ℝ) : ℂ) * ph Zm)
      = ((gPoly (T * T') Zm : ℝ) : ℂ) / (T : ℂ) := by
    rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ph_conj Zm hdet, hg, mul_one]
  rw [split, hA, sum_kal T T' Zm hT hT', sum_kbe T T' Zm hdet, mul_assoc (-(T' : ℂ)), t1, t2, hklast]
  unfold gPoly
  push_cast
  rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  field_simp
  ring

theorem QRQ (hT : 0 < T) (hT' : 0 < T') (hdet : Zm.det ≠ 0) (hG : 0 < gPoly (T * T') Zm) :
    Qm Zm * Rm T T' Zm * Qm Zm = 0 := by
  ext i j
  have : (Qm Zm * Rm T T' Zm * Qm Zm) i j
      = kap Zm i / ((nk Zm : ℝ) : ℂ) * (∑ d, ∑ e, conj (kap Zm d) * Rm T T' Zm d e * kap Zm e)
        * (conj (kap Zm j) / ((nk Zm : ℝ) : ℂ)) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => arg 2; ext e; rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => arg 2; ext d; rw [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    unfold Qm
    simp only [Matrix.of_apply]
    ring
  rw [this, quad T T' Zm hT hT' hdet hG, mul_zero, zero_mul, Matrix.zero_apply]

theorem Qm_herm : (Qm Zm)ᴴ = Qm Zm := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  unfold Qm
  simp only [Matrix.of_apply, ← starRingEnd_apply, map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

theorem Pm_herm : (Pm Zm)ᴴ = Pm Zm := by
  unfold PBI.Pm
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Qm_herm]

theorem K_add (hT : 0 < T) (hT' : 0 < T') (hdet : Zm.det ≠ 0) (hG : 0 < gPoly (T * T') Zm) :
    Km T T' Zm + (Km T T' Zm)ᴴ = Rm T T' Zm := by
  have hP : Pm Zm = 1 - Qm Zm := rfl
  have q := QRQ T T' Zm hT hT' hdet hG
  have h1 : (Km T T' Zm)ᴴ = (1/2 : ℂ) • (Pm Zm * Rm T T' Zm * Pm Zm) + Qm Zm * Rm T T' Zm * Pm Zm := by
    unfold PBI.Km
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul]
    simp only [Matrix.conjTranspose_mul, Pm_herm, Qm_herm, Rm_herm, Matrix.mul_assoc]
    congr 2
    rw [star_div₀, star_one, star_ofNat]
  rw [h1]
  unfold PBI.Km
  have h2 : (1/2 : ℂ) • (Pm Zm * Rm T T' Zm * Pm Zm) + Pm Zm * Rm T T' Zm * Qm Zm +
      ((1/2 : ℂ) • (Pm Zm * Rm T T' Zm * Pm Zm) + Qm Zm * Rm T T' Zm * Pm Zm)
      = Pm Zm * Rm T T' Zm * Pm Zm + Pm Zm * Rm T T' Zm * Qm Zm + Qm Zm * Rm T T' Zm * Pm Zm := by
    have : (1/2 : ℂ) • (Pm Zm * Rm T T' Zm * Pm Zm) + (1/2 : ℂ) • (Pm Zm * Rm T T' Zm * Pm Zm)
        = Pm Zm * Rm T T' Zm * Pm Zm := by
      rw [← add_smul]; norm_num
    conv_rhs => rw [← this]
    abel
  rw [h2, hP]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, q]
  abel

theorem kP (hdet : Zm.det ≠ 0) (j : Fin (r+1)) : ∑ x, conj (kap Zm x) * Pm Zm x j = 0 := by
  have h0 : ((nk Zm : ℝ) : ℂ) ≠ 0 := by rw [Ne, Complex.ofReal_eq_zero]; exact nk_ne Zm hdet
  have h1 : ∑ x, conj (kap Zm x) * Qm Zm x j = conj (kap Zm j) := by
    have : ∑ x, conj (kap Zm x) * Qm Zm x j
        = (∑ x, conj (kap Zm x) * kap Zm x) / ((nk Zm : ℝ) : ℂ) * conj (kap Zm j) := by
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      unfold Qm; simp only [Matrix.of_apply]; ring
    rw [this, ← nk_sum, div_self h0, one_mul]
  unfold PBI.Pm
  simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, h1, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]

theorem kK (hdet : Zm.det ≠ 0) (j : Fin (r+1)) : ∑ x, conj (kap Zm x) * Km T T' Zm x j = 0 := by
  have key : ∀ N : Matrix (Fin (r+1)) (Fin (r+1)) ℂ, ∑ x, conj (kap Zm x) * (Pm Zm * N) x j = 0 := by
    intro N
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun y _ => ?_)
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, kP Zm hdet y, zero_mul]
  have e : Km T T' Zm = Pm Zm * ((1/2 : ℂ) • (Rm T T' Zm * Pm Zm) + Rm T T' Zm * Qm Zm) := by
    unfold PBI.Km
    rw [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [e]; exact key _

theorem M_last (hdet : Zm.det ≠ 0) (b : Fin (r+1)) : Mf T T' Zm (Fin.last r) b = 0 := by
  unfold Mf
  rw [Matrix.mul_apply]
  have : ∀ x, (Zm⁻¹)ᴴ (Fin.last r) x * Km T T' Zm x b = conj (Zm.det⁻¹) * (conj (kap Zm x) * Km T T' Zm x b) := by
    intro x
    rw [Matrix.conjTranspose_apply, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
      ← starRingEnd_apply, map_mul]
    unfold PBI.kap; ring
  simp only [this, ← Finset.mul_sum, kK T T' Zm hdet, mul_zero]

theorem ZhM (hdet : Zm.det ≠ 0) : Zmᴴ * Mf T T' Zm = Km T T' Zm := by
  unfold Mf
  rw [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
    Matrix.conjTranspose_one, Matrix.one_mul]

theorem gram (hT : 0 < T) (hT' : 0 < T') (hdet : Zm.det ≠ 0) (hG : 0 < gPoly (T * T') Zm)
    (b c : Fin (r+1)) : hco T' (xco T T' Zm b) (xco T T' Zm c) = Ap T' b c := by
  have full : ∑ a : Fin (r+1), (Mf T T' Zm a b * conj (Zm a c) + Zm a b * conj (Mf T T' Zm a c)) = Rm T T' Zm c b := by
    have e1 : ∑ a : Fin (r+1), Mf T T' Zm a b * conj (Zm a c) = Km T T' Zm c b := by
      rw [← ZhM T T' Zm hdet, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Matrix.conjTranspose_apply, ← starRingEnd_apply]; ring
    have e2 : ∑ a : Fin (r+1), Zm a b * conj (Mf T T' Zm a c) = (Km T T' Zm)ᴴ c b := by
      rw [Matrix.conjTranspose_apply, ← ZhM T T' Zm hdet, Matrix.mul_apply, star_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Matrix.conjTranspose_apply, star_mul', star_star, ← starRingEnd_apply]
    rw [Finset.sum_add_distrib, e1, e2, ← Matrix.add_apply, K_add T T' Zm hT hT' hdet hG]
  rw [Fin.sum_univ_castSucc, M_last T T' Zm hdet, M_last T T' Zm hdet, map_zero, zero_mul, mul_zero, add_zero,
    add_zero, Finset.sum_add_distrib] at full
  unfold hco xco
  dsimp only
  rw [full]
  unfold Rm Heta
  simp only [Matrix.of_apply]
  ring

theorem x_f (hT : 0 < T) (hT' : 0 < T') (d a : Fin (r+1)) : hco T' (xco T T' Zm d) (fco T T' a) = Zm a d := by
  unfold hco xco fco
  dsimp only
  simp only [Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero, zero_add, add_zero, apply_ite (conj), map_one]
  refine Fin.lastCases ?_ (fun a' => ?_) a
  · have h1 : ∀ x : Fin r, ¬ (Fin.last r = x.castSucc) := fun x h => (Fin.castSucc_lt_last x).ne h.symm
    simp only [h1, if_false, mul_zero, Finset.sum_const_zero, zero_sub, if_true, Complex.conj_ofReal]
    unfold al
    have hs : Real.sqrt (T / T') * T' = Real.sqrt (T * T') := by
      rw [Real.sqrt_div hT.le, Real.sqrt_mul hT.le]
      have := Real.mul_self_sqrt hT'.le
      have h0 : Real.sqrt T' ≠ 0 := (Real.sqrt_pos.2 hT').ne'
      field_simp
      rw [Real.sq_sqrt hT'.le]
    have hsc : ((Real.sqrt (T / T') : ℝ) : ℂ) * (T' : ℂ) = ((Real.sqrt (T * T') : ℝ) : ℂ) := by exact_mod_cast hs
    have h0 : ((Real.sqrt (T * T') : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 (mul_pos hT hT')).ne'
    field_simp
    linear_combination (Zm (Fin.last r) d) * hsc
  · have h1 : a'.castSucc ≠ Fin.last r := (Fin.castSucc_lt_last a').ne
    simp only [Fin.castSucc_inj, h1, if_false, mul_zero, sub_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem x_y0 (hT : 0 < T) (hT' : 0 < T') (hdet : Zm.det ≠ 0) (d : Fin (r+1)) (b : Fin r) :
    hco T' (xco T T' Zm d) (y0 T T' Zm b) = if d = b.castSucc then 1 else 0 := by
  unfold y0
  rw [hco_sum_r]
  have : ∀ a, hco T' (xco T T' Zm d) ((Zm⁻¹)ᴴ a b.castSucc • fco T T' a) = Zm⁻¹ b.castSucc a * Zm a d := by
    intro a
    rw [hco_smul_r, x_f T T' Zm hT hT', Matrix.conjTranspose_apply, ← starRingEnd_apply, Complex.conj_conj]
  simp only [this]
  rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_apply]
  simp only [eq_comm]

theorem Ap_cs (d : Fin (r+1)) (c : Fin r) : Ap T' d c.castSucc = 0 := by
  unfold Ap; rw [if_neg (fun h => (Fin.castSucc_lt_last c).ne h.2)]

theorem Ap_cs' (d : Fin (r+1)) (c : Fin r) : Ap T' c.castSucc d = 0 := by
  unfold Ap; rw [if_neg (fun h => (Fin.castSucc_lt_last c).ne h.1)]

theorem x_ys (hT : 0 < T) (hT' : 0 < T') (hdet : Zm.det ≠ 0) (hG : 0 < gPoly (T * T') Zm) (b : Fin r)
    (d : Fin (r+1)) : hco T' (xco T T' Zm d) (ysco T T' Zm b) = if d = b.castSucc then 1 else 0 := by
  unfold ysco
  rw [hco_sub_r, hco_smul_r, hco_sum_r]
  simp only [hco_smul_r, gram T T' Zm hT hT' hdet hG, Ap_cs, mul_zero, Finset.sum_const_zero, sub_zero]
  exact x_y0 T T' Zm hT hT' hdet d b

theorem ys_x (hT : 0 < T) (hT' : 0 < T') (hdet : Zm.det ≠ 0) (hG : 0 < gPoly (T * T') Zm) (b : Fin r)
    (d : Fin (r+1)) : hco T' (ysco T T' Zm b) (xco T T' Zm d) = if d = b.castSucc then 1 else 0 := by
  rw [hco_sym, x_ys T T' Zm hT hT' hdet hG, apply_ite (conj), map_one, map_zero]

theorem ys_ys (hT : 0 < T) (hT' : 0 < T') (hdet : Zm.det ≠ 0) (hG : 0 < gPoly (T * T') Zm) (b e : Fin r) :
    hco T' (ysco T T' Zm b) (ysco T T' Zm e) = 0 := by
  have y0x : ∀ (b c : Fin r), hco T' (y0 T T' Zm b) (xco T T' Zm c.castSucc) = if c = b then 1 else 0 := by
    intro b c
    rw [hco_sym, x_y0 T T' Zm hT hT' hdet, apply_ite (conj), map_one, map_zero]
    simp only [Fin.castSucc_inj]
  have h1 : hco T' (y0 T T' Zm b) (ysco T T' Zm e)
      = (1/2 : ℂ) * hco T' (y0 T T' Zm b) (y0 T T' Zm e) := by
    conv_lhs => arg 3; unfold ysco
    rw [hco_sub_r, hco_smul_r, hco_sum_r]
    simp only [hco_smul_r, y0x, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← hco_sym, map_div₀, map_one, map_ofNat]
    ring
  conv_lhs => arg 2; unfold ysco
  rw [hco_sub_l, hco_smul_l, hco_sum_l, h1]
  simp only [hco_smul_l, x_ys T T' Zm hT hT' hdet hG, Fin.castSucc_inj, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem p_x (hT : 0 < T) (hT' : 0 < T') (hdet : Zm.det ≠ 0) (hG : 0 < gPoly (T * T') Zm) (d : Fin (r+1)) :
    hco T' (pco T T' Zm) (xco T T' Zm d) = 0 := by
  have hTc : (T' : ℂ) ≠ 0 := by exact_mod_cast hT'.ne'
  unfold pco
  rw [hco_add_l, hco_sub_l, hco_sub_l, hco_sum_l, hco_sum_l, hco_smul_l]
  simp only [hco_smul_l, gram T T' Zm hT hT' hdet hG, Ap_cs', mul_zero, Finset.sum_const_zero, sub_zero,
    ys_x T T' Zm hT hT' hdet hG]
  refine Fin.lastCases ?_ (fun d' => ?_) d
  · have h1 : ∀ x : Fin r, ¬ (Fin.last r = x.castSucc) := fun x h => (Fin.castSucc_lt_last x).ne h.symm
    simp only [h1, if_false, mul_zero, Finset.sum_const_zero, sub_zero]
    unfold Ap
    rw [if_pos ⟨rfl, rfl⟩]
    field_simp
    ring
  · simp only [Fin.castSucc_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    unfold Ap
    rw [if_neg (fun h => (Fin.castSucc_lt_last d').ne h.2)]
    ring

theorem p_ys (hT : 0 < T) (hT' : 0 < T') (hdet : Zm.det ≠ 0) (hG : 0 < gPoly (T * T') Zm) (e : Fin r) :
    hco T' (pco T T' Zm) (ysco T T' Zm e) = 0 := by
  unfold pco
  rw [hco_add_l, hco_sub_l, hco_sub_l, hco_sum_l, hco_sum_l, hco_smul_l]
  have h1 : ¬ (Fin.last r = e.castSucc) := fun h => (Fin.castSucc_lt_last e).ne h.symm
  simp only [hco_smul_l, x_ys T T' Zm hT hT' hdet hG, ys_ys T T' Zm hT hT' hdet hG, h1, if_false, mul_zero,
    Finset.sum_const_zero, sub_zero, add_zero, Fin.castSucc_inj, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, sub_self]

theorem n_ys (hT : 0 < T) (hT' : 0 < T') (hdet : Zm.det ≠ 0) (hG : 0 < gPoly (T * T') Zm) (e : Fin r) :
    hco T' (nco T T' Zm) (ysco T T' Zm e) = 0 := by
  unfold nco
  rw [hco_smul_l, p_ys T T' Zm hT hT' hdet hG, mul_zero]
end alg
end Aux
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} (T T' : ℝ) (Zm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
theorem _root_.solution (hT : 0 < T) (hT' : 0 < T') (hdet : Zm.det ≠ 0) (hG : 0 < gPoly (T * T') Zm) (b : Fin r)
    (d : Fin (r + 1)) : hco T' (ysco T T' Zm b) (xco T T' Zm d) = if d = b.castSucc then 1 else 0  := by
  exact Aux.ys_x T T' Zm hT hT' hdet hG b d

