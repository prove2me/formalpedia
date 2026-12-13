-- Prove2me | solution 1 for CoherentZThreshold.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T13:04:16.30086+00:00
-- url     : https://prove2.me/submissions/09b8b7e4-1980-45a9-882f-cc7eb1d42b3e

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Matrix Filter Topology

section Aux
open CoherentZThreshold

lemma aux_sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> simp [sgn, h11, h10]

lemma aux_char_add2 {N : ℕ} (ξ y z : F2Vec N) :
    character ξ (y + z) = character ξ y * character ξ z := by
  unfold character; rw [dotProduct_add, aux_sgn_add]

lemma aux_char_add {N : ℕ} (ξ η y : F2Vec N) :
    character (ξ + η) y = character ξ y * character η y := by
  unfold character; rw [add_dotProduct, aux_sgn_add]

lemma aux_char_comm {N : ℕ} (ξ y : F2Vec N) : character ξ y = character y ξ := by
  unfold character; rw [dotProduct_comm]

lemma aux_char_conj {N : ℕ} (ξ y : F2Vec N) : (starRingEnd ℂ) (character ξ y) = character ξ y := by
  unfold character sgn
  split_ifs <;> simp

lemma aux_add_eq_zero {N : ℕ} (y x : F2Vec N) : y + x = 0 ↔ y = x := by
  constructor
  · intro h0
    funext i
    have := congrFun h0 i
    simp at this
    have h2 : ∀ s t : ZMod 2, s + t = 0 → s = t := by decide
    exact h2 _ _ this
  · intro h0; subst h0; funext i; simp; exact (by decide : ∀ s : ZMod 2, s + s = 0) _

lemma aux_orth {N : ℕ} (a : F2Vec N) :
    ∑ y : F2Vec N, character a y = if a = 0 then (2:ℂ) ^ N else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [character, sgn, dotProduct]
  · rw [if_neg ha]
    obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
      by_contra hc; push Not at hc; exact ha (funext hc)
    have hj1 : a j = 1 := by
      have : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
      exact this _ hj
    have key : ∀ y, character a (y + Pi.single j 1) = - character a y := by
      intro y
      rw [aux_char_add2]
      have : character a (Pi.single j 1) = -1 := by
        unfold character sgn
        rw [dotProduct_single, hj1]; simp
      rw [this]; ring
    have hs : ∑ y : F2Vec N, character a y = ∑ y : F2Vec N, character a (y + Pi.single j 1) :=
      (Fintype.sum_equiv (Equiv.addRight (Pi.single j 1)) _ _ (fun y => rfl)).symm
    simp_rw [key, Finset.sum_neg_distrib] at hs
    have : (2:ℂ) * ∑ y : F2Vec N, character a y = 0 := by linear_combination hs
    simpa using this


lemma aux_sgn_sq (t : ZMod 2) : sgn t * sgn t = 1 := by
  unfold sgn; split_ifs <;> simp

lemma aux_sgn_sum {n : ℕ} (u : Fin n → ZMod 2) (t : Finset (Fin n)) :
    sgn (∑ j ∈ t, u j) = ∏ j ∈ t, sgn (u j) := by
  induction t using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, aux_sgn_add, ih]

lemma aux_suppEquiv_aux {n : ℕ} (c : F2Vec n) (j : Fin n) : c j = 1 ∨ c j = 0 := by
  have : ∀ t : ZMod 2, t = 1 ∨ t = 0 := by decide
  exact this _

lemma aux_supp_ind {n : ℕ} (c : F2Vec n) : indicator (supp c) = c := by
  funext j
  unfold indicator supp
  rcases aux_suppEquiv_aux c j with h | h <;> simp [h]

lemma aux_ind_supp {n : ℕ} (t : Finset (Fin n)) : supp (indicator t) = t := by
  ext j
  unfold indicator supp
  have : (1 : ZMod 2) ≠ 0 := by decide
  by_cases h : j ∈ t <;> simp [h, this]

lemma aux_sum_supp {n : ℕ} (v : Fin n → ZMod 2) (c : F2Vec n) :
    ∑ j ∈ supp c, v j = v ⬝ᵥ c := by
  unfold supp dotProduct
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases aux_suppEquiv_aux c j with h | h <;> simp [h]

lemma aux_key {n m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (A B : Fin n → ℂ) :
    ∑ y : F2Vec m, ∏ j, (A j + B j * sgn ((y ᵥ* H) j)) =
      (2:ℂ) ^ m * ∑ c ∈ Finset.univ.filter (fun c : F2Vec n => H *ᵥ c = 0),
        (∏ j ∈ supp c, B j) * ∏ j ∈ (supp c)ᶜ, A j := by
  have h1 : ∀ y : F2Vec m, ∏ j, (A j + B j * sgn ((y ᵥ* H) j)) =
      ∑ c : F2Vec n, ((∏ j ∈ supp c, B j) * ∏ j ∈ (supp c)ᶜ, A j) * character (H *ᵥ c) y := by
    intro y
    calc ∏ j, (A j + B j * sgn ((y ᵥ* H) j)) = ∏ j, (B j * sgn ((y ᵥ* H) j) + A j) :=
          Finset.prod_congr rfl fun j _ => add_comm _ _
      _ = ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, (∏ j ∈ t, B j * sgn ((y ᵥ* H) j)) *
            ∏ j ∈ Finset.univ \ t, A j := Finset.prod_add _ _ _
      _ = ∑ t : Finset (Fin n), (∏ j ∈ t, B j * sgn ((y ᵥ* H) j)) *
            ∏ j ∈ Finset.univ \ t, A j := by rw [Finset.powerset_univ]
      _ = _ := by
        symm
        refine Fintype.sum_equiv ⟨supp, indicator, aux_supp_ind, aux_ind_supp⟩ _ _ (fun c => ?_)
        show _ = (∏ j ∈ supp c, B j * sgn ((y ᵥ* H) j)) * ∏ j ∈ Finset.univ \ supp c, A j
        rw [Finset.prod_mul_distrib, ← aux_sgn_sum, aux_sum_supp, ← Finset.compl_eq_univ_sdiff]
        unfold character
        rw [← Matrix.dotProduct_mulVec, dotProduct_comm]
        ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ c : F2Vec n, ∑ y : F2Vec m, ((∏ j ∈ supp c, B j) * ∏ j ∈ (supp c)ᶜ, A j) * character (H *ᵥ c) y
      = ((∏ j ∈ supp c, B j) * ∏ j ∈ (supp c)ᶜ, A j) * (if H *ᵥ c = 0 then (2:ℂ)^m else 0) := by
    intro c; rw [← Finset.mul_sum, aux_orth]
  simp_rw [h2]
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> ring

lemma aux_exp (θ : ℝ) (t : ZMod 2) :
    Complex.exp (Complex.I * (θ : ℂ) * sgn t) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) * sgn t := by
  unfold sgn
  split_ifs
  · rw [mul_one, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  · have : Complex.I * (θ : ℂ) * -1 = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring

lemma aux_perj (θ : ℝ) (hc : Real.cos (2 * θ) ≠ 0) (a b t : ZMod 2) :
    Complex.exp (Complex.I * (θ : ℂ) * sgn (a + t)) * Complex.exp (Complex.I * (θ : ℂ) * sgn (b + t))
      = (Real.cos (2 * θ) : ℂ) ^ (if a + b = 0 then 1 else 0 : ℕ) +
        (Real.cos (2 * θ) : ℂ) ^ (if a + b = 0 then 1 else 0 : ℕ) *
          (Complex.I * (Real.tan (2 * θ) : ℂ) * sgn a * ((if a + b = 0 then 1 else 0 : ℕ) : ℂ)) * sgn t := by
  rw [aux_exp, aux_exp, aux_sgn_add, aux_sgn_add]
  have hσ := aux_sgn_sq t
  have hc' : (Real.cos (2 * θ) : ℂ) ≠ 0 := by exact_mod_cast hc
  have h2c : (Real.cos (2 * θ) : ℂ) = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 := by
    rw [Real.cos_two_mul']; push_cast; ring
  have h2s : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    rw [Real.sin_two_mul]; push_cast; ring
  have htan : (Real.tan (2 * θ) : ℂ) * (Real.cos (2 * θ) : ℂ) = (Real.sin (2 * θ) : ℂ) := by
    rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]; field_simp
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hs1 : sgn (1 : ZMod 2) = -1 := by simp [sgn, h10]
  have hs0 : sgn (0 : ZMod 2) = 1 := by simp [sgn]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hI' : Complex.I ^ 2 = -1 := Complex.I_sq
  generalize (Real.cos (2 * θ) : ℂ) = C2 at *
  generalize (Real.sin (2 * θ) : ℂ) = S2 at *
  generalize (Real.tan (2 * θ) : ℂ) = T2 at *
  generalize (Real.cos θ : ℂ) = c at *
  generalize (Real.sin θ : ℂ) = s at *
  generalize sgn t = σ at *
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
    simp [h11, h10, hs1, hs0]
  · linear_combination s^2*σ^2 * hI' - s^2 * hσ - h2c - Complex.I*σ * htan - Complex.I*σ * h2s
  · linear_combination (-s^2*σ^2) * hI' + s^2 * hσ + hcs
  · linear_combination (-s^2*σ^2) * hI' + s^2 * hσ + hcs
  · linear_combination s^2*σ^2 * hI' - s^2 * hσ - h2c + Complex.I*σ * htan + Complex.I*σ * h2s

end Aux

theorem solution {n mX mZ k : ℕ} (C : CoherentZThreshold.CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) :
    ∀ (α β : CoherentZThreshold.F2Vec k) (x : CoherentZThreshold.F2Vec mX),
      CoherentZThreshold.gConv C θ α β x = (CoherentZThreshold.Cmu C θ (α + β) x : ℂ) * CoherentZThreshold.Xi C θ α (α + β) x := by
  intro α β x
  have hc : ∀ j, Real.cos (2 * θ j) ≠ 0 := by
    intro j
    have h := hθ j
    rw [abs_lt] at h
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · linarith [h.1]
    · linarith [h.2]
  set A : Fin n → ℂ := fun j => (Real.cos (2 * θ j) : ℂ) ^ (CoherentZThreshold.Iind C (α + β) j x) with hA
  set W : Fin n → ℂ := fun j => Complex.I * (Real.tan (2 * θ j) : ℂ) * CoherentZThreshold.sgn ((α ᵥ* C.OX) j) *
      (CoherentZThreshold.Iind C (α + β) j x : ℂ) with hW
  have hfp : ∀ y : CoherentZThreshold.F2Vec mX,
      CoherentZThreshold.fPhase C θ α y * CoherentZThreshold.fPhase C θ β (x + y)
        = ∏ j, (A j + (A j * W j) * CoherentZThreshold.sgn ((y ᵥ* C.HX) j)) := by
    intro y
    unfold CoherentZThreshold.fPhase CoherentZThreshold.Utheta
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have ha : (α ᵥ* C.OX + y ᵥ* C.HX) j = (α ᵥ* C.OX) j + (y ᵥ* C.HX) j := rfl
    have hb : (β ᵥ* C.OX + (x + y) ᵥ* C.HX) j
        = ((β ᵥ* C.OX) j + (x ᵥ* C.HX) j) + (y ᵥ* C.HX) j := by
      simp [Matrix.add_vecMul, add_assoc]
    have he : ((α + β) ᵥ* C.OX + x ᵥ* C.HX) j
        = (α ᵥ* C.OX) j + ((β ᵥ* C.OX) j + (x ᵥ* C.HX) j) := by
      simp [Matrix.add_vecMul, add_assoc]
    rw [ha, hb, aux_perj (θ j) (hc j)]
    simp only [hA, hW, CoherentZThreshold.Iind, he]
  unfold CoherentZThreshold.gConv CoherentZThreshold.conv
  rw [Finset.sum_congr rfl (fun y _ => hfp y), aux_key]
  have hC : ((CoherentZThreshold.Cmu C θ (α + β) x : ℝ) : ℂ) = ∏ j, A j := by
    unfold CoherentZThreshold.Cmu; rw [Complex.ofReal_prod]; simp only [Complex.ofReal_pow]; rfl
  rw [hC, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  unfold CoherentZThreshold.Xi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hAA := Finset.prod_mul_prod_compl (CoherentZThreshold.supp c) A
  rw [Finset.prod_mul_distrib]
  linear_combination (∏ j ∈ CoherentZThreshold.supp c, W j) * hAA
