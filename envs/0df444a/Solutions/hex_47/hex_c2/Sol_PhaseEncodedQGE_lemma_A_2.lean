-- Prove2me | solution 1 for PhaseEncodedQGE.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-29T02:59:58.962074+00:00
-- url     : https://prove2.me/submissions/7e265267-64cf-4939-8b0f-e4cd3d1fc5a4

import Mathlib
import Definitions.hex_8b.hex_6f.Def_PhaseEncodedQGE_Circuit

set_option autoImplicit false
open PhaseEncodedQGE Matrix

lemma edge_flip {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) (i : Fin n) :
    edgePhase G γ (PhaseEncodedQGE.flip x i) =
      edgePhase G γ x * Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) := by
  classical
  have key : ∀ e : Fin n × Fin n, e.1 < e.2 →
      spin (PhaseEncodedQGE.flip x i) e.1 * spin (PhaseEncodedQGE.flip x i) e.2 =
        spin x e.1 * spin x e.2 - 2 * spin x i * (if e.1 = i then spin x e.2 else 0)
          - 2 * spin x i * (if e.2 = i then spin x e.1 else 0) := by
    rintro ⟨u, v⟩ huv
    simp only at huv ⊢
    have hne : u ≠ v := ne_of_lt huv
    by_cases hu : u = i
    · subst hu
      have hv : v ≠ u := fun h => hne h.symm
      simp only [spin, PhaseEncodedQGE.flip, Function.update_self, Function.update_of_ne hv,
        if_true, if_neg hv]
      cases x u <;> cases x v <;> simp
    · by_cases hv : v = i
      · subst hv
        simp only [spin, PhaseEncodedQGE.flip, Function.update_self, Function.update_of_ne hu,
          if_true, if_neg hu]
        cases x u <;> cases x v <;> simp
      · simp only [spin, PhaseEncodedQGE.flip, Function.update_of_ne hu, Function.update_of_ne hv,
          if_neg hu, if_neg hv]
        ring
  set F := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)
  have hsum : ∑ e ∈ F, ((if e.1 = i then spin x e.2 else 0) + (if e.2 = i then spin x e.1 else 0))
      = spinSum G x i := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [spinSum, nbrs]
    have h1 : ∀ u v : Fin n, (if u < v ∧ G.Adj u v then
        ((if u = i then spin x v else 0) + (if v = i then spin x u else 0)) else 0) =
        (if u = i then (if i < v ∧ G.Adj i v then spin x v else 0) else 0) +
        (if v = i then (if u < i ∧ G.Adj u i then spin x u else 0) else 0) := by
      intro u v
      by_cases hu : u = i <;> by_cases hv : v = i <;> subst_vars <;> simp_all
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_add_distrib]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : G.Adj i v
    · have : i ≠ v := G.ne_of_adj hv
      rcases lt_or_gt_of_ne this with h | h
      · simp [hv, h, not_lt.mpr h.le, hv.symm]
      · simp [hv, h, not_lt.mpr h.le, hv.symm]
    · have : ¬ G.Adj v i := fun h => hv h.symm
      simp [hv, this]
  unfold edgePhase
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [Finset.sum_congr rfl (fun e he => by
    rw [key e (Finset.mem_filter.mp he).2.1])]
  rw [← hsum]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  ring

lemma prep_flip {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) (η : ℝ)
    (hc : Real.cos (η / 2) ≠ 0) (hs : Real.sin (η / 2) ≠ 0) (i : Fin n) (x : Outcome n) :
    degPrep G η (PhaseEncodedQGE.flip x i) = degPrep G η x *
      (-Complex.I * (spin x i : ℂ) * (Real.tan (η / 2) : ℂ) ^ (spin x i)) ∧ degPrep G η x ≠ 0 := by
  classical
  have : Nonempty (Fin n) := ⟨i⟩
  have hmax : maxDegree G = 3 := by
    unfold maxDegree
    have : degree G = fun _ => 3 := funext hG
    rw [this]; exact Finset.sup_const Finset.univ_nonempty 3
  set a : Bool → ℂ := fun b => if b then -Complex.I * (Real.sin (η / 2) : ℂ) else (Real.cos (η / 2) : ℂ)
    with ha
  have hrep : ∀ y : Outcome n, degPrep G η y = ∏ v, a (y v) := by
    intro y
    unfold degPrep
    refine Finset.prod_congr rfl (fun v _ => ?_)
    rw [hG v, hmax]
    have : η * ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = η := by push_cast; field_simp
    rw [this]
    cases y v <;> simp [a, rot, pauli, QAlgorithms.pauliX]
  have hc' : (Real.cos (η / 2) : ℂ) ≠ 0 := by exact_mod_cast hc
  have hs' : (Real.sin (η / 2) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hane : ∀ b, a b ≠ 0 := by
    intro b; cases b
    · simpa [a] using hc'
    · simp only [a, if_true]; exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hs'
  have hR : a (!x i) = a (x i) *
      (-Complex.I * (spin x i : ℂ) * (Real.tan (η / 2) : ℂ) ^ (spin x i)) := by
    rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
    simp only [a]
    generalize (Real.sin (η / 2) : ℂ) = S at hs' ⊢
    generalize (Real.cos (η / 2) : ℂ) = C at hc' ⊢
    cases hxi : x i
    · simp only [spin, hxi, Bool.not_false, if_true, Bool.false_eq_true, if_false]
      simp only [Int.cast_one, zpow_one]
      field_simp
    · simp only [spin, hxi, Bool.not_true, if_true, Bool.false_eq_true, if_false]
      simp only [Int.cast_neg, Int.cast_one, _root_.zpow_neg_one, inv_div]
      field_simp
      ring_nf
      simp [Complex.I_sq]
  refine ⟨?_, ?_⟩
  · rw [hrep, hrep, Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i (fun v => a (x v))]
    have hrest : ∏ v ∈ ({i}ᶜ : Finset (Fin n)), a (PhaseEncodedQGE.flip x i v) =
        ∏ v ∈ ({i}ᶜ : Finset (Fin n)), a (x v) := by
      refine Finset.prod_congr rfl (fun v hv => ?_)
      have : v ≠ i := by simpa using hv
      simp [PhaseEncodedQGE.flip, Function.update_of_ne this]
    rw [hrest]
    simp only [PhaseEncodedQGE.flip, Function.update_self]
    rw [hR]; ring
  · rw [hrep]; exact Finset.prod_ne_zero_iff.mpr (fun v _ => hane _)

lemma edge_ne {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) : edgePhase G γ x ≠ 0 := by
  unfold edgePhase
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Complex.exp_ne_zero _)

lemma siteX {n : ℕ} (ϕ : Outcome n → ℂ) (i : Fin n) (x : Outcome n) :
    (site (pauli .X) i *ᵥ ϕ) x = ϕ (PhaseEncodedQGE.flip x i) := by
  simp only [mulVec, dotProduct, site, Matrix.of_apply]
  rw [Finset.sum_eq_single (PhaseEncodedQGE.flip x i)]
  · have hagree : ∀ j, j ≠ i → x j = PhaseEncodedQGE.flip x i j := by
      intro j hj; simp [PhaseEncodedQGE.flip, Function.update_of_ne hj]
    rw [if_pos hagree]
    simp only [PhaseEncodedQGE.flip, Function.update_self, pauli, QAlgorithms.pauliX, Matrix.of_apply]
    cases x i <;> simp
  · intro y _ hy
    by_cases hag : ∀ j, j ≠ i → x j = y j
    · have hyi : y i = x i := by
        by_contra hne
        apply hy
        funext j
        by_cases hj : j = i
        · subst hj; simp only [PhaseEncodedQGE.flip, Function.update_self]
          cases hx : x j <;> cases hy' : y j <;> simp_all
        · simp [PhaseEncodedQGE.flip, Function.update_of_ne hj, hag j hj]
      simp [pauli, QAlgorithms.pauliX, hyi]
    · rw [if_neg hag]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) (hG : IsCubic G) (η γ : ℝ)
    (hc : Real.cos (η / 2) ≠ 0) (hs : Real.sin (η / 2) ≠ 0) (r : ℕ) (i : Fin n) (x : Outcome n) :
    (∀ b ∈ Finset.Icc 1 r,
      ((edgeMat G γ ^ (r - b) * site (pauli .X) i) *ᵥ (edgeMat G γ ^ b *ᵥ degPrep G η)) x /
          preMixer (degPrep G η) r G γ x =
        -Complex.I * (spin x i : ℂ) * (Real.tan (η / 2) : ℂ) ^ (spin x i) *
          Complex.exp (Complex.I * (b : ℂ) * γ * (spin x i : ℂ) * (spinSum G x i : ℂ))) ∧
    -Complex.I * (spin x i : ℂ) * (Real.tan (η / 2) : ℂ) ^ (spin x i) *
        Complex.exp (Complex.I * ((1 : ℕ) : ℂ) * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) =
      preMixer (degPrep G η) 1 G γ (PhaseEncodedQGE.flip x i) / preMixer (degPrep G η) 1 G γ x := by
  obtain ⟨hp, hp0⟩ := prep_flip G hG η hc hs i x
  set R := -Complex.I * (spin x i : ℂ) * (Real.tan (η / 2) : ℂ) ^ (spin x i) with hRdef
  set Q := Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) with hQ
  have hE0 := edge_ne G γ x
  refine ⟨?_, ?_⟩
  · intro b hb
    have hbr : b ≤ r := (Finset.mem_Icc.mp hb).2
    rw [← Matrix.mulVec_mulVec, edgeMat, Matrix.diagonal_pow, Matrix.diagonal_pow,
      Matrix.mulVec_diagonal, siteX, Matrix.mulVec_diagonal]
    simp only [Pi.pow_apply]
    unfold preMixer
    rw [edge_flip, hp, ← hQ]
    have hexp : Complex.exp (Complex.I * (b : ℂ) * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) = Q ^ b := by
      rw [hQ, ← Complex.exp_nat_mul]; congr 1; ring
    rw [hexp]
    have h0 : edgePhase G γ x ^ r * degPrep G η x ≠ 0 := mul_ne_zero (pow_ne_zero _ hE0) hp0
    rw [show edgePhase G γ x ^ (r - b) * ((edgePhase G γ x * Q) ^ b * (degPrep G η x * R)) =
        (edgePhase G γ x ^ (r - b) * edgePhase G γ x ^ b * degPrep G η x) * (R * Q ^ b) by ring,
      pow_sub_mul_pow _ hbr, mul_div_cancel_left₀ _ h0]
  · unfold preMixer
    rw [edge_flip, hp, ← hQ, pow_one, pow_one]
    have h0 : edgePhase G γ x * degPrep G η x ≠ 0 := mul_ne_zero hE0 hp0
    rw [show edgePhase G γ x * Q * (degPrep G η x * R) = (edgePhase G γ x * degPrep G η x) * (R * Q) by ring,
      mul_div_cancel_left₀ _ h0, hQ, Nat.cast_one, mul_one]
