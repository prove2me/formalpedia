-- Prove2me | solution 1 for QuditUnruh.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:45:29.687151+00:00
-- url     : https://prove2.me/submissions/dfd6074c-370d-4a8c-af66-644c994623f8

import Mathlib
import Definitions.hex_e0.hex_00.Def_QuditUnruh_Channel
import Definitions.hex_cc.hex_fa.Def_QuditUnruh_UnruhCloner
import Definitions.hex_ea.hex_84.Def_QuditUnruh_Lemma9Kraus

open QuditUnruh

/-- per-coordinate factor -/
noncomputable def fac {d : ℕ} (p a q b j : Fin d) (x : Fin 4) : ℂ :=
  (if j = p then Complex.I ^ (x : ℕ) else 1) *
  (if j = a then star (Complex.I ^ (x : ℕ)) * (-1) ^ (x : ℕ) else 1) *
  (if j = q then star (Complex.I ^ (x : ℕ)) else 1) *
  (if j = b then Complex.I ^ (x : ℕ) * (-1) ^ (x : ℕ) else 1)

lemma fac_sum_aux (P A Q B : Prop) [Decidable P] [Decidable A] [Decidable Q] [Decidable B] :
    ∑ x : Fin 4, ((if P then Complex.I ^ (x : ℕ) else 1) *
      (if A then star (Complex.I ^ (x : ℕ)) * (-1) ^ (x : ℕ) else 1) *
      (if Q then star (Complex.I ^ (x : ℕ)) else 1) *
      (if B then Complex.I ^ (x : ℕ) * (-1) ^ (x : ℕ) else 1)) =
      if (if P then 1 else 0) + (if A then 1 else 0) =
         (if Q then 1 else 0) + (if B then (1:ℕ) else 0) then 4 else 0 := by
  simp only [Fin.sum_univ_four]
  by_cases h1 : P <;> by_cases h2 : A <;> by_cases h3 : Q <;> by_cases h4 : B <;>
    simp [h1, h2, h3, h4, pow_succ, Complex.ext_iff] <;> norm_num

lemma fac_sum {d : ℕ} (p a q b j : Fin d) :
    ∑ x : Fin 4, fac p a q b j x =
      if (if j = p then 1 else 0) + (if j = a then 1 else 0) =
         (if j = q then 1 else 0) + (if j = b then (1:ℕ) else 0) then 4 else 0 :=
  fac_sum_aux _ _ _ _

lemma fac_zero {d : ℕ} (p a q b j : Fin d) : fac p a q b j 0 = 1 := by
  simp [fac]

lemma cnt_comb {d : ℕ} (p a q b : Fin (d+1))
    (h : ∀ j : Fin d, (if j.succ = p then 1 else 0) + (if j.succ = a then 1 else 0) =
         (if j.succ = q then 1 else 0) + (if j.succ = b then (1:ℕ) else 0)) :
    (p = q ∧ a = b) ∨ (p = b ∧ a = q) := by
  have hall : ∀ j : Fin (d+1), (if j = p then 1 else 0) + (if j = a then 1 else 0) =
         (if j = q then 1 else 0) + (if j = b then (1:ℕ) else 0) := by
    have htot : ∀ x y : Fin (d+1), ∑ j : Fin (d+1), ((if j = x then 1 else 0) + (if j = y then (1:ℕ) else 0)) = 2 := by
      intro x y; simp [Finset.sum_add_distrib]
    have e1 := htot p a
    have e2 := htot q b
    rw [Fin.sum_univ_succ] at e1 e2
    have hs : ∑ i : Fin d, ((if i.succ = p then 1 else 0) + (if i.succ = a then (1:ℕ) else 0)) =
        ∑ i : Fin d, ((if i.succ = q then 1 else 0) + (if i.succ = b then (1:ℕ) else 0)) :=
      Finset.sum_congr rfl (fun i _ => h i)
    intro j
    refine Fin.cases ?_ (fun i => h i) j
    omega
  have hp := hall p; have ha := hall a; have hq := hall q; have hb := hall b
  by_cases e1 : p = q <;> by_cases e2 : a = b <;> by_cases e3 : p = b <;> by_cases e4 : a = q <;>
    by_cases e5 : p = a <;> by_cases e6 : q = b <;>
    simp_all [eq_comm]

lemma key_prod {d : ℕ} (p a q b : Fin (d+1)) :
    ∑ n : Lemma9Vec (d+1), ∏ j, fac p a q b j (n.1 j) =
      if (p = q ∧ a = b) ∨ (p = b ∧ a = q) then (4:ℂ) ^ d else 0 := by
  classical
  let P : (Fin (d+1) → Fin 4) → Prop := fun n => ∀ j : Fin (d+1), (j : ℕ) = 0 → n j = 0
  have h1 : ∑ n : Lemma9Vec (d+1), ∏ j, fac p a q b j (n.1 j) =
      ∑ n ∈ Finset.univ.filter P, ∏ j, fac p a q b j (n j) := by
    rw [Finset.sum_subtype (p := fun n : Fin (d+1) → Fin 4 => ∀ j : Fin (d+1), (j:ℕ) = 0 → n j = 0)
      (Finset.univ.filter P) (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, P])]
  let h : Fin (d+1) → Fin 4 → ℂ := fun j x =>
    if j = 0 then (if x = 0 then 1 else 0) else fac p a q b j x
  have h2 : ∀ n : Fin (d+1) → Fin 4,
      (if P n then ∏ j, fac p a q b j (n j) else 0) = ∏ j, h j (n j) := by
    intro n
    by_cases hP : P n
    · rw [if_pos hP]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      by_cases hj : j = 0
      · subst hj
        have := hP 0 rfl
        simp [h, this, fac_zero]
      · simp [h, hj]
    · rw [if_neg hP]
      simp only [P, not_forall] at hP
      obtain ⟨j, hj, hn⟩ := hP
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by obtain rfl := Fin.val_eq_zero_iff.mp hj; simp [h, hn])).symm
  rw [h1, Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun n _ => h2 n)]
  rw [← Fintype.prod_sum]
  rw [Fin.prod_univ_succ]
  have h0 : ∑ x : Fin 4, h 0 x = 1 := by simp [h]
  have hs : ∀ i : Fin d, ∑ x : Fin 4, h i.succ x = ∑ x : Fin 4, fac p a q b i.succ x := by
    intro i; simp [h, Fin.succ_ne_zero]
  rw [h0, one_mul]
  simp_rw [hs, fac_sum]
  split_ifs with hc
  · rw [Finset.prod_eq_pow_card (b := 4)]
    · simp
    · intro i _
      rw [if_pos]
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · omega
  · by_contra hne
    apply hc
    apply cnt_comb
    intro j
    by_contra hj
    exact hne (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg hj]))

lemma fac_prod {d : ℕ} (p a q b : Fin d) (x : Fin d → Fin 4) :
    ∏ j, fac p a q b j (x j) =
      Complex.I ^ (x p : ℕ) * (star (Complex.I ^ (x a : ℕ)) * (-1) ^ (x a : ℕ)) *
        star (Complex.I ^ (x q : ℕ)) * (Complex.I ^ (x b : ℕ) * (-1) ^ (x b : ℕ)) := by
  simp only [fac, Finset.prod_mul_distrib]
  simp [Finset.prod_ite_eq']

lemma rank_eq_one_of {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (u v : Fin d → ℂ)
    (hM : M = Matrix.vecMulVec u v) (i j : Fin d) (h : M i j ≠ 0) : M.rank = 1 := by
  apply le_antisymm
  · rw [hM]; exact Matrix.rank_vecMulVec_le u v
  · by_contra hlt
    rw [not_le] at hlt
    have h0 : M.rank = 0 := by omega
    rw [Matrix.rank, Submodule.finrank_eq_zero] at h0
    apply h
    have : M.mulVecLin (Pi.single j 1) ∈ LinearMap.range M.mulVecLin := LinearMap.mem_range_self _ _
    rw [h0, Submodule.mem_bot] at this
    have := congrFun this i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using this

lemma single_add_iff {d : ℕ} (p a q b : Fin d) :
    (Pi.single p 1 + Pi.single a 1 : Fin d → ℕ) = Pi.single q 1 + Pi.single b 1 ↔
      (p = q ∧ a = b) ∨ (p = b ∧ a = q) := by
  constructor
  · intro h
    have hp := congrFun h p; have ha := congrFun h a; have hq := congrFun h q; have hb := congrFun h b
    simp only [Pi.add_apply, Pi.single_apply] at hp ha hq hb
    by_cases e1 : p = q <;> by_cases e2 : a = b <;> by_cases e3 : p = b <;> by_cases e4 : a = q <;>
      by_cases e5 : p = a <;> by_cases e6 : q = b <;>
      simp_all [eq_comm]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

lemma kraus_inl {d : ℕ} (j p a : Fin d) :
    lemma9Kraus d (Sum.inl j) p a =
      if p = j ∧ a = j then ((Real.sqrt ((d : ℝ) + 1))⁻¹ : ℂ) else 0 := by
  simp [lemma9Kraus]

lemma kraus_inr {d : ℕ} (n : Lemma9Vec d) (p a : Fin d) :
    lemma9Kraus d (Sum.inr n) p a =
      ((Real.sqrt ((4 : ℝ) ^ (d - 1) * ((d : ℝ) + 1)))⁻¹ : ℂ) *
        (Complex.I ^ (n.1 p : ℕ) * (star (Complex.I ^ (n.1 a : ℕ)) * (-1) ^ (n.1 a : ℕ))) := by
  simp only [lemma9Kraus, sigmaZ, psiVec, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.vecMulVec_apply, smul_eq_mul, Pi.star_apply]
  ring

lemma sq_inv_sqrt (x : ℝ) (hx : 0 ≤ x) :
    ((Real.sqrt x)⁻¹ : ℂ) * star ((Real.sqrt x)⁻¹ : ℂ) = ((x : ℂ))⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hx]

/-- coefficient of the Kraus sum -/
lemma coef_rhs (d : ℕ) (p a q b : Fin (d+1)) :
    ∑ i, lemma9Kraus (d+1) i p a * star (lemma9Kraus (d+1) i q b) =
      ((if p = a ∧ q = a ∧ b = a then 1 else 0) +
        (if (p = q ∧ a = b) ∨ (p = b ∧ a = q) then 1 else 0)) / ((d : ℂ) + 2) := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ j, lemma9Kraus (d+1) (Sum.inl j) p a * star (lemma9Kraus (d+1) (Sum.inl j) q b) =
      (if p = a ∧ q = a ∧ b = a then 1 else 0) / ((d : ℂ) + 2) := by
    simp only [kraus_inl]
    have e : ∀ j : Fin (d+1), ((if p = j ∧ a = j then ((Real.sqrt (((d+1 : ℕ) : ℝ) + 1))⁻¹ : ℂ) else 0) *
        star (if q = j ∧ b = j then ((Real.sqrt (((d+1 : ℕ) : ℝ) + 1))⁻¹ : ℂ) else 0)) =
        if j = a then (if p = a ∧ q = a ∧ b = a then 1 else 0) / ((d : ℂ) + 2) else 0 := by
      intro j
      rw [apply_ite star, star_zero]
      by_cases hja : j = a
      · subst hja
        by_cases hc : p = j ∧ q = j ∧ b = j
        · obtain ⟨rfl, rfl, rfl⟩ := hc
          simp only [and_self, if_true]
          rw [sq_inv_sqrt _ (by positivity)]
          push_cast; ring
        · rw [if_neg hc, if_pos rfl, zero_div]
          by_cases h1 : p = j <;> by_cases h2 : q = j <;> by_cases h3 : b = j <;> simp_all
      · rw [if_neg hja]
        by_cases h1 : a = j
        · exact absurd h1.symm hja
        · simp [h1, Ne.symm h1]
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_ite_eq']
    simp
  have h2 : ∑ n, lemma9Kraus (d+1) (Sum.inr n) p a * star (lemma9Kraus (d+1) (Sum.inr n) q b) =
      (if (p = q ∧ a = b) ∨ (p = b ∧ a = q) then 1 else 0) / ((d : ℂ) + 2) := by
    simp only [kraus_inr]
    have e : ∀ n : Lemma9Vec (d+1),
        ((Real.sqrt ((4 : ℝ) ^ (d + 1 - 1) * (((d+1 : ℕ) : ℝ) + 1)))⁻¹ : ℂ) *
          (Complex.I ^ (n.1 p : ℕ) * (star (Complex.I ^ (n.1 a : ℕ)) * (-1) ^ (n.1 a : ℕ))) *
        star (((Real.sqrt ((4 : ℝ) ^ (d + 1 - 1) * (((d+1 : ℕ) : ℝ) + 1)))⁻¹ : ℂ) *
          (Complex.I ^ (n.1 q : ℕ) * (star (Complex.I ^ (n.1 b : ℕ)) * (-1) ^ (n.1 b : ℕ)))) =
        (((4 : ℂ) ^ d * ((d : ℂ) + 2)))⁻¹ * ∏ j, fac p a q b j (n.1 j) := by
      intro n
      rw [fac_prod, star_mul]
      have hs := sq_inv_sqrt ((4 : ℝ) ^ (d + 1 - 1) * (((d+1 : ℕ) : ℝ) + 1)) (by positivity)
      have : ((((4 : ℝ) ^ (d + 1 - 1) * (((d+1 : ℕ) : ℝ) + 1)) : ℝ) : ℂ) = (4 : ℂ) ^ d * ((d : ℂ) + 2) := by
        push_cast; simp; ring
      rw [this] at hs
      rw [← hs]
      simp only [star_mul, star_pow, star_neg, star_one, Complex.star_def, Complex.conj_I,
        Complex.conj_conj]
      ring
    rw [Finset.sum_congr rfl (fun n _ => e n), ← Finset.mul_sum, key_prod]
    split_ifs
    · field_simp
    · simp
  rw [h1, h2, add_div]

lemma coef_tp (d : ℕ) (a b : Fin (d+1)) :
    ∑ i, ∑ k, star (lemma9Kraus (d+1) i k a) * lemma9Kraus (d+1) i k b =
      if a = b then 1 else 0 := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ j, ∑ k, star (lemma9Kraus (d+1) (Sum.inl j) k a) * lemma9Kraus (d+1) (Sum.inl j) k b =
      (if a = b then 1 else 0) / ((d : ℂ) + 2) := by
    simp only [kraus_inl]
    have e : ∀ j k : Fin (d+1), star (if k = j ∧ a = j then ((Real.sqrt (((d+1 : ℕ) : ℝ) + 1))⁻¹ : ℂ) else 0) *
        (if k = j ∧ b = j then ((Real.sqrt (((d+1 : ℕ) : ℝ) + 1))⁻¹ : ℂ) else 0) =
        if k = j then (if j = a then (if a = b then 1 else 0) / ((d : ℂ) + 2) else 0) else 0 := by
      intro j k
      rw [apply_ite star, star_zero]
      by_cases hk : k = j
      · subst hk
        by_cases ha : a = k <;> by_cases hb : b = k
        · subst ha; subst hb
          simp only [and_self, if_true]
          rw [mul_comm, sq_inv_sqrt _ (by positivity)]
          push_cast; ring
        · subst ha; simp [hb, Ne.symm hb]
        · simp [ha, Ne.symm ha]
        · simp [ha, Ne.symm ha]
      · simp [hk]
    simp_rw [e]
    simp [Finset.sum_ite_eq']
  have h2 : ∑ n, ∑ k, star (lemma9Kraus (d+1) (Sum.inr n) k a) * lemma9Kraus (d+1) (Sum.inr n) k b =
      (if a = b then ((d : ℂ) + 1) else 0) / ((d : ℂ) + 2) := by
    simp only [kraus_inr]
    have hs := sq_inv_sqrt ((4 : ℝ) ^ (d + 1 - 1) * (((d+1 : ℕ) : ℝ) + 1)) (by positivity)
    have h4 : ((((4 : ℝ) ^ (d + 1 - 1) * (((d+1 : ℕ) : ℝ) + 1)) : ℝ) : ℂ) = (4 : ℂ) ^ d * ((d : ℂ) + 2) := by
      push_cast; simp; ring
    rw [h4] at hs
    have e : ∀ n : Lemma9Vec (d+1), ∀ k : Fin (d+1),
        star (((Real.sqrt ((4 : ℝ) ^ (d + 1 - 1) * (((d+1 : ℕ) : ℝ) + 1)))⁻¹ : ℂ) *
          (Complex.I ^ (n.1 k : ℕ) * (star (Complex.I ^ (n.1 a : ℕ)) * (-1) ^ (n.1 a : ℕ)))) *
        (((Real.sqrt ((4 : ℝ) ^ (d + 1 - 1) * (((d+1 : ℕ) : ℝ) + 1)))⁻¹ : ℂ) *
          (Complex.I ^ (n.1 k : ℕ) * (star (Complex.I ^ (n.1 b : ℕ)) * (-1) ^ (n.1 b : ℕ)))) =
        (((4 : ℂ) ^ d * ((d : ℂ) + 2)))⁻¹ * ∏ j, fac 0 b 0 a j (n.1 j) := by
      intro n k
      rw [fac_prod, n.2 0 rfl, ← hs]
      have hk : star (Complex.I ^ (n.1 k : ℕ)) * Complex.I ^ (n.1 k : ℕ) = 1 := by
        rw [star_pow, ← mul_pow]; simp
      have hm : ∀ m : ℕ, star ((-1 : ℂ) ^ m) = (-1) ^ m := fun m => by
        rw [star_pow, star_neg, star_one]
      simp only [star_mul', star_star, Fin.val_zero, pow_zero, star_one, one_mul, mul_one, hm]
      linear_combination (star ((Real.sqrt ((4 : ℝ) ^ (d + 1 - 1) * (((d+1 : ℕ) : ℝ) + 1)))⁻¹ : ℂ) *
        ((Real.sqrt ((4 : ℝ) ^ (d + 1 - 1) * (((d+1 : ℕ) : ℝ) + 1)))⁻¹ : ℂ) *
        Complex.I ^ (n.1 a : ℕ) * (-1 : ℂ) ^ (n.1 a : ℕ) * star (Complex.I ^ (n.1 b : ℕ)) *
        (-1) ^ (n.1 b : ℕ)) * hk
    simp_rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, key_prod]
    have hd2 : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : d + 2 ≠ 0)
    by_cases hab : a = b
    · subst hab
      simp only [true_and, true_or, if_true]
      push_cast
      field_simp
    · rw [if_neg, if_neg hab]
      · simp
      · rintro (⟨-, h⟩ | ⟨h1, h2⟩)
        · exact hab h.symm
        · exact hab (h1.symm.trans h2.symm)
  rw [h1, h2]
  have hd2 : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : d + 2 ≠ 0)
  split_ifs <;> field_simp <;> ring

lemma Mk_two (d : ℕ) : (Mk (d+1) 2 : ℝ) = (d : ℝ) + 2 := by
  have : Mk (d+1) 2 = d + 2 := by
    simp only [Mk]
    rw [show 2 + (d+1) - 1 = (d+1) + 1 by omega, Nat.choose_succ_self_right]
  rw [this]; push_cast; ring

lemma coef_lhs (d : ℕ) (p q a b : Fin (d+1)) (e e' : Occ (d+1) (2-1))
    (he : (e : Fin (d+1) → ℕ) = Pi.single p 1) (he' : (e' : Fin (d+1) → ℕ) = Pi.single q 1) :
    ∑ n : Occ (d+1) 2, clonerV (d+1) 2 (n, e) a * star (clonerV (d+1) 2 (n, e') b) =
      ((if p = a ∧ q = a ∧ b = a then 1 else 0) +
        (if (p = q ∧ a = b) ∨ (p = b ∧ a = q) then 1 else 0)) / ((d : ℂ) + 2) := by
  classical
  set v : Fin (d+1) → ℕ := Pi.single p 1 + Pi.single a 1 with hv
  set w : Fin (d+1) → ℕ := Pi.single q 1 + Pi.single b 1 with hw
  set r : ℂ := ((Real.sqrt ((1 + ((Pi.single p 1 : Fin (d+1) → ℕ) a : ℝ)) / (Mk (d+1) 2 : ℝ)) : ℝ) : ℂ)
  set r' : ℂ := ((Real.sqrt ((1 + ((Pi.single q 1 : Fin (d+1) → ℕ) b : ℝ)) / (Mk (d+1) 2 : ℝ)) : ℝ) : ℂ)
  have hterm : ∀ n : Occ (d+1) 2, clonerV (d+1) 2 (n, e) a * star (clonerV (d+1) 2 (n, e') b) =
      (fun x : Fin (d+1) → ℕ => if v = x then (if v = w then r * star r' else 0) else 0) n.1 := by
    intro n
    simp only [clonerV, he, he']
    by_cases h1 : (n : Fin (d+1) → ℕ) = v
    · rw [hv] at h1
      rw [if_pos h1, if_pos h1.symm]
      by_cases h2 : v = w
      · rw [if_pos (h1.trans h2), if_pos h2]
      · rw [if_neg (fun h => h2 (h1.symm.trans h)), if_neg h2]; simp
    · rw [if_neg h1, if_neg (Ne.symm h1)]; simp
  rw [Finset.sum_congr rfl (fun n _ => hterm n)]
  rw [Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple (d+1) 2)
    (fun x : Fin (d+1) → ℕ => if v = x then (if v = w then r * star r' else 0) else 0)]
  rw [Finset.sum_ite_eq]
  have hmem : v ∈ Finset.Nat.antidiagonalTuple (d+1) 2 := by
    rw [Finset.Nat.mem_antidiagonalTuple, hv]
    simp [Finset.sum_add_distrib]
  rw [if_pos hmem]
  have hd2 : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : d + 2 ≠ 0)
  by_cases hC : (p = q ∧ a = b) ∨ (p = b ∧ a = q)
  · rw [if_pos ((single_add_iff p a q b).2 hC), if_pos hC]
    have hrr : r * star r' = ((1 + ((Pi.single p 1 : Fin (d+1) → ℕ) a : ℝ)) / (Mk (d+1) 2 : ℝ) : ℝ) := by
      have hr' : r' = r := by
        rcases hC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · simp only [r, r', Pi.single_apply]
          by_cases h : a = p
          · subst h; rfl
          · rw [if_neg h, if_neg (Ne.symm h)]
      rw [hr', Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by positivity)]
    rw [hrr, Mk_two]
    rcases hC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases h : a = p
      · subst h; simp
      · simp [Pi.single_apply, h, Ne.symm h]
    · by_cases h : a = p
      · subst h; simp
      · simp [Pi.single_apply, h, Ne.symm h]
  · rw [if_neg (fun h => hC ((single_add_iff p a q b).1 h)), if_neg hC, if_neg]
    · simp
    · rintro ⟨rfl, rfl, rfl⟩; exact hC (Or.inl ⟨rfl, rfl⟩)

theorem solution (d : ℕ) (hd : 2 ≤ d) :
    (∀ i, (lemma9Kraus d i).rank = 1) ∧
    (∀ (ρ : Matrix (Fin d) (Fin d) ℂ) (e e' : Occ d (2 - 1)) (p q : Fin d),
        (e : Fin d → ℕ) = Pi.single p 1 → (e' : Fin d → ℕ) = Pi.single q 1 →
          chanE (clonerV d 2) ρ e e' =
            (∑ i, lemma9Kraus d i * ρ * (lemma9Kraus d i).conjTranspose) p q) ∧
    ∑ i, (lemma9Kraus d i).conjTranspose * lemma9Kraus d i = 1 := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro (j | n)
    · refine rank_eq_one_of _ (fun p => if p = j then ((Real.sqrt (((d+1 : ℕ) : ℝ) + 1))⁻¹ : ℂ) else 0)
        (fun a => if a = j then 1 else 0) ?_ j j ?_
      · ext p a
        rw [kraus_inl, Matrix.vecMulVec_apply]
        by_cases h1 : p = j <;> by_cases h2 : a = j <;> simp [h1, h2]
      · rw [kraus_inl]; simp only [and_self, if_true]
        apply inv_ne_zero
        rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
        positivity
    · refine rank_eq_one_of _
        (fun p => ((Real.sqrt ((4 : ℝ) ^ (d + 1 - 1) * (((d+1 : ℕ) : ℝ) + 1)))⁻¹ : ℂ) *
          Complex.I ^ (n.1 p : ℕ))
        (fun a => star (Complex.I ^ (n.1 a : ℕ)) * (-1) ^ (n.1 a : ℕ)) ?_ 0 0 ?_
      · ext p a
        rw [kraus_inr, Matrix.vecMulVec_apply]
        ring
      · rw [kraus_inr, n.2 0 rfl]
        simp only [Fin.val_zero, pow_zero, star_one, mul_one]
        apply inv_ne_zero
        rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
        positivity
  · intro ρ e e' p q he he'
    have lhs : chanE (clonerV (d+1) 2) ρ e e' = ∑ a, ∑ b,
        (∑ n : Occ (d+1) 2, clonerV (d+1) 2 (n, e) a * star (clonerV (d+1) 2 (n, e') b)) * ρ a b := by
      simp only [chanE, tsum_fintype, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      refine Finset.sum_congr rfl (fun n _ => ?_)
      ring
    have rhs : (∑ i, lemma9Kraus (d+1) i * ρ * (lemma9Kraus (d+1) i).conjTranspose) p q = ∑ a, ∑ b,
        (∑ i, lemma9Kraus (d+1) i p a * star (lemma9Kraus (d+1) i q b)) * ρ a b := by
      have hi : ∀ K : Matrix (Fin (d+1)) (Fin (d+1)) ℂ, (K * ρ * K.conjTranspose) p q =
          ∑ a, ∑ b, K p a * star (K q b) * ρ a b := by
        intro K
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        ring
      rw [Matrix.sum_apply]
      simp_rw [hi]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.sum_mul]
    rw [lhs, rhs]
    simp only [coef_lhs d p q _ _ e e' he he', coef_rhs]
  · ext a b
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    exact coef_tp d a b
