-- Prove2me | solution 1 for DepolGaussian.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:20:11.275583+00:00
-- url     : https://prove2.me/submissions/20afafb0-b123-42fd-8428-68e9814f4e42

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits
import Theorems.hex_6e.hex_31.Thm_DepolGaussian_proposition_II_7

set_option autoImplicit false

open scoped ComplexConjugate

open DepolGaussian

namespace W64T2

open Matrix

lemma tpow_vecMulVec (u v : Fin 2 → ℂ) (n : ℕ) :
    tpow (vecMulVec u (star v)) n =
      vecMulVec (fun x : Fin n → Fin 2 => ∏ i, u (x i)) (star (fun y : Fin n → Fin 2 => ∏ i, v (y i))) := by
  ext x y
  simp only [tpow, vecMulVec_apply, Pi.star_apply, star_prod, Finset.prod_mul_distrib]

lemma conj_vecMulVec {α β : Type} [Fintype α] [Fintype β] (K : Matrix α β ℂ) (a b : α → ℂ) :
    Kᴴ * vecMulVec a (star b) * K = vecMulVec (Kᴴ *ᵥ a) (star (Kᴴ *ᵥ b)) := by
  ext i j
  simp only [mul_apply, vecMulVec_apply, conjTranspose_apply, mulVec, dotProduct, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

lemma prod_weight {n : ℕ} (u : Fin 2 → ℂ) (x : Fin n → Fin 2) :
    ∏ i, u (x i) = u 0 ^ (n - weight x) * u 1 ^ weight x := by
  have h : ∀ i, u (x i) = if x i = 1 then u 1 else u 0 := by
    intro i
    rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h | h <;> simp [h]
  simp_rw [h]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => x i = 1)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  simp only [weight]
  rw [mul_comm]
  congr 2
  omega

lemma card_weight (n k : ℕ) :
    (Finset.univ.filter (fun x : Fin n → Fin 2 => weight x = k)).card = n.choose k := by
  let e : (Fin n → Fin 2) ≃ Finset (Fin n) :=
    { toFun := fun x => Finset.univ.filter (fun i => x i = 1)
      invFun := fun s i => if i ∈ s then 1 else 0
      left_inv := fun x => by
        funext i
        rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h | h <;> simp [h]
      right_inv := fun s => by ext i; simp }
  have : (Finset.univ.filter (fun x : Fin n → Fin 2 => weight x = k)).map e.toEmbedding =
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext s
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hs; exact ⟨e.symm s, by simp [weight, e, hs], by simp⟩
  rw [← Finset.card_map, this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma sum_weight {n : ℕ} (k : ℕ) (F : (Fin n → Fin 2) → ℂ) (c : ℂ)
    (hF : ∀ x, weight x = k → F x = c) :
    ∑ x, (if weight x = k then F x else 0) = (n.choose k : ℂ) * c := by
  rw [← Finset.sum_filter, Finset.sum_congr rfl (fun x hx => hF x (Finset.mem_filter.mp hx).2),
    Finset.sum_const, card_weight, nsmul_eq_mul]

lemma dicke_coeff (n : ℕ) (u : Fin 2 → ℂ) (k : Fin (n + 1)) :
    ((dickeIso n)ᴴ *ᵥ (fun x : Fin n → Fin 2 => ∏ i, u (x i))) k =
      (Real.sqrt (n.choose k) : ℂ) * (u 0 ^ (n - k) * u 1 ^ (k : ℕ)) := by
  simp only [mulVec, dotProduct, conjTranspose_apply, dickeIso, dicke]
  have h : ∀ x : Fin n → Fin 2, star (if weight x = (k : ℕ) then
      (((Real.sqrt (n.choose k))⁻¹ : ℝ) : ℂ) else 0) * ∏ i, u (x i) =
      if weight x = (k : ℕ) then (((Real.sqrt (n.choose k))⁻¹ : ℝ) : ℂ) *
        (u 0 ^ (n - k) * u 1 ^ (k : ℕ)) else 0 := by
    intro x
    split_ifs with hx
    · rw [Complex.star_def, Complex.conj_ofReal, prod_weight, hx]
    · simp
  simp_rw [h]
  rw [sum_weight (k : ℕ) (fun _ => (((Real.sqrt (n.choose k))⁻¹ : ℝ) : ℂ) *
    (u 0 ^ (n - k) * u 1 ^ (k : ℕ))) _ (fun x _ => rfl)]
  have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.2
  have hpos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hs : Real.sqrt (n.choose k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [← mul_assoc]
  congr 1
  rw [show ((n.choose k : ℕ) : ℂ) = ((Real.sqrt (n.choose k) * Real.sqrt (n.choose k) : ℝ) : ℂ) by
    rw [Real.mul_self_sqrt hpos.le]; push_cast; rfl]
  have hs' : ((Real.sqrt (n.choose k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  push_cast
  field_simp

lemma weight_le {n : ℕ} (x : Fin n → Fin 2) : weight x ≤ n := by
  unfold weight
  calc (Finset.univ.filter (fun i => x i = 1)).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_filter_le _ _
    _ = n := by rw [Finset.card_univ, Fintype.card_fin]

lemma sym_fix (n : ℕ) (u : Fin 2 → ℂ) :
    dickeIso n *ᵥ ((dickeIso n)ᴴ *ᵥ (fun x : Fin n → Fin 2 => ∏ i, u (x i))) =
      (fun x : Fin n → Fin 2 => ∏ i, u (x i)) := by
  funext x
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (⟨weight x, Nat.lt_succ_of_le (weight_le x)⟩ : Fin (n + 1))]
  · rw [dicke_coeff]
    simp only [dickeIso, dicke, if_pos rfl]
    have hpos : (0 : ℝ) < n.choose (weight x) := by exact_mod_cast Nat.choose_pos (weight_le x)
    have hs : Real.sqrt (n.choose (weight x)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hs' : ((Real.sqrt (n.choose (weight x)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
    rw [prod_weight]
    push_cast
    field_simp
  · intro k _ hk
    simp only [dickeIso, dicke]
    rw [if_neg]
    · simp
    · intro h; apply hk; ext; simp [h]
  · simp

lemma conj_vecMulVec' {α β : Type} [Fintype α] [Fintype β] (K : Matrix α β ℂ) (a b : β → ℂ) :
    K * vecMulVec a (star b) * Kᴴ = vecMulVec (K *ᵥ a) (star (K *ᵥ b)) := by
  have := conj_vecMulVec Kᴴ a b
  rwa [conjTranspose_conjTranspose] at this

lemma symLift_symRestrict_tpow (n : ℕ) (u v : Fin 2 → ℂ) :
    symLift n (symRestrict n (tpow (vecMulVec u (star v)) n)) = tpow (vecMulVec u (star v)) n := by
  rw [symRestrict, tpow_vecMulVec, conj_vecMulVec, symLift, conj_vecMulVec', sym_fix, sym_fix]

lemma sum_sum_prod {n : ℕ} (f : Fin n → Fin 2 → Fin 2 → ℂ) :
    ∑ x' : Fin n → Fin 2, ∑ y' : Fin n → Fin 2, ∏ i, f i (x' i) (y' i) =
      ∏ i, ∑ a, ∑ b, f i a b := by
  have h1 : ∏ i, ∑ a, ∑ b, f i a b = ∏ i, ∑ p : Fin 2 × Fin 2, f i p.1 p.2 := by
    apply Finset.prod_congr rfl; intro i _; rw [Fintype.sum_prod_type]
  rw [h1, Finset.prod_univ_sum]
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2)
    (fun _ => Fin 2)).symm _ _ (fun p => rfl))

lemma depol_lin (η : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) (r c : Fin 2) :
    ∑ a, ∑ b, B a b * depol η (Matrix.single a b 1) r c = depol η B r c := by
  fin_cases r <;> fin_cases c <;>
    simp [depol, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.single_apply] <;> ring

lemma mapTpow_tpow (η : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    mapTpow (depol η) n (tpow B n) = tpow (depol η B) n := by
  ext x y
  simp only [mapTpow, tpow]
  simp_rw [← Finset.prod_mul_distrib]
  rw [sum_sum_prod (fun i a b => B a b * depol η (Matrix.single a b 1) (x i) (y i))]
  apply Finset.prod_congr rfl; intro i _
  exact depol_lin η B (x i) (y i)


lemma mapTpow_add (η : ℝ) (n : ℕ) (X Y : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    mapTpow (depol η) n (X + Y) = mapTpow (depol η) n X + mapTpow (depol η) n Y := by
  ext x y
  simp only [mapTpow, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma mapTpow_smul (η : ℝ) (n : ℕ) (c : ℂ) (X : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    mapTpow (depol η) n (c • X) = c • mapTpow (depol η) n X := by
  ext x y
  simp only [mapTpow, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma ptraceLast_add (M s : ℕ) (X Y : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ) :
    ptraceLast M s (X + Y) = ptraceLast M s X + ptraceLast M s Y := by
  ext a b
  simp only [ptraceLast, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  split_ifs <;> simp

lemma ptraceLast_smul (M s : ℕ) (c : ℂ) (X : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ) :
    ptraceLast M s (c • X) = c • ptraceLast M s X := by
  ext a b
  simp only [ptraceLast, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  split_ifs <;> simp

lemma ptraceLast_tpow (M s : ℕ) (hs : s ≤ M) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ptraceLast M s (tpow B M) = (B 0 0 + B 1 1) ^ (M - s) • tpow B s := by
  have hM : s + (M - s) = M := by omega
  obtain ⟨g, hg1, hg2⟩ : ∃ g : Fin s ⊕ Fin (M - s) ≃ Fin M,
      (∀ i : Fin s, (g (Sum.inl i)).val = i.val) ∧
      (∀ j : Fin (M - s), (g (Sum.inr j)).val = s + j.val) :=
    ⟨finSumFinEquiv.trans (finCongr hM), fun i => rfl, fun j => rfl⟩
  obtain ⟨e, he1, he2⟩ : ∃ e : (Fin M → Fin 2) ≃ (Fin s → Fin 2) × (Fin (M - s) → Fin 2),
      (∀ x, (e x).1 = fun i => x (g (Sum.inl i))) ∧
      (∀ x, (e x).2 = fun j => x (g (Sum.inr j))) :=
    ⟨(Equiv.arrowCongr g.symm (Equiv.refl (Fin 2))).trans (Equiv.sumArrowEquivProdArrow _ _ _),
      fun x => rfl, fun x => rfl⟩
  have hP : ∀ x y : Fin M → Fin 2, ∏ i, B (x i) (y i) =
      (∏ i : Fin s, B (x (g (Sum.inl i))) (y (g (Sum.inl i)))) *
        ∏ j : Fin (M - s), B (x (g (Sum.inr j))) (y (g (Sum.inr j))) := by
    intro x y
    rw [← Fintype.prod_equiv g (fun t => B (x (g t)) (y (g t))) (fun i => B (x i) (y i))
      (fun t => rfl), Fintype.prod_sum_type]
  -- the condition in terms of `e`
  have hcond : ∀ (a b : Fin s → Fin 2) (x y : Fin M → Fin 2),
      ((∀ i : Fin M, ∀ h : (i : ℕ) < s, x i = a ⟨i, h⟩ ∧ y i = b ⟨i, h⟩) ∧
        (∀ i : Fin M, s ≤ (i : ℕ) → x i = y i)) ↔
      ((e x).1 = a ∧ (e y).1 = b ∧ (e x).2 = (e y).2) := by
    intro a b x y
    rw [he1, he1, he2, he2]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_, ?_⟩
      · funext i
        have := (h1 (g (Sum.inl i)) (by rw [hg1]; exact i.2)).1
        rw [this]; congr 1; apply Fin.ext; simp [hg1]
      · funext i
        have := (h1 (g (Sum.inl i)) (by rw [hg1]; exact i.2)).2
        rw [this]; congr 1; apply Fin.ext; simp [hg1]
      · funext j
        exact h2 _ (by rw [hg2]; omega)
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hi' : g (Sum.inl ⟨i, hi⟩) = i := Fin.ext (by rw [hg1])
        constructor
        · have := congrFun h1 ⟨i, hi⟩; rw [hi'] at this; exact this
        · have := congrFun h2 ⟨i, hi⟩; rw [hi'] at this; exact this
      · have hj : g (Sum.inr ⟨i - s, by omega⟩) = i := Fin.ext (by rw [hg2]; simp; omega)
        have := congrFun h3 ⟨i - s, by omega⟩
        rw [hj] at this
        exact this
  ext a b
  simp only [ptraceLast, tpow, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hcond a b]
  -- transport the double sum along `e`
  rw [Fintype.sum_equiv e (fun x => ∑ y, if (e x).1 = a ∧ (e y).1 = b ∧ (e x).2 = (e y).2 then
      ∏ i, B (x i) (y i) else 0)
    (fun w => ∑ y, if w.1 = a ∧ (e y).1 = b ∧ w.2 = (e y).2 then
      ∏ i, B ((e.symm w) i) (y i) else 0) (fun x => by simp)]
  have h2 : ∀ w : (Fin s → Fin 2) × (Fin (M - s) → Fin 2),
      (∑ y, if w.1 = a ∧ (e y).1 = b ∧ w.2 = (e y).2 then ∏ i, B ((e.symm w) i) (y i) else 0) =
      ∑ w' : (Fin s → Fin 2) × (Fin (M - s) → Fin 2),
        if w.1 = a ∧ w'.1 = b ∧ w.2 = w'.2 then ∏ i, B ((e.symm w) i) ((e.symm w') i) else 0 :=
    fun w => Fintype.sum_equiv e _ _ (fun y => by simp)
  simp_rw [h2]
  have hx1 : ∀ (p : Fin s → Fin 2) (t : Fin (M - s) → Fin 2) (i : Fin s),
      (e.symm (p, t)) (g (Sum.inl i)) = p i := by
    intro p t i
    have := he1 (e.symm (p, t))
    rw [Equiv.apply_symm_apply] at this
    exact (congrFun this i).symm
  have hx2 : ∀ (p : Fin s → Fin 2) (t : Fin (M - s) → Fin 2) (j : Fin (M - s)),
      (e.symm (p, t)) (g (Sum.inr j)) = t j := by
    intro p t j
    have := he2 (e.symm (p, t))
    rw [Equiv.apply_symm_apply] at this
    exact (congrFun this j).symm
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a (fun p _ hp => Finset.sum_eq_zero (fun t _ => Finset.sum_eq_zero
    (fun p' _ => Finset.sum_eq_zero (fun t' _ => if_neg (fun h => hp h.1))))) (by simp)]
  have hinner : ∀ t : Fin (M - s) → Fin 2,
      (∑ p' : Fin s → Fin 2, ∑ t' : Fin (M - s) → Fin 2,
        if a = a ∧ p' = b ∧ t = t' then ∏ i, B (e.symm (a, t) i) (e.symm (p', t') i) else 0) =
      ∏ i, B (e.symm (a, t) i) (e.symm (b, t) i) := by
    intro t
    rw [Finset.sum_eq_single b (fun p' _ hp' => Finset.sum_eq_zero
      (fun t' _ => if_neg (fun h => hp' h.2.1))) (by simp)]
    rw [Finset.sum_eq_single t (fun t' _ ht' => if_neg (fun h => ht' h.2.2.symm)) (by simp)]
    rw [if_pos ⟨rfl, rfl, rfl⟩]
  rw [Finset.sum_congr rfl (fun t _ => hinner t)]
  simp_rw [hP, hx1, hx2]
  rw [← Finset.mul_sum, mul_comm]
  congr 1
  have hps := Fintype.prod_sum (fun (_ : Fin (M - s)) (c : Fin 2) => B c c)
  rw [← hps]
  simp [Fin.sum_univ_two, Finset.prod_const]

lemma symLift_add (n : ℕ) (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    symLift n (X + Y) = symLift n X + symLift n Y := by
  simp only [symLift, Matrix.mul_add, Matrix.add_mul]

lemma symLift_smul (n : ℕ) (c : ℂ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    symLift n (c • X) = c • symLift n X := by
  simp only [symLift, Matrix.mul_smul, Matrix.smul_mul]

lemma symRestrict_add (n : ℕ) (X Y : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    symRestrict n (X + Y) = symRestrict n X + symRestrict n Y := by
  simp only [symRestrict, Matrix.mul_add, Matrix.add_mul]

lemma symRestrict_smul (n : ℕ) (c : ℂ) (X : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    symRestrict n (c • X) = c • symRestrict n X := by
  simp only [symRestrict, Matrix.mul_smul, Matrix.smul_mul]

/-- `Φ^η_{M→N}` as a linear map (on a sector with `p_N ≠ 0`). -/
noncomputable def L1 (η : ℝ) (M N : ℕ) (hp : pN η M N ≠ 0) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ →ₗ[ℂ] Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ where
  toFun X := condChannel η M N X
  map_add' X Y := by
    simp only [condChannel, if_neg hp, symLift_add, mapTpow_add, Matrix.mul_add, Matrix.add_mul,
      smul_add]
  map_smul' c X := by
    simp only [condChannel, if_neg hp, symLift_smul, mapTpow_smul, Matrix.mul_smul,
      Matrix.smul_mul, RingHom.id_apply]
    rw [smul_comm]


/-! ### New material for Theorem 2 -/

lemma extendId_add (s N : ℕ) (X Y : Matrix (Fin s → Fin 2) (Fin s → Fin 2) ℂ) :
    extendId s N (X + Y) = extendId s N X + extendId s N Y := by
  ext a b
  simp only [extendId, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  split_ifs <;> simp

lemma extendId_smul (s N : ℕ) (c : ℂ) (X : Matrix (Fin s → Fin 2) (Fin s → Fin 2) ℂ) :
    extendId s N (c • X) = c • extendId s N X := by
  ext a b
  simp only [extendId, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  split_ifs <;> simp

lemma cloner_add (s N : ℕ) (X Y : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ) :
    cloner s N (X + Y) = cloner s N X + cloner s N Y := by
  simp only [cloner, symLift_add, extendId_add, symRestrict_add, smul_add]

lemma cloner_smul (s N : ℕ) (c : ℂ) (X : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ) :
    cloner s N (c • X) = c • cloner s N X := by
  simp only [cloner, symLift_smul, extendId_smul, symRestrict_smul]
  rw [smul_comm]

lemma loss_add (M s : ℕ) (X Y : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) :
    loss M s (X + Y) = loss M s X + loss M s Y := by
  simp only [loss, symLift_add, ptraceLast_add, symRestrict_add]

lemma loss_smul (M s : ℕ) (c : ℂ) (X : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) :
    loss M s (c • X) = c • loss M s X := by
  simp only [loss, symLift_smul, ptraceLast_smul, symRestrict_smul]

/-- The right-hand side `∑ₛ πₛ C_{s→N} ∘ L_{M→s}` as a linear map. -/
noncomputable def R2 (η : ℝ) (M N : ℕ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ →ₗ[ℂ] Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ where
  toFun X := ∑ s ∈ Finset.range (N + 1), (piS η N s : ℂ) • cloner s N (loss M s X)
  map_add' X Y := by
    simp only [loss_add, cloner_add, smul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [loss_smul, cloner_smul, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro s _
    rw [smul_comm]

/-- The operator `A` on the qubits in `S`, the identity on the others. -/
def TS {N : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (S : Finset (Fin N)) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  fun x y => ∏ i, if i ∈ S then A (x i) (y i) else (1 : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i)

lemma weight_comp {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → Fin 2) :
    weight (x ∘ σ) = weight x := by
  unfold weight
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp σ (fun i => if x i = 1 then 1 else 0)

lemma symRestrict_perm (N : ℕ) (σ : Equiv.Perm (Fin N))
    (Y : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    symRestrict N (Y.submatrix (fun x => x ∘ σ) (fun y => y ∘ σ)) = symRestrict N Y := by
  let e : (Fin N → Fin 2) ≃ (Fin N → Fin 2) := Equiv.arrowCongr σ.symm (Equiv.refl (Fin 2))
  have he : ∀ x, e x = x ∘ σ := fun x => by
    funext i; simp [e, Equiv.arrowCongr_apply]
  have hd : ∀ k x, dicke N k (x ∘ σ) = dicke N k x := fun k x => by
    simp only [dicke, weight_comp]
  ext k l
  simp only [symRestrict, mul_apply, conjTranspose_apply, dickeIso, submatrix_apply]
  have h1 : ∀ y : Fin N → Fin 2, (∑ x, star (dicke N k x) * Y (x ∘ σ) (y ∘ σ)) =
      ∑ x, star (dicke N k x) * Y x (y ∘ σ) := fun y =>
    Fintype.sum_equiv e _ _ (fun x => by rw [he, hd])
  simp_rw [h1]
  exact Fintype.sum_equiv e _ _ (fun y => by rw [he, hd])

lemma TS_perm {N : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (S S' : Finset (Fin N))
    (σ : Equiv.Perm (Fin N)) (h : ∀ i, i ∈ S ↔ σ i ∈ S') :
    TS A S' = (TS A S).submatrix (fun x => x ∘ σ) (fun y => y ∘ σ) := by
  funext x y
  simp only [TS, Function.comp_apply, submatrix_apply]
  rw [← Equiv.prod_comp σ (fun j => if j ∈ S' then A (x j) (y j)
    else (1 : Matrix (Fin 2) (Fin 2) ℂ) (x j) (y j))]
  apply Finset.prod_congr rfl; intro i _
  simp only [h i]
  rfl

lemma exists_perm {N : ℕ} (S S' : Finset (Fin N)) (h : S.card = S'.card) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, i ∈ S ↔ σ i ∈ S' := by
  have hc : Fintype.card {i // i ∈ S} = Fintype.card {i // i ∈ S'} := by simp [h]
  let e := Fintype.equivOfCardEq hc
  refine ⟨e.extendSubtype, fun i => ⟨fun hi => Equiv.extendSubtype_mem e i hi, fun hi => ?_⟩⟩
  by_contra hn
  exact Equiv.extendSubtype_not_mem e i hn hi

lemma symRestrict_TS_card {N : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (S S' : Finset (Fin N))
    (h : S.card = S'.card) : symRestrict N (TS A S') = symRestrict N (TS A S) := by
  obtain ⟨σ, hσ⟩ := exists_perm S S' h
  rw [TS_perm A S S' σ hσ, symRestrict_perm]

lemma extendId_tpow (s N : ℕ) (hs : s ≤ N) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    extendId s N (tpow A s) = TS A (Finset.univ.filter (fun i : Fin N => (i : ℕ) < s)) := by
  ext x y
  simp only [extendId, TS, tpow, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfst : ∀ (i : Fin N) (h : (i : ℕ) < s),
      x i = (fun j : Fin s => x (Fin.castLE hs j)) ⟨i, h⟩ ∧
        y i = (fun j : Fin s => y (Fin.castLE hs j)) ⟨i, h⟩ := fun i h => ⟨rfl, rfl⟩
  rw [Finset.sum_eq_single (fun j : Fin s => x (Fin.castLE hs j)),
    Finset.sum_eq_single (fun j : Fin s => y (Fin.castLE hs j))]
  · by_cases hc : ∀ i : Fin N, s ≤ (i : ℕ) → x i = y i
    · rw [if_pos ⟨hfst, hc⟩]
      have h1 : ∀ i : Fin N, (if (i : ℕ) < s then A (x i) (y i)
          else (1 : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i)) =
          if (i : ℕ) < s then A (x i) (y i) else 1 := by
        intro i
        split_ifs with hi
        · rfl
        · rw [hc i (not_lt.mp hi), Matrix.one_apply_eq]
      rw [Finset.prod_congr rfl (fun i _ => h1 i), ← Finset.prod_filter]
      have hmap : (Finset.univ : Finset (Fin s)).map (Fin.castLEEmb hs) =
          Finset.univ.filter (fun i : Fin N => (i : ℕ) < s) := by
        ext i
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter,
          Fin.castLEEmb_apply]
        constructor
        · rintro ⟨j, rfl⟩; exact j.2
        · intro h; exact ⟨⟨i, h⟩, rfl⟩
      rw [← hmap, Finset.prod_map]
      rfl
    · rw [if_neg (fun h => hc h.2)]
      push Not at hc
      obtain ⟨i, hi, hxy⟩ := hc
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [if_neg (not_lt.mpr hi), Matrix.one_apply_ne hxy]
  · intro b _ hb
    rw [if_neg]
    intro h
    apply hb
    funext j
    have := (h.1 (Fin.castLE hs j) j.2).2
    rw [this]
    exact congrArg b (Fin.ext rfl)
  · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro h
    apply ha
    funext j
    have := (h.1 (Fin.castLE hs j) j.2).1
    rw [this]
    exact congrArg a (Fin.ext rfl)
  · simp

lemma card_S0 (s N : ℕ) (hs : s ≤ N) :
    (Finset.univ.filter (fun i : Fin N => (i : ℕ) < s)).card = s := by
  rw [Fin.card_filter_val_lt]
  omega

lemma tpow_expand (N : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ) :
    tpow (α • A + β • (1 : Matrix (Fin 2) (Fin 2) ℂ)) N =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset, (α ^ S.card * β ^ (N - S.card)) • TS A S := by
  ext x y
  simp only [tpow, TS, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl; intro S _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ_sdiff, Fintype.card_fin, Finset.prod_ite]
  have e1 : Finset.univ.filter (fun i : Fin N => i ∈ S) = S := by ext i; simp
  have e2 : Finset.univ.filter (fun i : Fin N => i ∉ S) = Finset.univ \ S := by ext i; simp
  rw [e1, e2]
  ring

lemma symRestrict_sum {ι : Type} (N : ℕ) (t : Finset ι)
    (f : ι → Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    symRestrict N (∑ i ∈ t, f i) = ∑ i ∈ t, symRestrict N (f i) := by
  simp only [symRestrict, Matrix.mul_sum, Matrix.sum_mul]

lemma symRestrict_tpow_expand (N : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ) :
    symRestrict N (tpow (α • A + β • (1 : Matrix (Fin 2) (Fin 2) ℂ)) N) =
      ∑ s ∈ Finset.range (N + 1), ((N.choose s : ℂ) * (α ^ s * β ^ (N - s))) •
        symRestrict N (extendId s N (tpow A s)) := by
  rw [tpow_expand, symRestrict_sum]
  simp only [symRestrict_smul]
  have h : ∀ S ∈ (Finset.univ : Finset (Fin N)).powerset,
      (α ^ S.card * β ^ (N - S.card)) • symRestrict N (TS A S) =
        (fun m : ℕ => (α ^ m * β ^ (N - m)) • symRestrict N (extendId m N (tpow A m))) S.card := by
    intro S _
    have hS : S.card ≤ N := by
      calc S.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ S
        _ = N := by rw [Finset.card_univ, Fintype.card_fin]
    simp only
    rw [extendId_tpow _ _ hS,
      symRestrict_TS_card A (Finset.univ.filter (fun i : Fin N => (i : ℕ) < S.card)) S
        (card_S0 _ _ hS)]
  rw [Finset.sum_congr rfl h, Finset.sum_powerset_apply_card
    (fun m : ℕ => (α ^ m * β ^ (N - m)) • symRestrict N (extendId m N (tpow A m))),
    Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl; intro s _
  rw [← Nat.cast_smul_eq_nsmul ℂ (N.choose s), smul_smul]

/-! ### Scalars -/

lemma D_pos (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (N : ℕ) :
    0 < (1 + η) ^ (N + 1) - (1 - η) ^ (N + 1) := by
  have := pow_lt_pow_left₀ (show 1 - η < 1 + η by linarith) (by linarith : (0 : ℝ) ≤ 1 - η)
    (n := N + 1) (by omega)
  linarith

lemma qN_eq (η : ℝ) (hη : 0 < η) (N : ℕ) :
    qN η N = ((1 + η) ^ (N + 1) - (1 - η) ^ (N + 1)) / (2 ^ (N + 1) * η) := by
  have hg := geom_sum₂_mul (bη η) (aη η) (N + 1)
  have hsum : ∑ i ∈ Finset.range (N + 1), bη η ^ i * aη η ^ (N + 1 - 1 - i) = qN η N := by
    unfold qN
    apply Finset.sum_congr rfl; intro i _
    rw [mul_comm]; congr 2
  rw [hsum] at hg
  have hab : bη η - aη η = -η := by unfold aη bη; ring
  rw [hab] at hg
  have ha : aη η ^ (N + 1) = (1 + η) ^ (N + 1) / 2 ^ (N + 1) := by unfold aη; rw [div_pow]
  have hb : bη η ^ (N + 1) = (1 - η) ^ (N + 1) / 2 ^ (N + 1) := by unfold bη; rw [div_pow]
  rw [ha, hb] at hg
  have h2 : (2 : ℝ) ^ (N + 1) ≠ 0 := by positivity
  field_simp
  field_simp at hg
  linarith

lemma key_scalar (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (N s : ℕ) (hs : s ≤ N) :
    (N.choose s : ℝ) * (η ^ s * ((1 - η) / 2) ^ (N - s)) / qN η N =
      piS η N s * ((s + 1) / (N + 1)) := by
  have hD := D_pos η hη hη1 N
  have hc : ((N + 1 : ℕ) : ℝ) * (N.choose s : ℝ) = ((N + 1).choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq N s
  push_cast at hc
  have h2 : (2 : ℝ) ^ (N + 1) = 2 ^ (N - s) * 2 ^ (s + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [qN_eq η hη N, h2]
  unfold piS
  set D := (1 + η) ^ (N + 1) - (1 - η) ^ (N + 1) with hDdef
  have hchoose : ((N + 1).choose (s + 1) : ℝ) = (N + 1) * N.choose s / (s + 1) := by
    field_simp; linarith [hc]
  rw [hchoose, div_pow, mul_pow, pow_succ η s]
  have hA : (2 : ℝ) ^ (N - s) ≠ 0 := by positivity
  have hB : (2 : ℝ) ^ (s + 1) ≠ 0 := by positivity
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma piS_nonneg (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (N s : ℕ) : 0 ≤ piS η N s := by
  unfold piS
  apply div_nonneg
  · apply mul_nonneg (mul_nonneg (by positivity) (by positivity))
    exact pow_nonneg (by linarith) _
  · exact (D_pos η hη hη1 N).le

lemma piS_sum (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (N : ℕ) :
    ∑ s ∈ Finset.range (N + 1), piS η N s = 1 := by
  have hD := D_pos η hη hη1 N
  unfold piS
  rw [← Finset.sum_div, div_eq_one_iff_eq hD.ne']
  have h := add_pow (2 * η) (1 - η) (N + 1)
  rw [show 2 * η + (1 - η) = 1 + η by ring, Finset.sum_range_succ'] at h
  rw [h]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
    add_sub_cancel_right]
  apply Finset.sum_congr rfl; intro s _
  rw [show N + 1 - (s + 1) = N - s by omega]
  ring

/-! ### The identity on the spanning operators -/

lemma gen_identity (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (M N : ℕ) (hNM : N ≤ M)
    (u v : Fin 2 → ℂ) :
    (((∑ i, conj (v i) * u i) ^ (M - N) / (qN η N : ℂ)) •
        Sn N (depol η (vecMulVec u (star v)))) =
      ∑ s ∈ Finset.range (N + 1), (piS η N s : ℂ) •
        cloner s N (loss M s (symRestrict M (tpow (vecMulVec u (star v)) M))) := by
  set A := vecMulVec u (star v) with hA
  set g := ∑ i, conj (v i) * u i with hg
  have htr : A 0 0 + A 1 1 = g := by
    simp only [hA, hg, vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two, Complex.star_def]
    ring
  have hdep : depol η A = (η : ℂ) • A + ((((1 - η) / 2 : ℝ) : ℂ) * g) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [depol, Matrix.trace_fin_two, htr]
  have hloss : ∀ s, s ≤ M → loss M s (symRestrict M (tpow A M)) =
      (A 0 0 + A 1 1) ^ (M - s) • symRestrict s (tpow A s) := by
    intro s hs
    simp only [loss]
    rw [hA, symLift_symRestrict_tpow, ptraceLast_tpow M s hs, symRestrict_smul]
  have hclon : ∀ s, cloner s N (symRestrict s (tpow A s)) =
      ((((s + 1 : ℝ) / (N + 1)) : ℝ) : ℂ) • symRestrict N (extendId s N (tpow A s)) := by
    intro s
    simp only [cloner]
    rw [hA, symLift_symRestrict_tpow]
  rw [Sn, hdep, symRestrict_tpow_expand, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro s hs
  have hsN : s ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [hloss s (hsN.trans hNM), cloner_smul, hclon, htr, smul_smul, smul_smul, smul_smul]
  congr 1
  have hk := key_scalar η hη hη1 N s hsN
  have hk' : (((N.choose s : ℝ) * (η ^ s * ((1 - η) / 2) ^ (N - s)) / qN η N : ℝ) : ℂ) =
      ((piS η N s * ((s + 1) / (N + 1)) : ℝ) : ℂ) := by rw [hk]
  push_cast at hk' ⊢
  rw [show g ^ (M - s) = g ^ (M - N) * g ^ (N - s) by
    rw [← pow_add, Nat.sub_add_sub_cancel hNM hsN], mul_pow]
  linear_combination (g ^ (M - N) * g ^ (N - s)) * hk'

end W64T2

open W64T2 in
/-- Theorem 2 (arXiv:2609.39747v3, p. 3; proved as Theorem II.9, pp. 14–15). -/
theorem solution (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (M N : ℕ) (hNM : N ≤ M)
    (hpar : N % 2 = M % 2) (hp : 0 < pN η M N) :
    (∀ X : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ,
      condChannel η M N X = ∑ s ∈ Finset.range (N + 1), (piS η N s : ℂ) • cloner s N (loss M s X)) ∧
    (∀ s ∈ Finset.range (N + 1), 0 ≤ piS η N s) ∧
    ∑ s ∈ Finset.range (N + 1), piS η N s = 1 := by
  refine ⟨?_, fun s _ => piS_nonneg η hη0 hη1 N s, piS_sum η hη0 hη1 N⟩
  intro X
  have heq : L1 η M N hp.ne' = R2 η M N := by
    apply LinearMap.ext_on (DepolGaussian.proposition_II_7 M).1
    rintro Y ⟨u, v, hu, hv, rfl⟩
    show condChannel η M N _ =
      ∑ s ∈ Finset.range (N + 1), (piS η N s : ℂ) • cloner s N (loss M s _)
    rw [(DepolGaussian.proposition_II_7 M).2 η hη0.le hη1 N hNM hpar hp u v hu hv]
    exact gen_identity η hη0 hη1 M N hNM u v
  exact LinearMap.congr_fun heq X
