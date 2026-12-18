-- Prove2me | solution 1 for DepolGaussian.lemma_II_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:06:27.278658+00:00
-- url     : https://prove2.me/submissions/93348c83-4f15-4a64-aff7-f782c43dae5a

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits

set_option autoImplicit false

open scoped ComplexConjugate

open DepolGaussian

namespace P27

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

/-- The `2 × 2` determinant. -/
def det2 (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := A 0 0 * A 1 1 - A 0 1 * A 1 0

lemma det2_depol (η : ℝ) (u v : Fin 2 → ℂ) :
    det2 (depol η (vecMulVec u (star v))) =
      (∑ i, conj (v i) * u i) ^ 2 * (((1 + η) / 2 * ((1 - η) / 2) : ℝ) : ℂ) := by
  simp only [det2, depol, Matrix.trace_fin_two, Fin.sum_univ_two, vecMulVec_apply, Pi.star_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Fin.isValue, if_true, one_ne_zero, zero_ne_one, if_false, Complex.star_def]
  push_cast
  ring

lemma sum_sum_prod' {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ → κ → ℂ) :
    ∑ x : ι → κ, ∑ y : ι → κ, ∏ i, f i (x i) (y i) = ∏ i, ∑ a, ∑ b, f i a b := by
  have h1 : ∏ i, ∑ a, ∑ b, f i a b = ∏ i, ∑ p : κ × κ, f i p.1 p.2 := by
    apply Finset.prod_congr rfl; intro i _; rw [Fintype.sum_prod_type]
  rw [h1, Finset.prod_univ_sum]
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => κ)
    (fun _ => κ)).symm _ _ (fun p => rfl))

lemma singlet_real (a b : Fin 2) : star (singlet a b) = singlet a b := by
  unfold singlet
  split_ifs <;> simp [Complex.conj_ofReal]

lemma singlet_det (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ w : Fin 2 → Fin 2, ∑ w' : Fin 2 → Fin 2,
      singlet (w 0) (w 1) * (A (w 0) (w' 0) * A (w 1) (w' 1)) * singlet (w' 0) (w' 1) = det2 A := by
  rw [← Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin 2).symm _ _ (fun _ => rfl)]
  simp_rw [← Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin 2).symm _ _ (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, piFinTwoEquiv_symm_apply, Fin.cons_zero,
    Fin.cons_one, singlet, det2]
  have h2 : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2c : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, h2]; push_cast; ring
  have h2c' : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← Complex.ofReal_inv]; exact h2c
  simp
  linear_combination (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (2 : ℂ) * h2c'

lemma singlet_factor (M N : ℕ) (hNM : N ≤ M) (hpar : N % 2 = M % 2)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (singletIso M N)ᴴ * tpow A M * singletIso M N = det2 A ^ ((M - N) / 2) • Sn N A := by
  set l := (M - N) / 2 with hl
  have hM : N + l * 2 = M := by omega
  obtain ⟨g, hg1, hg2⟩ : ∃ g : Fin N ⊕ (Fin l × Fin 2) ≃ Fin M,
      (∀ i : Fin N, (g (Sum.inl i)).val = i.val) ∧
      (∀ (p : Fin l) (c : Fin 2), (g (Sum.inr (p, c))).val = N + (c.val + 2 * p.val)) :=
    ⟨(Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans (finSumFinEquiv.trans (finCongr hM)),
      fun i => rfl, fun p c => rfl⟩
  have hJ : ∀ (x : Fin M → Fin 2) (k : Fin (N + 1)), singletIso M N x k =
      dicke N k (fun i => x (g (Sum.inl i))) *
        ∏ p : Fin l, singlet (x (g (Sum.inr (p, 0)))) (x (g (Sum.inr (p, 1)))) := by
    intro x k
    simp only [singletIso]
    congr 1
    · congr 1; funext i
      rw [dif_pos (by omega)]
      congr 1 <;> exact Fin.ext (hg1 i).symm
    · apply Finset.prod_congr rfl; intro p _
      have hp := p.2
      rw [dif_pos (by omega), dif_pos (by omega)]
      have e0 : x ⟨N + 2 * (p : ℕ), by omega⟩ = x (g (Sum.inr (p, 0))) := by
        congr 1; apply Fin.ext; rw [hg2]; simp
      have e1 : x ⟨N + 2 * (p : ℕ) + 1, by omega⟩ = x (g (Sum.inr (p, 1))) := by
        congr 1; apply Fin.ext; rw [hg2]; simp; omega
      rw [e0, e1]
  have hP : ∀ x x' : Fin M → Fin 2, ∏ i, A (x i) (x' i) =
      (∏ i : Fin N, A (x (g (Sum.inl i))) (x' (g (Sum.inl i)))) *
        ∏ p : Fin l, (A (x (g (Sum.inr (p, 0)))) (x' (g (Sum.inr (p, 0)))) *
          A (x (g (Sum.inr (p, 1)))) (x' (g (Sum.inr (p, 1))))) := by
    intro x x'
    rw [← Fintype.prod_equiv g (fun s => A (x (g s)) (x' (g s))) (fun i => A (x i) (x' i))
      (fun s => rfl)]
    rw [Fintype.prod_sum_type]
    congr 1
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl; intro p _
    rw [Fin.prod_univ_two]
  obtain ⟨e, he1, he2⟩ : ∃ e : (Fin M → Fin 2) ≃ (Fin N → Fin 2) × (Fin l → Fin 2 → Fin 2),
      (∀ x, (e x).1 = fun i => x (g (Sum.inl i))) ∧
      (∀ x, (e x).2 = fun p c => x (g (Sum.inr (p, c)))) :=
    ⟨(Equiv.arrowCongr g.symm (Equiv.refl (Fin 2))).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ _))), fun x => rfl, fun x => rfl⟩
  let G : ((Fin N → Fin 2) × (Fin l → Fin 2 → Fin 2)) →
      ((Fin N → Fin 2) × (Fin l → Fin 2 → Fin 2)) → Fin (N + 1) → Fin (N + 1) → ℂ :=
    fun w w' k k' =>
      (star (dicke N k w.1) * (∏ i, A (w.1 i) (w'.1 i)) * dicke N k' w'.1) *
        ∏ p : Fin l, (singlet (w.2 p 0) (w.2 p 1) * (A (w.2 p 0) (w'.2 p 0) * A (w.2 p 1) (w'.2 p 1)) *
          singlet (w'.2 p 0) (w'.2 p 1))
  have hsum : ∀ (x x' : Fin M → Fin 2) (k k' : Fin (N + 1)),
      star (singletIso M N x k) * (∏ i, A (x i) (x' i)) * singletIso M N x' k' =
        G (e x) (e x') k k' := by
    intro x x' k k'
    rw [hJ, hJ, hP]
    simp only [G, he1, he2]
    simp only [star_mul', star_prod, singlet_real, Finset.prod_mul_distrib]
    ring
  ext k k'
  simp only [Matrix.mul_apply, conjTranspose_apply, tpow, Matrix.smul_apply, smul_eq_mul, Sn,
    symRestrict, dickeIso]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [hsum]
  rw [Fintype.sum_equiv e (fun x => ∑ x', G (e x) (e x') k k') (fun w => ∑ x', G w (e x') k k')
    (fun x => rfl)]
  have h2 : ∀ w, ∑ x', G w (e x') k k' = ∑ w', G w w' k k' := fun w =>
    Fintype.sum_equiv e (fun x' => G w (e x') k k') (fun w' => G w w' k k') (fun x => rfl)
  simp_rw [h2]
  have hz : ∑ z : Fin l → Fin 2 → Fin 2, ∑ z' : Fin l → Fin 2 → Fin 2,
      ∏ p : Fin l, (singlet (z p 0) (z p 1) * (A (z p 0) (z' p 0) * A (z p 1) (z' p 1)) *
        singlet (z' p 0) (z' p 1)) = det2 A ^ l := by
    rw [sum_sum_prod' (fun (_ : Fin l) (w w' : Fin 2 → Fin 2) =>
      singlet (w 0) (w 1) * (A (w 0) (w' 0) * A (w 1) (w' 1)) * singlet (w' 0) (w' 1))]
    simp only [singlet_det, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [G, Fintype.sum_prod_type]
  have hfac : ∀ y : Fin N → Fin 2, (∑ z : Fin l → Fin 2 → Fin 2, ∑ y' : Fin N → Fin 2,
      ∑ z' : Fin l → Fin 2 → Fin 2,
        (star (dicke N (k : ℕ) y) * ∏ i : Fin N, A (y i) (y' i)) * dicke N (k' : ℕ) y' *
          ∏ p : Fin l, (singlet (z p 0) (z p 1) * (A (z p 0) (z' p 0) * A (z p 1) (z' p 1)) *
            singlet (z' p 0) (z' p 1))) =
      ∑ y' : Fin N → Fin 2,
        (star (dicke N (k : ℕ) y) * ∏ i : Fin N, A (y i) (y' i)) * dicke N (k' : ℕ) y' *
          det2 A ^ l := by
    intro y
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y' _
    rw [← hz, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun y _ => hfac y)]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y' _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  ring

lemma partB (M : ℕ) (η : ℝ) (N : ℕ) (hNM : N ≤ M) (hpar : N % 2 = M % 2)
    (hp : 0 < pN η M N) (u v : Fin 2 → ℂ) :
    condChannel η M N (symRestrict M (tpow (vecMulVec u (star v)) M)) =
      (((∑ i, conj (v i) * u i) ^ (M - N) / (qN η N : ℂ)) •
        Sn N (depol η (vecMulVec u (star v)))) := by
  unfold condChannel
  rw [if_neg hp.ne', symLift_symRestrict_tpow, mapTpow_tpow, singlet_factor M N hNM hpar,
    det2_depol, smul_smul]
  congr 1
  set l := (M - N) / 2 with hl
  have h2l : M - N = 2 * l := by omega
  have hpN : pN η M N = multN M N * (aη η * bη η) ^ l * qN η N := rfl
  have hne := hp.ne'
  rw [hpN] at hne
  have hm : (multN M N : ℝ) ≠ 0 := by
    intro h; apply hne; rw [h]; ring
  have hab : (aη η * bη η) ^ l ≠ 0 := by
    intro h; apply hne; rw [h]; ring
  have hq : qN η N ≠ 0 := by
    intro h; apply hne; rw [h]; ring
  have hab' : aη η * bη η = (1 + η) / 2 * ((1 - η) / 2) := rfl
  rw [hpN, h2l, pow_mul, ← hab']
  have key : ∀ (m q c : ℝ) (s : ℂ), m ≠ 0 → c ^ l ≠ 0 → q ≠ 0 →
      ((m / (m * c ^ l * q) : ℝ) : ℂ) * (s ^ 2 * (c : ℂ)) ^ l = (s ^ 2) ^ l / (q : ℂ) := by
    intro m q c s hm hc hq
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    have hcC : (c : ℂ) ^ l ≠ 0 := by exact_mod_cast hc
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq
    push_cast
    rw [mul_pow]
    field_simp
  exact key _ _ _ _ hm hab hq

/-! ### Part (i): spanning -/

/-- The unit vector `(1, t)/√(1+t²)`. -/
noncomputable def uvec (t : ℝ) : Fin 2 → ℂ :=
  ![(((Real.sqrt (1 + t ^ 2))⁻¹ : ℝ) : ℂ), ((t / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)]

lemma uvec_unit (t : ℝ) : IsUnitVec (uvec t) := by
  have hr : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  unfold IsUnitVec uvec
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  field_simp
  rw [hsq]

/-- The column `(√C(M,j) t^j)_j`. -/
noncomputable def fcol (M : ℕ) (t : ℝ) : Fin (M + 1) → ℂ :=
  fun j => (Real.sqrt (M.choose j) : ℂ) * (t : ℂ) ^ (j : ℕ)

lemma dicke_uvec (M : ℕ) (t : ℝ) :
    (dickeIso M)ᴴ *ᵥ (fun x : Fin M → Fin 2 => ∏ i, uvec t (x i)) =
      ((((Real.sqrt (1 + t ^ 2)) ^ M)⁻¹ : ℝ) : ℂ) • fcol M t := by
  have hr : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  funext j
  rw [dicke_coeff]
  simp only [uvec, Matrix.cons_val_zero, Matrix.cons_val_one, fcol, Pi.smul_apply, smul_eq_mul]
  have hj : (j : ℕ) ≤ M := Nat.lt_succ_iff.mp j.2
  have hrC : ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  rw [div_pow, inv_pow]
  have hpow : ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) ^ M =
      ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) ^ (M - (j : ℕ)) * ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) ^ (j : ℕ) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  field_simp

lemma vecMulVec_smul_smul {n : Type} (a b : ℂ) (x y : n → ℂ) :
    vecMulVec (a • x) (star (b • y)) = (a * star b) • vecMulVec x (star y) := by
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul',
    Matrix.smul_apply]
  ring

lemma fcol_mem (M : ℕ) (t s : ℝ) :
    vecMulVec (fcol M t) (star (fcol M s)) ∈ Submodule.span ℂ {Y : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ |
        ∃ u v : Fin 2 → ℂ, IsUnitVec u ∧ IsUnitVec v ∧
          Y = symRestrict M (tpow (Matrix.vecMulVec u (star v)) M)} := by
  have hY : symRestrict M (tpow (Matrix.vecMulVec (uvec t) (star (uvec s))) M) ∈
      Submodule.span ℂ {Y : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ |
        ∃ u v : Fin 2 → ℂ, IsUnitVec u ∧ IsUnitVec v ∧
          Y = symRestrict M (tpow (Matrix.vecMulVec u (star v)) M)} :=
    Submodule.subset_span ⟨uvec t, uvec s, uvec_unit t, uvec_unit s, rfl⟩
  rw [symRestrict, tpow_vecMulVec, conj_vecMulVec, dicke_uvec, dicke_uvec,
    vecMulVec_smul_smul] at hY
  have hr : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hr' : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set c : ℂ := ((((Real.sqrt (1 + t ^ 2)) ^ M)⁻¹ : ℝ) : ℂ) *
    star ((((Real.sqrt (1 + s ^ 2)) ^ M)⁻¹ : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, Complex.star_def, Complex.conj_ofReal]
    have h1 : ((Real.sqrt (1 + t ^ 2)) ^ M)⁻¹ ≠ 0 := by positivity
    have h2 : ((Real.sqrt (1 + s ^ 2)) ^ M)⁻¹ ≠ 0 := by positivity
    exact mul_ne_zero (by exact_mod_cast h1) (by exact_mod_cast h2)
  have := Submodule.smul_mem _ c⁻¹ hY
  rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this

lemma vecMulVec_sum {n ι : Type} [Fintype ι] (α β : ι → ℂ) (f : ι → n → ℂ) :
    vecMulVec (∑ a, α a • f a) (star (∑ b, β b • f b)) =
      ∑ a, ∑ b, (α a * star (β b)) • vecMulVec (f a) (star (f b)) := by
  ext i j
  simp only [vecMulVec_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
    star_sum, star_mul', Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

lemma partA (M : ℕ) :
    Submodule.span ℂ {Y : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ |
        ∃ u v : Fin 2 → ℂ, IsUnitVec u ∧ IsUnitVec v ∧
          Y = symRestrict M (tpow (Matrix.vecMulVec u (star v)) M)} = ⊤ := by
  set W := Submodule.span ℂ {Y : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ |
        ∃ u v : Fin 2 → ℂ, IsUnitVec u ∧ IsUnitVec v ∧
          Y = symRestrict M (tpow (Matrix.vecMulVec u (star v)) M)} with hW
  let F : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := fun j a => fcol M ((a : ℕ) : ℝ) j
  have hF : F = Matrix.diagonal (fun j : Fin (M + 1) => (Real.sqrt (M.choose j) : ℂ)) *
      (Matrix.vandermonde (fun a : Fin (M + 1) => (((a : ℕ) : ℝ) : ℂ)))ᵀ := by
    ext j a
    simp [F, fcol, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  have hdet : F.det ≠ 0 := by
    rw [hF, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    apply mul_ne_zero
    · rw [Finset.prod_ne_zero_iff]
      intro j _
      have hj : (j : ℕ) ≤ M := Nat.lt_succ_iff.mp j.2
      have hpos : (0 : ℝ) < M.choose j := by exact_mod_cast Nat.choose_pos hj
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    · rw [Matrix.det_vandermonde_ne_zero_iff]
      intro a b hab
      simp only [Complex.ofReal_natCast, Nat.cast_inj] at hab
      exact Fin.ext hab
  have hinv : F * F⁻¹ = 1 := Matrix.mul_nonsing_inv F (isUnit_iff_ne_zero.mpr hdet)
  have hcol : ∀ k : Fin (M + 1), (Pi.single k 1 : Fin (M + 1) → ℂ) =
      ∑ a, F⁻¹ a k • fcol M ((a : ℕ) : ℝ) := by
    intro k
    ext j
    have := congrFun (congrFun hinv j) k
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [← this]
    apply Finset.sum_congr rfl; intro a _
    simp only [F]; ring
  have hsingle : ∀ k l : Fin (M + 1), Matrix.single k l (1 : ℂ) ∈ W := by
    intro k l
    have he : Matrix.single k l (1 : ℂ) =
        vecMulVec (Pi.single k 1 : Fin (M + 1) → ℂ) (star (Pi.single l 1 : Fin (M + 1) → ℂ)) := by
      ext i j
      simp only [Matrix.single_apply, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
      split_ifs <;> simp_all
    rw [he, hcol k, hcol l, vecMulVec_sum]
    apply Submodule.sum_mem; intro a _
    apply Submodule.sum_mem; intro b _
    apply Submodule.smul_mem
    exact fcol_mem M _ _
  rw [eq_top_iff]
  intro X _
  rw [Matrix.matrix_eq_sum_single X]
  apply Submodule.sum_mem; intro k _
  apply Submodule.sum_mem; intro l _
  have : Matrix.single k l (X k l) = X k l • Matrix.single k l (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (hsingle k l)



/-! ### Proposition II.8 -/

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

/-- `Θ_{N,η} ∘ L_{M→N}` as a linear map. -/
noncomputable def L2 (η : ℝ) (M N : ℕ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ →ₗ[ℂ] Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ where
  toFun X := theta η N (loss M N X)
  map_add' X Y := by
    simp only [theta, loss, symLift_add, ptraceLast_add, symRestrict_add, mapTpow_add, smul_add]
  map_smul' c X := by
    simp only [theta, loss, symLift_smul, ptraceLast_smul, symRestrict_smul, mapTpow_smul,
      RingHom.id_apply]
    rw [smul_comm]

lemma L2_gen (η : ℝ) (M N : ℕ) (hNM : N ≤ M) (u v : Fin 2 → ℂ) :
    theta η N (loss M N (symRestrict M (tpow (vecMulVec u (star v)) M))) =
      (((qN η N : ℂ))⁻¹ * (∑ i, conj (v i) * u i) ^ (M - N)) •
        Sn N (depol η (vecMulVec u (star v))) := by
  simp only [theta, loss]
  rw [symLift_symRestrict_tpow, ptraceLast_tpow M N hNM, symRestrict_smul, symLift_smul,
    symLift_symRestrict_tpow, mapTpow_smul, mapTpow_tpow, symRestrict_smul, smul_smul]
  congr 1
  simp only [vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two, Complex.star_def]
  push_cast
  ring_nf


/-! ### Lemma II.1 -/


open Matrix

/-- The transposition operator `|x⟩ ↦ |x ∘ (i i')⟩`. -/
def swapOp (M : ℕ) (i i' : Fin M) : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ :=
  fun x y => if y = x ∘ Equiv.swap i i' then 1 else 0

lemma swapOp_comm (M : ℕ) (i i' : Fin M) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    swapOp M i i' * tpow B M = tpow B M * swapOp M i i' := by
  ext x y
  simp only [mul_apply, swapOp, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (x ∘ Equiv.swap i i')]
  have h : ∀ z : Fin M → Fin 2, (y = z ∘ Equiv.swap i i') ↔ z = y ∘ Equiv.swap i i' := by
    intro z
    constructor
    · rintro rfl; funext j; simp
    · rintro rfl; funext j; simp
  simp_rw [h]
  rw [Finset.sum_ite_eq' Finset.univ (y ∘ Equiv.swap i i')]
  simp only [Finset.mem_univ, if_true, tpow, Function.comp]
  rw [← Equiv.prod_comp (Equiv.swap i i') (fun j => B (x j) (y (Equiv.swap i i' j)))]
  simp [Equiv.swap_apply_self]

/-- `Σ_α σ_α(a,b) σ_α(c,d) = 2 δ_{ad} δ_{bc} − δ_{ab} δ_{cd}`. -/
lemma pauli_sum (a b c d : Fin 2) :
    pauliX a b * pauliX c d + pauliY a b * pauliY c d + pauliZ a b * pauliZ c d =
      2 * (if a = d ∧ b = c then 1 else 0) - (if a = b ∧ c = d then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pauliX, pauliY, pauliZ] <;> norm_num

lemma siteOp_mul_ne (M : ℕ) (σ : Matrix (Fin 2) (Fin 2) ℂ) (i i' : Fin M) (hii : i ≠ i')
    (x y : Fin M → Fin 2) :
    (siteOp M σ i * siteOp M σ i') x y =
      σ (x i) (y i) * σ (x i') (y i') * (if ∀ j, j ≠ i → j ≠ i' → x j = y j then 1 else 0) := by
  rw [mul_apply, Finset.sum_eq_single (Function.update x i (y i))]
  · simp only [siteOp, Function.update_self, Function.update_of_ne hii.symm]
    have h1 : ∀ j, j ≠ i → x j = Function.update x i (y i) j := by
      intro j hj; rw [Function.update_of_ne hj]
    rw [if_pos h1]
    by_cases h : ∀ j, j ≠ i → j ≠ i' → x j = y j
    · have h2 : ∀ j, j ≠ i' → Function.update x i (y i) j = y j := by
        intro j hj
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji]; exact h j hji hj
      rw [if_pos h2, if_pos h]; ring
    · have h2 : ¬ ∀ j, j ≠ i' → Function.update x i (y i) j = y j := by
        intro h2; apply h; intro j hj hj'
        have := h2 j hj'; rwa [Function.update_of_ne hj] at this
      rw [if_neg h2, if_neg h]; ring
  · intro z _ hz
    simp only [siteOp]
    by_cases h1 : ∀ j, j ≠ i → x j = z j
    · by_cases h2 : ∀ j, j ≠ i' → z j = y j
      · exfalso; apply hz; funext j
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]; exact h2 _ hii
        · rw [Function.update_of_ne hji]; exact (h1 j hji).symm
      · rw [if_neg h2]; ring
    · rw [if_neg h1]; ring
  · simp

lemma pauli_sq (σ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : σ = pauliX ∨ σ = pauliY ∨ σ = pauliZ) :
    σ * σ = 1 := by
  rcases hσ with rfl | rfl | rfl <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauliX, pauliY, pauliZ, mul_apply, Fin.sum_univ_two]

lemma siteOp_mul_self (M : ℕ) (σ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : σ * σ = 1) (i : Fin M) :
    siteOp M σ i * siteOp M σ i = 1 := by
  ext x y
  rw [mul_apply, Finset.sum_eq_add (Function.update x i 0) (Function.update x i 1)]
  · simp only [siteOp, Function.update_self]
    have hx : ∀ c : Fin 2, ∀ j, j ≠ i → x j = Function.update x i c j := by
      intro c j hj; rw [Function.update_of_ne hj]
    rw [if_pos (hx 0), if_pos (hx 1)]
    have hy : ∀ c : Fin 2, (∀ j, j ≠ i → Function.update x i c j = y j) ↔
        (∀ j, j ≠ i → x j = y j) := by
      intro c
      constructor
      · intro h j hj; have := h j hj; rwa [Function.update_of_ne hj] at this
      · intro h j hj; rw [Function.update_of_ne hj]; exact h j hj
    simp only [hy]
    have hσ' := congrFun (congrFun hσ (x i)) (y i)
    rw [mul_apply, Fin.sum_univ_two] at hσ'
    rw [one_apply]
    by_cases h : ∀ j, j ≠ i → x j = y j
    · rw [if_pos h]
      by_cases hxy : x = y
      · subst hxy; rw [if_pos rfl]; rw [one_apply_eq] at hσ'; linear_combination hσ'
      · rw [if_neg hxy]
        have hi : x i ≠ y i := by
          intro hi; apply hxy; funext j; by_cases hj : j = i
          · subst hj; exact hi
          · exact h j hj
        rw [one_apply_ne hi] at hσ'; linear_combination hσ'
    · rw [if_neg h]
      have hxy : x ≠ y := by rintro rfl; exact h (fun j _ => rfl)
      rw [if_neg hxy]; ring
  · simp [Function.update_eq_iff]
  · intro z _ hz
    simp only [siteOp]
    by_cases h1 : ∀ j, j ≠ i → x j = z j
    · exfalso
      rcases Fin.exists_fin_two.mp ⟨z i, rfl⟩ with hz0 | hz1
      · apply hz.1; funext j; by_cases hj : j = i
        · subst hj; simp [hz0]
        · rw [Function.update_of_ne hj]; exact (h1 j hj).symm
      · apply hz.2; funext j; by_cases hj : j = i
        · subst hj; simp [hz1]
        · rw [Function.update_of_ne hj]; exact (h1 j hj).symm
    · rw [if_neg h1]; ring
  · simp
  · simp

lemma pair_ne (M : ℕ) (i i' : Fin M) (hii : i ≠ i') :
    siteOp M pauliX i * siteOp M pauliX i' + siteOp M pauliY i * siteOp M pauliY i' +
      siteOp M pauliZ i * siteOp M pauliZ i' = (2 : ℂ) • swapOp M i i' - 1 := by
  ext x y
  simp only [Matrix.add_apply, siteOp_mul_ne M _ i i' hii, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, swapOp, one_apply]
  have hp := pauli_sum (x i) (y i) (x i') (y i')
  by_cases hoff : ∀ j, j ≠ i → j ≠ i' → x j = y j
  · simp only [if_pos hoff, mul_one]
    rw [show pauliX (x i) (y i) * pauliX (x i') (y i') + pauliY (x i) (y i) * pauliY (x i') (y i') +
      pauliZ (x i) (y i) * pauliZ (x i') (y i') = _ from hp]
    have e1 : (y = x ∘ Equiv.swap i i') ↔ (x i = y i' ∧ y i = x i') := by
      constructor
      · rintro rfl; simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
      · rintro ⟨h1, h2⟩; funext j
        by_cases hj : j = i
        · subst hj; simp [h2]
        · by_cases hj' : j = i'
          · subst hj'; simp [h1]
          · simp [Equiv.swap_apply_of_ne_of_ne hj hj', hoff j hj hj']
    have e2 : (x = y) ↔ (x i = y i ∧ x i' = y i') := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; funext j
        by_cases hj : j = i
        · subst hj; exact h1
        · by_cases hj' : j = i'
          · subst hj'; exact h2
          · exact hoff j hj hj'
    simp only [e1, e2]
  · simp only [if_neg hoff, mul_zero]
    have e1 : ¬ (y = x ∘ Equiv.swap i i') := by
      rintro rfl; apply hoff; intro j hj hj'; simp [Equiv.swap_apply_of_ne_of_ne hj hj']
    have e2 : ¬ (x = y) := by rintro rfl; exact hoff (fun j _ _ => rfl)
    simp only [if_neg e1, if_neg e2]; ring

lemma pair_comm (M : ℕ) (i i' : Fin M) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (siteOp M pauliX i * siteOp M pauliX i' + siteOp M pauliY i * siteOp M pauliY i' +
      siteOp M pauliZ i * siteOp M pauliZ i') * tpow B M =
    tpow B M * (siteOp M pauliX i * siteOp M pauliX i' + siteOp M pauliY i * siteOp M pauliY i' +
      siteOp M pauliZ i * siteOp M pauliZ i') := by
  by_cases hii : i = i'
  · subst hii
    rw [siteOp_mul_self M _ (pauli_sq _ (Or.inl rfl)), siteOp_mul_self M _ (pauli_sq _ (Or.inr (Or.inl rfl))),
      siteOp_mul_self M _ (pauli_sq _ (Or.inr (Or.inr rfl)))]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
  · rw [pair_ne M i i' hii, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      swapOp_comm, Matrix.one_mul, Matrix.mul_one]

lemma casimir_eq (M : ℕ) : casimir M = (1 / 4 : ℂ) • ∑ i', ∑ i,
    (siteOp M pauliX i * siteOp M pauliX i' + siteOp M pauliY i * siteOp M pauliY i' +
      siteOp M pauliZ i * siteOp M pauliZ i') := by
  simp only [casimir, totalSpin, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_add_distrib, smul_add, ← Finset.smul_sum, smul_smul]
  norm_num

lemma casimir_comm (M : ℕ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    casimir M * tpow B M = tpow B M * casimir M := by
  rw [casimir_eq, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i' _
  exact pair_comm M i' i B

lemma tpow_conjTranspose (M : ℕ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (tpow B M)ᴴ = tpow Bᴴ M := by
  ext x y
  simp [tpow, conjTranspose_apply, star_prod]

lemma toEuclideanLin_mul' {n : Type} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ) :
    Matrix.toEuclideanLin (X * Y) = (Matrix.toEuclideanLin X).comp (Matrix.toEuclideanLin Y) := by
  ext v
  simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]

lemma isoProj_comm (M N : ℕ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    isoProj M N * tpow B M = tpow B M * isoProj M N := by
  set C' := casimir M - (((N : ℂ) / 2) * ((N : ℂ) / 2 + 1)) • (1 : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ)
    with hC'
  have hcomm : ∀ B' : Matrix (Fin 2) (Fin 2) ℂ, C' * tpow B' M = tpow B' M * C' := by
    intro B'
    rw [hC', Matrix.sub_mul, Matrix.mul_sub, casimir_comm, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
  set K := LinearMap.ker (Matrix.toEuclideanLin C') with hK
  have hinv : ∀ B' : Matrix (Fin 2) (Fin 2) ℂ, ∀ k ∈ K, Matrix.toEuclideanLin (tpow B' M) k ∈ K := by
    intro B' k hk
    rw [hK, LinearMap.mem_ker] at hk ⊢
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul', hcomm, toEuclideanLin_mul',
      LinearMap.comp_apply, hk, map_zero]
  have hinvo : ∀ q ∈ Kᗮ, Matrix.toEuclideanLin (tpow B M) q ∈ Kᗮ := by
    intro q hq
    rw [Submodule.mem_orthogonal] at hq ⊢
    intro k hk
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      tpow_conjTranspose]
    exact hq _ (hinv _ k hk)
  have hP : ∀ v, K.starProjection (Matrix.toEuclideanLin (tpow B M) v) =
      Matrix.toEuclideanLin (tpow B M) (K.starProjection v) := by
    intro v
    have hp : K.starProjection v ∈ K := Submodule.starProjection_apply_mem K v
    have hq : v - K.starProjection v ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal v
    have hv : v = K.starProjection v + (v - K.starProjection v) := by abel
    conv_lhs => rw [hv, map_add, map_add]
    rw [Submodule.starProjection_eq_self_iff.mpr (hinv B _ hp),
      (Submodule.starProjection_apply_eq_zero_iff K).mpr (hinvo _ hq), add_zero]
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_mul', toEuclideanLin_mul']
  unfold isoProj
  rw [LinearEquiv.apply_symm_apply]
  refine LinearMap.ext (fun v => ?_)
  simp only [LinearMap.comp_apply]
  exact hP v


lemma tpow_mul (M : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    tpow (A * B) M = tpow A M * tpow B M := by
  ext x y
  simp only [tpow, mul_apply]
  rw [Fintype.prod_sum (fun i c => A (x i) c * B c (y i))]
  apply Finset.sum_congr rfl; intro z _
  rw [Finset.prod_mul_distrib]

lemma tpow_one (M : ℕ) : tpow (1 : Matrix (Fin 2) (Fin 2) ℂ) M = 1 := by
  ext x y
  simp only [tpow, one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma tpow_smul (M : ℕ) (c : ℂ) (E : Matrix (Fin 2) (Fin 2) ℂ) :
    tpow (c • E) M = c ^ M • tpow E M := by
  ext x y
  simp only [tpow, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The trace functional `X ↦ Tr[Π_λ D_η^{⊗M}(X)]` on product operators. -/
lemma trace_iso_tpow (M N : ℕ) (η : ℝ) (u v : Fin 2 → ℂ) (hg : (∑ i, conj (v i) * u i) ≠ 0) :
    (isoProj M N * tpow (depol η (vecMulVec u (star v))) M).trace =
      (∑ i, conj (v i) * u i) ^ M *
        (isoProj M N * tpow (Matrix.diagonal ![(((1 + η) / 2 : ℝ) : ℂ), (((1 - η) / 2 : ℝ) : ℂ)]) M).trace := by
  set g := ∑ i, conj (v i) * u i with hgdef
  set S : Matrix (Fin 2) (Fin 2) ℂ := !![u 0, -star (v 1); u 1, star (v 0)] with hS
  set Si : Matrix (Fin 2) (Fin 2) ℂ := g⁻¹ • !![star (v 0), star (v 1); -u 1, u 0] with hSi
  set D : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![(((1 + η) / 2 : ℝ) : ℂ), (((1 - η) / 2 : ℝ) : ℂ)] with hD
  have hg' : g = conj (v 0) * u 0 + conj (v 1) * u 1 := by
    rw [hgdef, Fin.sum_univ_two]
  have hSiS : Si * S = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [hS, hSi, mul_apply, Fin.sum_univ_two, one_apply, Complex.star_def] <;>
      field_simp <;> rw [hg'] <;> ring
  have hDg : (!![g * (((1 + η) / 2 : ℝ) : ℂ), 0; 0, g * (((1 - η) / 2 : ℝ) : ℂ)] :
      Matrix (Fin 2) (Fin 2) ℂ) = g • D := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [hD, Matrix.diagonal]
  have hA : depol η (vecMulVec u (star v)) = S * (g • D) * Si := by
    rw [← hDg]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [hS, hSi, depol, mul_apply, Fin.sum_univ_two, vecMulVec_apply,
        Matrix.trace_fin_two, Complex.star_def] <;> field_simp <;> (try rw [hg']) <;>
      push_cast <;> ring
  rw [hA, tpow_mul, tpow_mul, tpow_smul]
  have e1 : isoProj M N * (tpow S M * (g ^ M • tpow D M) * tpow Si M) =
      tpow S M * (isoProj M N * (g ^ M • tpow D M) * tpow Si M) := by
    have h := isoProj_comm M N S
    calc isoProj M N * (tpow S M * (g ^ M • tpow D M) * tpow Si M)
        = (isoProj M N * tpow S M) * ((g ^ M • tpow D M) * tpow Si M) := by
          simp only [Matrix.mul_assoc]
      _ = (tpow S M * isoProj M N) * ((g ^ M • tpow D M) * tpow Si M) := by rw [h]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e1, Matrix.trace_mul_comm]
  rw [show isoProj M N * (g ^ M • tpow D M) * tpow Si M * tpow S M =
      isoProj M N * (g ^ M • tpow D M) * (tpow Si M * tpow S M) by simp only [Matrix.mul_assoc]]
  rw [← tpow_mul, hSiS, tpow_one, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

lemma trace_X (M : ℕ) (u v : Fin 2 → ℂ) :
    (symRestrict M (tpow (vecMulVec u (star v)) M)).trace = (∑ i, conj (v i) * u i) ^ M := by
  rw [symRestrict, tpow_vecMulVec, conj_vecMulVec]
  have h1 : (vecMulVec ((dickeIso M)ᴴ *ᵥ (fun x : Fin M → Fin 2 => ∏ i, u (x i)))
      (star ((dickeIso M)ᴴ *ᵥ (fun x : Fin M → Fin 2 => ∏ i, v (x i))))).trace =
      star ((dickeIso M)ᴴ *ᵥ (fun x : Fin M → Fin 2 => ∏ i, v (x i))) ⬝ᵥ
        ((dickeIso M)ᴴ *ᵥ (fun x : Fin M → Fin 2 => ∏ i, u (x i))) := by
    simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, Pi.star_apply]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [h1, Matrix.star_mulVec, conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
    sym_fix]
  simp only [dotProduct, Pi.star_apply, Matrix.vecMul, star_prod]
  rw [show (∑ x : Fin M → Fin 2, (∏ i, star (v (x i))) * ∏ i, u (x i)) =
      ∑ x : Fin M → Fin 2, ∏ i, (star (v (x i)) * u (x i)) by
    apply Finset.sum_congr rfl; intro x _; rw [Finset.prod_mul_distrib]]
  rw [← Fintype.prod_sum (fun (_ : Fin M) (c : Fin 2) => star (v c) * u c)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.star_def]

lemma span_fcol (M : ℕ) :
    Submodule.span ℂ {Y : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ |
        ∃ a b : Fin (M + 1), Y = vecMulVec (fcol M ((a : ℕ) : ℝ)) (star (fcol M ((b : ℕ) : ℝ)))} = ⊤ := by
  set W := Submodule.span ℂ {Y : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ |
        ∃ a b : Fin (M + 1), Y = vecMulVec (fcol M ((a : ℕ) : ℝ)) (star (fcol M ((b : ℕ) : ℝ)))}
    with hW
  let F : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := fun j a => fcol M ((a : ℕ) : ℝ) j
  have hF : F = Matrix.diagonal (fun j : Fin (M + 1) => (Real.sqrt (M.choose j) : ℂ)) *
      (Matrix.vandermonde (fun a : Fin (M + 1) => (((a : ℕ) : ℝ) : ℂ)))ᵀ := by
    ext j a
    simp [F, fcol, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  have hdet : F.det ≠ 0 := by
    rw [hF, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    apply mul_ne_zero
    · rw [Finset.prod_ne_zero_iff]
      intro j _
      have hj : (j : ℕ) ≤ M := Nat.lt_succ_iff.mp j.2
      have hpos : (0 : ℝ) < M.choose j := by exact_mod_cast Nat.choose_pos hj
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    · rw [Matrix.det_vandermonde_ne_zero_iff]
      intro a b hab
      simp only [Complex.ofReal_natCast, Nat.cast_inj] at hab
      exact Fin.ext hab
  have hinv : F * F⁻¹ = 1 := Matrix.mul_nonsing_inv F (isUnit_iff_ne_zero.mpr hdet)
  have hcol : ∀ k : Fin (M + 1), (Pi.single k 1 : Fin (M + 1) → ℂ) =
      ∑ a, F⁻¹ a k • fcol M ((a : ℕ) : ℝ) := by
    intro k
    ext j
    have := congrFun (congrFun hinv j) k
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [← this]
    apply Finset.sum_congr rfl; intro a _
    simp only [F]; ring
  have hsingle : ∀ k l : Fin (M + 1), Matrix.single k l (1 : ℂ) ∈ W := by
    intro k l
    have he : Matrix.single k l (1 : ℂ) =
        vecMulVec (Pi.single k 1 : Fin (M + 1) → ℂ) (star (Pi.single l 1 : Fin (M + 1) → ℂ)) := by
      ext i j
      simp only [Matrix.single_apply, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
      split_ifs <;> simp_all
    rw [he, hcol k, hcol l, vecMulVec_sum]
    apply Submodule.sum_mem; intro a _
    apply Submodule.sum_mem; intro b _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨a, b, rfl⟩
  rw [eq_top_iff]
  intro X _
  rw [Matrix.matrix_eq_sum_single X]
  apply Submodule.sum_mem; intro k _
  apply Submodule.sum_mem; intro l _
  have : Matrix.single k l (X k l) = X k l • Matrix.single k l (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (hsingle k l)

/-- The constant `K = Tr[Π_λ diag(a,b)^{⊗M}]`. -/
noncomputable def Kc (η : ℝ) (M N : ℕ) : ℂ :=
  (isoProj M N * tpow (Matrix.diagonal ![(((1 + η) / 2 : ℝ) : ℂ), (((1 - η) / 2 : ℝ) : ℂ)]) M).trace

/-- `X ↦ Tr[Π_λ D_η^{⊗M}(X)] − K Tr X` as a linear functional. -/
noncomputable def phiL (η : ℝ) (M N : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ →ₗ[ℂ] ℂ where
  toFun X := (isoProj M N * mapTpow (depol η) M (symLift M X)).trace - Kc η M N * X.trace
  map_add' X Y := by
    simp only [symLift_add, mapTpow_add, Matrix.mul_add, Matrix.trace_add]; ring
  map_smul' c X := by
    simp only [symLift_smul, mapTpow_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      RingHom.id_apply]; ring

lemma uvec_ip (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (∑ i, conj (uvec s i) * uvec t i) ≠ 0 := by
  have hr : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hr' : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [Fin.sum_univ_two]
  simp only [uvec, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  apply Complex.ofReal_ne_zero.mpr
  apply ne_of_gt
  have : 0 < (Real.sqrt (1 + s ^ 2))⁻¹ * (Real.sqrt (1 + t ^ 2))⁻¹ := by positivity
  have : 0 ≤ s / Real.sqrt (1 + s ^ 2) * (t / Real.sqrt (1 + t ^ 2)) := by positivity
  linarith

lemma phiL_gen (η : ℝ) (M N : ℕ) (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    phiL η M N (vecMulVec (fcol M t) (star (fcol M s))) = 0 := by
  have hX : symRestrict M (tpow (Matrix.vecMulVec (uvec t) (star (uvec s))) M) =
      (((((Real.sqrt (1 + t ^ 2)) ^ M)⁻¹ : ℝ) : ℂ) *
        star ((((Real.sqrt (1 + s ^ 2)) ^ M)⁻¹ : ℝ) : ℂ)) •
          vecMulVec (fcol M t) (star (fcol M s)) := by
    rw [symRestrict, tpow_vecMulVec, conj_vecMulVec, dicke_uvec, dicke_uvec, vecMulVec_smul_smul]
  set c : ℂ := ((((Real.sqrt (1 + t ^ 2)) ^ M)⁻¹ : ℝ) : ℂ) *
    star ((((Real.sqrt (1 + s ^ 2)) ^ M)⁻¹ : ℝ) : ℂ) with hc
  have hr : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hr' : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hc0 : c ≠ 0 := by
    rw [hc, Complex.star_def, Complex.conj_ofReal]
    have h1 : ((Real.sqrt (1 + t ^ 2)) ^ M)⁻¹ ≠ 0 := by positivity
    have h2 : ((Real.sqrt (1 + s ^ 2)) ^ M)⁻¹ ≠ 0 := by positivity
    exact mul_ne_zero (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hval : phiL η M N (symRestrict M (tpow (Matrix.vecMulVec (uvec t) (star (uvec s))) M)) = 0 := by
    show (isoProj M N * mapTpow (depol η) M (symLift M _)).trace - Kc η M N * (symRestrict M _).trace = 0
    rw [symLift_symRestrict_tpow, mapTpow_tpow, trace_iso_tpow M N η _ _ (uvec_ip t s ht hs),
      trace_X, Kc]
    ring
  rw [hX, map_smul, smul_eq_mul] at hval
  exact (mul_eq_zero.mp hval).resolve_left hc0

lemma phiL_zero (η : ℝ) (M N : ℕ) : phiL η M N = 0 := by
  apply LinearMap.ext_on (span_fcol M)
  rintro Y ⟨a, b, rfl⟩
  rw [LinearMap.zero_apply]
  exact phiL_gen η M N _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end P27

open P27 in
/-- Lemma II.1 (arXiv:2609.39747v3, p. 11). For `η ∈ [0,1]` and a sector `N` of `M`, the sector
probability `Tr[Π_λ D_η^{⊗M}(ρ)]` (`λ = ((M+N)/2, (M−N)/2)`) is the same for every state `ρ` on
`Sym^M(ℂ²)`. -/
theorem solution (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (M N : ℕ) (hNM : N ≤ M)
    (hpar : N % 2 = M % 2) (ρ σ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ)
    (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    (isoProj M N * mapTpow (depol η) M (symLift M ρ)).trace =
      (isoProj M N * mapTpow (depol η) M (symLift M σ)).trace := by
  have h1 := LinearMap.congr_fun (phiL_zero η M N) ρ
  have h2 := LinearMap.congr_fun (phiL_zero η M N) σ
  simp only [phiL, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at h1 h2
  rw [hρ.2] at h1
  rw [hσ.2] at h2
  linear_combination h1 - h2
