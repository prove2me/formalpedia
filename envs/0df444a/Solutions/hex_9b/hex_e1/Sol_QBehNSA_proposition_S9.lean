-- Prove2me | solution 1 for QBehNSA.proposition_S9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:26:34.031904+00:00
-- url     : https://prove2.me/submissions/f5d796a6-cb74-4c18-95d1-9311754c5467

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_28.hex_0b.Def_QBehNSA_Curve
import Definitions.hex_0c.hex_19.Def_QBehNSA_LocalSet
import Definitions.hex_9d.hex_30.Def_QBehNSA_Semialgebraic
import Theorems.hex_86.hex_77.Thm_QBehNSA_proposition_S3
import Theorems.hex_b3.hex_c0.Thm_QBehNSA_lemma_S1
import Theorems.hex_04.hex_23.Thm_QBehNSA_lemma_S6

open QBehNSA
open scoped Matrix ComplexOrder
private abbrev s12I (m : ℕ) := Equiv.Perm (Fin 4) × Fin m

/-- Block-diagonal operator `⊕_σ x σ`. -/
private def s12blk {m : ℕ} (x : Equiv.Perm (Fin 4) → Matrix (Fin m) (Fin m) ℂ) :
    Matrix (s12I m) (s12I m) ℂ :=
  fun p q => if p.1 = q.1 then x p.1 p.2 q.2 else 0

private lemma s12blk_psd {m : ℕ} (x : Equiv.Perm (Fin 4) → Matrix (Fin m) (Fin m) ℂ)
    (hx : ∀ σ, (x σ).PosSemidef) : (s12blk x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext ⟨σ, a⟩ ⟨τ, b⟩
    simp only [s12blk, Matrix.conjTranspose_apply]
    by_cases h : σ = τ
    · subst h
      simp only [if_true]
      exact (hx σ).1.apply a b
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  · intro z
    have : star z ⬝ᵥ (s12blk x *ᵥ z) =
        ∑ σ, star (fun a => z (σ, a)) ⬝ᵥ (x σ *ᵥ fun a => z (σ, a)) := by
      simp only [dotProduct, Matrix.mulVec, s12blk, Fintype.sum_prod_type, Pi.star_apply]
      refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun a _ => ?_))
      congr 1
      rw [Finset.sum_eq_single σ]
      · simp
      · intro τ _ hτ
        simp [Ne.symm hτ]
      · intro h; exact absurd (Finset.mem_univ σ) h
    rw [this]
    exact Finset.sum_nonneg (fun σ _ => (hx σ).dotProduct_mulVec_nonneg _)

private lemma s12blk_one {m : ℕ} :
    (1 : Matrix (s12I m) (s12I m) ℂ) = s12blk (fun _ => 1) := by
  ext ⟨σ, a⟩ ⟨τ, b⟩
  simp only [s12blk, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : σ = τ
  · subst h; simp
  · simp [h]

private lemma s12blk_sub {m : ℕ} (x y : Equiv.Perm (Fin 4) → Matrix (Fin m) (Fin m) ℂ) :
    s12blk x - s12blk y = s12blk (fun σ => x σ - y σ) := by
  ext ⟨σ, a⟩ ⟨τ, b⟩
  simp only [s12blk, Matrix.sub_apply]
  split_ifs <;> simp

/-- The indicator vectors `w_σ = Σ_a |σ a⟩|σ a⟩`. -/
private def s12v {m : ℕ} (σ : Equiv.Perm (Fin 4)) : s12I m × s12I m → ℂ :=
  fun q => if q.1.1 = σ ∧ q.2.1 = σ ∧ q.1.2 = q.2.2 then 1 else 0

private lemma s12v_sum {m : ℕ} (σ : Equiv.Perm (Fin 4)) (f : s12I m × s12I m → ℂ) :
    ∑ q, s12v σ q * f q = ∑ a, f ((σ, a), (σ, a)) := by
  simp only [s12v, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single σ]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_eq_single σ]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro τ _ hτ
      apply Finset.sum_eq_zero
      intro b _
      simp [hτ]
    · intro h; exact absurd (Finset.mem_univ σ) h
  · intro τ _ hτ
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro τ' _
    apply Finset.sum_eq_zero
    intro b _
    simp [hτ]
  · intro h; exact absurd (Finset.mem_univ σ) h

/-- The state `(1/(24 m)) Σ_σ |w_σ⟩⟨w_σ|`. -/
private noncomputable def s12ρ (m : ℕ) : Matrix (s12I m × s12I m) (s12I m × s12I m) ℂ :=
  ((1 / (24 * m) : ℝ) : ℂ) • ∑ σ : Equiv.Perm (Fin 4),
    Matrix.replicateCol (Fin 1) (s12v σ) * (Matrix.replicateCol (Fin 1) (s12v σ))ᴴ

private lemma s12v_star {m : ℕ} (σ : Equiv.Perm (Fin 4)) (q : s12I m × s12I m) :
    star (s12v σ q) = s12v σ q := by
  unfold s12v; split_ifs <;> simp

/-- `Tr[ρ M] = (1/(24 m)) Σ_σ Σ_{a,a'} M_{(σa,σa),(σa',σa')}`. -/
private lemma s12ρ_trace (m : ℕ) (M : Matrix (s12I m × s12I m) (s12I m × s12I m) ℂ) :
    (s12ρ m * M).trace = ((1 / (24 * m) : ℝ) : ℂ) *
      ∑ σ : Equiv.Perm (Fin 4), ∑ a, ∑ a', M ((σ, a), (σ, a)) ((σ, a'), (σ, a')) := by
  rw [s12ρ, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.replicateCol_apply, Fin.sum_univ_one, s12v_star]
  have e : ∀ j, (∑ x, s12v σ x * M x j) * s12v σ j = s12v σ j * ∑ x, s12v σ x * M x j :=
    fun j => mul_comm _ _
  simp_rw [e]
  rw [s12v_sum]
  simp_rw [s12v_sum]
  rw [Finset.sum_comm]

private lemma s12ρ_density (m : ℕ) (hm : 0 < m) :
    (s12ρ m).PosSemidef ∧ (s12ρ m).trace = 1 := by
  refine ⟨?_, ?_⟩
  · unfold s12ρ
    exact (Matrix.posSemidef_sum _ (fun σ _ => Matrix.posSemidef_self_mul_conjTranspose _)).smul
      (Complex.zero_le_real.mpr (by positivity))
  · have := s12ρ_trace m 1
    rw [Matrix.mul_one] at this
    rw [this]
    simp only [Matrix.one_apply, Prod.mk.injEq, true_and]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    simp
    field_simp
    norm_num

private lemma s12_trace_submatrix {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix β β ℂ) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => M i i)

/-- A tensor model on arbitrary finite index types gives a point of `C_q`. -/
private lemma s12_Cq_of {IA IB : Type} [Fintype IA] [DecidableEq IA] [Fintype IB]
    [DecidableEq IB] (p : Behavior (Fin 4) (Fin 4) 2 2) (ρ : Matrix (IA × IB) (IA × IB) ℂ)
    (E : Fin 4 → Fin 2 → Matrix IA IA ℂ) (G : Fin 4 → Fin 2 → Matrix IB IB ℂ)
    (hρ : ρ.PosSemidef ∧ ρ.trace = 1)
    (hE : ∀ i, (∀ a, (E i a).PosSemidef) ∧ ∑ a, E i a = 1)
    (hG : ∀ j, (∀ b, (G j b).PosSemidef) ∧ ∑ b, G j b = 1)
    (hp : ∀ a b i j, (p (a, b, i, j) : ℂ) =
      (ρ * Matrix.kroneckerMap (· * ·) (E i a) (G j b)).trace) :
    p ∈ Cq (Fin 4) (Fin 4) 2 2 := by
  set eA := Fintype.equivFin IA
  set eB := Fintype.equivFin IB
  set e : Fin (Fintype.card IA) × Fin (Fintype.card IB) ≃ IA × IB := (eA.prodCongr eB).symm
  refine ⟨Fintype.card IA, Fintype.card IB, ρ.submatrix e e,
    fun i a => (E i a).submatrix eA.symm eA.symm, fun j b => (G j b).submatrix eB.symm eB.symm,
    ⟨hρ.1.submatrix _, ?_⟩, fun i => ⟨fun a => ((hE i).1 a).submatrix _, ?_⟩,
    fun j => ⟨fun b => ((hG j).1 b).submatrix _, ?_⟩, ?_⟩
  · rw [s12_trace_submatrix, hρ.2]
  · ext x y
    have h := congrFun (congrFun (hE i).2 (eA.symm x)) (eA.symm y)
    rw [Matrix.sum_apply] at h ⊢
    simp only [Matrix.submatrix_apply]
    rw [h]
    simp [Matrix.one_apply, eA.symm.injective.eq_iff]
  · ext x y
    have h := congrFun (congrFun (hG j).2 (eB.symm x)) (eB.symm y)
    rw [Matrix.sum_apply] at h ⊢
    simp only [Matrix.submatrix_apply]
    rw [h]
    simp [Matrix.one_apply, eB.symm.injective.eq_iff]
  · intro a b i j
    rw [hp]
    have hk : Matrix.kroneckerMap (· * ·) ((E i a).submatrix eA.symm eA.symm)
        ((G j b).submatrix eB.symm eB.symm) =
        (Matrix.kroneckerMap (· * ·) (E i a) (G j b)).submatrix e e := rfl
    rw [hk, Matrix.submatrix_mul_equiv, s12_trace_submatrix]

private lemma s12_count :
    (∀ i k : Fin 4, (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ i = k)).card = 6) ∧
    (∀ i j k l : Fin 4, i ≠ j →
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ i = k ∧ σ j = l)).card =
        if k = l then 0 else 2) := by
  decide

private lemma s12_C1 (i : Fin 4) (f : Fin 4 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 4), f (σ i) = 6 * ∑ k, f k := by
  have h : ∀ σ : Equiv.Perm (Fin 4), f (σ i) = ∑ k, if σ i = k then f k else 0 := by
    intro σ
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [h]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, s12_count.1 i k]
  simp

private lemma s12_C2 (i j : Fin 4) (hij : i ≠ j) (g : Fin 4 → Fin 4 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 4), g (σ i) (σ j) = 2 * (∑ k, ∑ l, g k l - ∑ k, g k k) := by
  have h : ∀ σ : Equiv.Perm (Fin 4),
      g (σ i) (σ j) = ∑ k, ∑ l, if σ i = k ∧ σ j = l then g k l else 0 := by
    intro σ
    rw [Finset.sum_eq_single (σ i)]
    · rw [Finset.sum_eq_single (σ j)]
      · simp
      · intro l _ hl
        simp [Ne.symm hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      apply Finset.sum_eq_zero
      intro l _
      simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h]
  rw [Finset.sum_comm]
  have h2 : ∀ k : Fin 4, (∑ σ : Equiv.Perm (Fin 4), ∑ l,
      (if σ i = k ∧ σ j = l then g k l else 0)) = ∑ l, (if k = l then 0 else 2) * g k l := by
    intro k
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      s12_count.2 i j k l hij]
    split_ifs <;> simp
  simp_rw [h2]
  have h3 : ∀ k : Fin 4, (∑ l, (if k = l then (0 : ℝ) else 2) * g k l) =
      2 * ∑ l, g k l - 2 * g k k := by
    intro k
    have : ∀ l, (if k = l then (0 : ℝ) else 2) * g k l = 2 * g k l - if k = l then 2 * g k l else 0 := by
      intro l; split_ifs <;> ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq]
    simp
  simp_rw [h3]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The outcome matrices `P` (outcome 1) and `1 − P` (outcome 0). -/
private noncomputable def s12X {m : ℕ} (P : Fin 4 → Matrix (Fin m) (Fin m) ℝ) (a : Fin 2)
    (k : Fin 4) : Matrix (Fin m) (Fin m) ℝ :=
  if a = 1 then P k else 1 - P k

private lemma s12X_props {m : ℕ} (P : Fin 4 → Matrix (Fin m) (Fin m) ℝ)
    (hP : ∀ i, (P i)ᵀ = P i ∧ P i * P i = P i) (a : Fin 2) (k : Fin 4) :
    (s12X P a k)ᵀ = s12X P a k ∧ s12X P a k * s12X P a k = s12X P a k := by
  unfold s12X
  split_ifs
  · exact hP k
  · refine ⟨by rw [Matrix.transpose_sub, Matrix.transpose_one, (hP k).1], ?_⟩
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, (hP k).2]
    abel

private lemma s12_psd_of_proj {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Qᵀ = Q ∧ Q * Q = Q) : (Q.map (fun x : ℝ => (x : ℂ))).PosSemidef := by
  have h : Q.map (fun x : ℝ => (x : ℂ)) =
      (Q.map (fun x : ℝ => (x : ℂ)))ᴴ * (Q.map (fun x : ℝ => (x : ℂ))) := by
    have hct : (Q.map (fun x : ℝ => (x : ℂ)))ᴴ = Q.map (fun x : ℝ => (x : ℂ)) := by
      ext i j
      have := congrFun (congrFun hQ.1 i) j
      simp only [Matrix.transpose_apply] at this
      simp [Matrix.conjTranspose_apply, this]
    rw [hct]
    ext i j
    have := congrFun (congrFun hQ.2 i) j
    simp only [Matrix.mul_apply, Matrix.map_apply] at this ⊢
    rw [← this]
    push_cast
    rfl
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma s12_sumX {m : ℕ} (P : Fin 4 → Matrix (Fin m) (Fin m) ℝ) (k : Fin 4) :
    ∑ a : Fin 2, s12X P a k = 1 := by
  rw [Fin.sum_univ_two]
  simp [s12X]

/-- The curve values from the averaged traces. -/
private lemma s12_values {m : ℕ} (hm : 0 < m) (P : Fin 4 → Matrix (Fin m) (Fin m) ℝ)
    (hP : ∀ i, (P i)ᵀ = P i ∧ P i * P i = P i) (α : ℝ) (hS : ∑ i, P i = α • 1)
    (a b : Fin 2) (i j : Fin 4) :
    curve α (a, b, i, j) = 1 / (24 * m) *
      ∑ σ : Equiv.Perm (Fin 4), (s12X P a (σ i) * s12X P b (σ j)).trace := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hF1 : ∑ k, (P k).trace = α * m := by
    rw [← Matrix.trace_sum, hS, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hF2 : ∑ k, ∑ l, (P k * P l).trace = α ^ 2 * m := by
    have : ∑ k, ∑ l, (P k * P l).trace = ((∑ k, P k) * (∑ l, P l)).trace := by
      rw [Finset.sum_mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Matrix.trace_sum]
    rw [this, hS, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ring
  have hF3 : ∀ k, (P k * P k).trace = (P k).trace := fun k => by rw [(hP k).2]
  have htr1 : (1 : Matrix (Fin m) (Fin m) ℝ).trace = m := by simp
  -- traces of products of outcome matrices
  have T11 : ∀ k l, (s12X P 1 k * s12X P 1 l).trace = (P k * P l).trace := by
    intro k l; simp [s12X]
  have T10 : ∀ k l, (s12X P 1 k * s12X P 0 l).trace = (P k).trace - (P k * P l).trace := by
    intro k l; simp [s12X, mul_sub, Matrix.trace_sub]
  have T01 : ∀ k l, (s12X P 0 k * s12X P 1 l).trace = (P l).trace - (P k * P l).trace := by
    intro k l; simp [s12X, sub_mul, Matrix.trace_sub]
  have T00 : ∀ k l, (s12X P 0 k * s12X P 0 l).trace =
      m - (P k).trace - (P l).trace + (P k * P l).trace := by
    intro k l
    simp only [s12X, show ¬ ((0 : Fin 2) = 1) from by decide, if_false]
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, htr1]
    ring
  have hA : ∑ k : Fin 4, ∑ _l : Fin 4, (P k).trace = 4 * (α * m) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, hF1]; norm_num
  have hB : ∑ _k : Fin 4, ∑ l : Fin 4, (P l).trace = 4 * (α * m) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hF1]
    norm_num
  have hC : ∑ _k : Fin 4, ∑ _l : Fin 4, (m : ℝ) = 16 * m := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hD : ∑ _k : Fin 4, (m : ℝ) = 4 * m := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hE3 : ∑ k : Fin 4, (P k * P k).trace = α * m := by simp only [hF3, hF1]
  by_cases hij : i = j
  · subst hij
    have hc : ∀ a b : Fin 2, ∑ σ : Equiv.Perm (Fin 4), (s12X P a (σ i) * s12X P b (σ i)).trace =
        6 * ∑ k, (s12X P a k * s12X P b k).trace := fun a b =>
      s12_C1 i (fun k => (s12X P a k * s12X P b k).trace)
    rw [hc]
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl <;>
    simp only [T11, T10, T01, T00, Finset.sum_sub_distrib, Finset.sum_add_distrib, hE3, hF1,
      hD, sub_self] <;>
    simp only [curve, if_true] <;> norm_num <;> field_simp <;> ring
  · have hc : ∀ a b : Fin 2, ∑ σ : Equiv.Perm (Fin 4), (s12X P a (σ i) * s12X P b (σ j)).trace =
        2 * (∑ k, ∑ l, (s12X P a k * s12X P b l).trace - ∑ k, (s12X P a k * s12X P b k).trace) :=
      fun a b => s12_C2 i j hij (fun k l => (s12X P a k * s12X P b l).trace)
    rw [hc]
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl <;>
    simp only [T11, T10, T01, T00, Finset.sum_sub_distrib, Finset.sum_add_distrib, hE3, hF1,
      hF2, hA, hB, hC, hD, sub_self] <;>
    simp only [curve, hij, if_false] <;> norm_num <;> field_simp <;> ring

/-- The points `p_{2 − 2/m}` lie in `C_q` (Proposition S3 plus a permutation-averaged maximally
entangled model). -/
private lemma s12blk_add {m : ℕ} (x y : Equiv.Perm (Fin 4) → Matrix (Fin m) (Fin m) ℂ) :
    s12blk x + s12blk y = s12blk (fun σ => x σ + y σ) := by
  ext ⟨σ, a⟩ ⟨τ, b⟩
  simp only [s12blk, Matrix.add_apply]
  split_ifs <;> simp

private lemma s12_povm {m : ℕ} (P : Fin 4 → Matrix (Fin m) (Fin m) ℝ)
    (hP : ∀ i, (P i)ᵀ = P i ∧ P i * P i = P i) (i : Fin 4) :
    (∀ a, (s12blk (fun σ => (s12X P a (σ i)).map (fun x : ℝ => (x : ℂ)))).PosSemidef) ∧
      ∑ a, s12blk (fun σ => (s12X P a (σ i)).map (fun x : ℝ => (x : ℂ))) = 1 := by
  refine ⟨fun a => s12blk_psd _ (fun σ => s12_psd_of_proj _ (s12X_props P hP a (σ i))), ?_⟩
  rw [Fin.sum_univ_two, s12blk_add, s12blk_one]
  congr 1
  funext σ
  have h := s12_sumX P (σ i)
  rw [Fin.sum_univ_two] at h
  ext c d
  have := congrFun (congrFun h c) d
  simp only [Matrix.add_apply] at this
  simp only [Matrix.add_apply, Matrix.map_apply]
  rw [← Complex.ofReal_add, this]
  simp [Matrix.one_apply]
  split_ifs <;> simp

private lemma s12_curve_mem (m : ℕ) (hm : 3 ≤ m) :
    curve (2 - 2 / (m : ℝ)) ∈ Cq (Fin 4) (Fin 4) 2 2 := by
  obtain ⟨P, hP, hS⟩ := proposition_S3 m hm
  have hm0 : 0 < m := by omega
  refine s12_Cq_of (curve (2 - 2 / (m : ℝ))) (s12ρ m)
    (fun i a => s12blk (fun σ => (s12X P a (σ i)).map (fun x : ℝ => (x : ℂ))))
    (fun j b => s12blk (fun σ => (s12X P b (σ j)).map (fun x : ℝ => (x : ℂ))))
    (s12ρ_density m hm0) (fun i => s12_povm P hP i) (fun j => s12_povm P hP j) ?_
  intro a b i j
  rw [s12ρ_trace, s12_values hm0 P hP _ hS a b i j]
  push_cast
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [Matrix.kroneckerMap_apply, s12blk, if_true, Matrix.map_apply]
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
  have hsym := congrFun (congrFun (s12X_props P hP b (σ j)).1 d) c
  simp only [Matrix.transpose_apply] at hsym
  rw [hsym]

/-- Coordinate polynomials of the curve `α ↦ p_α`. -/
private noncomputable def s12cp (x : Fin 2 × Fin 2 × Fin 4 × Fin 4) : Polynomial ℝ :=
  if x.2.2.1 = x.2.2.2 then
    (if x.1 = 1 ∧ x.2.1 = 1 then Polynomial.C (1 / 4) * Polynomial.X
     else if x.1 = 0 ∧ x.2.1 = 0 then 1 - Polynomial.C (1 / 4) * Polynomial.X
     else 0)
  else
    (if x.1 = 1 ∧ x.2.1 = 1 then Polynomial.C (1 / 12) * (Polynomial.X * (Polynomial.X - 1))
     else if x.1 = 0 ∧ x.2.1 = 0 then
       Polynomial.C (1 / 12) * ((3 - Polynomial.X) * (4 - Polynomial.X))
     else Polynomial.C (1 / 12) * (Polynomial.X * (4 - Polynomial.X)))

private lemma s12_curve_eval (α : ℝ) (x : Fin 2 × Fin 2 × Fin 4 × Fin 4) :
    curve α x = (s12cp x).eval α := by
  unfold curve s12cp
  split_ifs <;> simp <;> ring


/-- The arithmetic of the two spectral reflections `x ↦ 2 − x` and `x ↦ 2α − 2 − x`. -/
private lemma s2_formula1 (α : ℝ) (h1 : 1 < α) (j : ℕ) (hj : (j : ℝ) * (4 - 2 * α) = α) :
    ∃ m : ℕ, 3 ≤ m ∧ α = 2 - 2 / (m : ℝ) := by
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp at hj; linarith
    · exact h
  refine ⟨2 * j + 1, by omega, ?_⟩
  have hpos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
  push_cast
  field_simp
  nlinarith [hj]

private lemma s2_formula2 (α : ℝ) (h1 : 1 < α) (j : ℕ)
    (hj : 2 * α - 2 - (j : ℝ) * (4 - 2 * α) = 0) :
    ∃ m : ℕ, 3 ≤ m ∧ α = 2 - 2 / (m : ℝ) := by
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp at hj; linarith
    · exact h
  refine ⟨2 * j + 2, by omega, ?_⟩
  have hpos : (0 : ℝ) < 2 * (j : ℝ) + 2 := by positivity
  push_cast
  field_simp
  nlinarith [hj]

private lemma s2_chain (S : Set ℝ) (α : ℝ) (h1 : 1 < α) (h2 : α < 2) (hne : S.Nonempty)
    (hsub : ∀ x ∈ S, 0 ≤ x ∧ x ≤ α) (hR1 : ∀ x ∈ S, 0 < x → 2 - x ∈ S)
    (hR2 : ∀ x ∈ S, x < α → 2 * α - 2 - x ∈ S) :
    ∃ m : ℕ, 3 ≤ m ∧ α = 2 - 2 / (m : ℝ) := by
  set d : ℝ := 4 - 2 * α with hd
  have hdpos : 0 < d := by linarith
  -- descent
  have descent : ∀ n : ℕ, ∀ x ∈ S, x < n * d →
      0 ∈ S ∨ (α ∈ S ∧ ∃ k : ℕ, 2 - (x - k * d) = α) := by
    intro n
    induction n with
    | zero =>
      intro x hx hlt
      have := (hsub x hx).1
      simp at hlt
      linarith
    | succ n ih =>
      intro x hx hlt
      rcases eq_or_lt_of_le (hsub x hx).1 with h0 | hpos
      · left; rw [h0]; exact hx
      · have hy := hR1 x hx hpos
        rcases eq_or_lt_of_le (hsub _ hy).2 with hyα | hyα
        · right
          refine ⟨hyα ▸ hy, 0, ?_⟩
          simpa using hyα
        · have hz := hR2 _ hy hyα
          have hz' : 2 * α - 2 - (2 - x) = x - d := by rw [hd]; ring
          rw [hz'] at hz
          have hlt' : x - d < n * d := by push_cast at hlt; nlinarith
          rcases ih (x - d) hz hlt' with h | ⟨hα, k, hk⟩
          · left; exact h
          · right
            refine ⟨hα, k + 1, ?_⟩
            push_cast
            rw [← hk]; ring
  have descent' : ∀ x ∈ S, 0 ∈ S ∨ (α ∈ S ∧ ∃ k : ℕ, 2 - (x - k * d) = α) := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (x / d)
    exact descent n x hx (by rw [div_lt_iff₀ hdpos] at hn; linarith)
  -- ascent from 0
  have ascent : 0 ∈ S → ∃ m : ℕ, 3 ≤ m ∧ α = 2 - 2 / (m : ℝ) := by
    intro h0
    have key : ∀ k : ℕ, ((k : ℝ) * d ∈ S) ∨
        (∃ j : ℕ, (j : ℝ) * d = α ∨ 2 * α - 2 - (j : ℝ) * d = 0) := by
      intro k
      induction k with
      | zero => left; simpa using h0
      | succ k ih =>
        rcases ih with hk | hj
        · rcases eq_or_lt_of_le (hsub _ hk).2 with hkα | hkα
          · right; exact ⟨k, Or.inl hkα⟩
          · have hw := hR2 _ hk hkα
            rcases eq_or_lt_of_le (hsub _ hw).1 with hw0 | hw0
            · right; exact ⟨k, Or.inr hw0.symm⟩
            · left
              have := hR1 _ hw hw0
              have e : 2 - (2 * α - 2 - (k : ℝ) * d) = ((k + 1 : ℕ) : ℝ) * d := by
                push_cast; rw [hd]; ring
              rw [e] at this
              exact this
        · right; exact hj
    obtain ⟨k, hk⟩ := exists_nat_gt (α / d)
    rcases key k with hmem | ⟨j, hj | hj⟩
    · have := (hsub _ hmem).2
      rw [div_lt_iff₀ hdpos] at hk
      linarith
    · exact s2_formula1 α h1 j (by rw [hd] at hj; exact hj)
    · exact s2_formula2 α h1 j (by rw [hd] at hj; exact hj)
  obtain ⟨x0, hx0⟩ := hne
  rcases descent' x0 hx0 with h0 | ⟨hα, -⟩
  · exact ascent h0
  · rcases descent' α hα with h0 | ⟨-, k, hk⟩
    · exact ascent h0
    · apply s2_formula2 α h1 k
      rw [hd] at hk
      linarith

private lemma s9_S2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (P : Fin 4 → H →L[ℂ] H) (hP : ∀ i, IsStarProjection (P i))
    (α : ℝ) (h1 : 1 < α) (h2 : α < 2) (hsum : ∑ i, P i = (α : ℂ) • (1 : H →L[ℂ] H)) :
    ∃ m : ℕ, 3 ≤ m ∧ α = 2 - 2 / (m : ℝ) := by
  set A := P 0 + P 1 with hA
  set B := P 2 + P 3 with hB
  have hBA : B = algebraMap ℂ (H →L[ℂ] H) (α : ℂ) - A := by
    rw [Algebra.algebraMap_eq_smul_one, ← hsum, Fin.sum_univ_four, hA, hB]
    abel
  have hspecB : ∀ z : ℂ, z ∈ spectrum ℂ B ↔ (α : ℂ) - z ∈ spectrum ℂ A := by
    intro z
    rw [hBA, ← spectrum.singleton_sub_eq]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [Set.mem_singleton_iff] at ha
      subst ha
      simpa using hb
    · intro h
      exact ⟨α, rfl, (α : ℂ) - z, h, by ring⟩
  have hnn : ∀ i, 0 ≤ P i := by
    intro i
    have h : P i = star (P i) * P i := by
      rw [(hP i).isSelfAdjoint.star_eq, (hP i).isIdempotentElem.eq]
    rw [h]
    exact star_mul_self_nonneg _
  have hA0 : 0 ≤ A := add_nonneg (hnn 0) (hnn 1)
  have hB0 : 0 ≤ B := add_nonneg (hnn 2) (hnn 3)
  have hAsa : IsSelfAdjoint A := (hP 0).isSelfAdjoint.add (hP 1).isSelfAdjoint
  have hreal : ∀ (T : H →L[ℂ] H) (x : ℝ), (x : ℂ) ∈ spectrum ℂ T → x ∈ spectrum ℝ T := by
    intro T x hx
    rw [← spectrum.algebraMap_mem_iff ℂ]
    exact hx
  set S : Set ℝ := {x : ℝ | (x : ℂ) ∈ spectrum ℂ A} with hS
  apply s2_chain S α h1 h2
  · obtain ⟨z, hz⟩ := (spectrum.nonempty A : (spectrum ℂ A).Nonempty)
    refine ⟨z.re, ?_⟩
    show ((z.re : ℝ) : ℂ) ∈ spectrum ℂ A
    rw [← hAsa.mem_spectrum_eq_re hz]
    exact hz
  · intro x hx
    have hx : (x : ℂ) ∈ spectrum ℂ A := hx
    refine ⟨spectrum_nonneg_of_nonneg hA0 (hreal A x hx), ?_⟩
    have hBx : ((α - x : ℝ) : ℂ) ∈ spectrum ℂ B := by
      rw [hspecB]
      push_cast
      simpa using hx
    have := spectrum_nonneg_of_nonneg hB0 (hreal B _ hBx)
    linarith
  · intro x hx hpos
    have hx : (x : ℂ) ∈ spectrum ℂ A := hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hA0 (hreal A x hx)
    have hxα : x ≤ α := by
      have hBx : ((α - x : ℝ) : ℂ) ∈ spectrum ℂ B := by
        rw [hspecB]; push_cast; simpa using hx
      have := spectrum_nonneg_of_nonneg hB0 (hreal B _ hBx)
      linarith
    exact lemma_S1 (P 0) (P 1) (hP 0) (hP 1) x hpos (by linarith) hx
  · intro x hx hlt
    have hx : (x : ℂ) ∈ spectrum ℂ A := hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hA0 (hreal A x hx)
    have hBx : ((α - x : ℝ) : ℂ) ∈ spectrum ℂ B := by
      rw [hspecB]; push_cast; simpa using hx
    have h3 := lemma_S1 (P 2) (P 3) (hP 2) (hP 3) (α - x) (by linarith) (by linarith) hBx
    rw [hspecB] at h3
    show ((2 * α - 2 - x : ℝ) : ℂ) ∈ spectrum ℂ A
    convert h3 using 1
    push_cast
    ring


/-- Points of the curve inside `C_qc` with `1 < α < 2` are of the form `2 − 2/m`
(Lemma S6 and Proposition S2). -/
private lemma s9_class (α : ℝ) (h1 : 1 < α) (h2 : α < 2) (hq : curve α ∈ Cqc (Fin 4) (Fin 4)) :
    ∃ m : ℕ, 3 ≤ m ∧ α = 2 - 2 / (m : ℝ) := by
  have hsync : Synchronous (curve α) := fun i => by simp [curve]
  have hF : Ffun (curve α) α = 0 := by
    simp [Ffun, curve, Fin.sum_univ_four]
    ring
  obtain ⟨K, i1, i2, i3, hnt, P, hP, hsum⟩ := lemma_S6 (curve α) hq hsync α hF
  exact s9_S2 P hP α h1 h2 hsum

/-- Constant sign on a punctured left interval from continuity and no zeros. -/
private lemma s9_ivt_aux (g : ℝ → ℝ) (b : ℝ) (hg : ∀ x ∈ Set.Ioo b 2, g x ≠ 0 ∧ ContinuousAt g x)
    (x y : ℝ) (hx : x ∈ Set.Ioo b 2) (hy : y ∈ Set.Ioo b 2) (hxy : x ≤ y) :
    SignType.sign (g x) = SignType.sign (g y) := by
  have hcont : ContinuousOn g (Set.Icc x y) := fun z hz =>
    (hg z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩).2.continuousWithinAt
  have hin : ∀ z ∈ Set.Icc x y, z ∈ Set.Ioo b 2 := fun z hz =>
    ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩
  rcases lt_or_gt_of_ne (hg x hx).1 with hx0 | hx0 <;>
    rcases lt_or_gt_of_ne (hg y hy).1 with hy0 | hy0
  · rw [sign_neg hx0, sign_neg hy0]
  · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hxy hcont ⟨hx0.le, hy0.le⟩
    exact absurd hc0 (hg c (hin c hc)).1
  · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hxy hcont ⟨hy0.le, hx0.le⟩
    exact absurd hc0 (hg c (hin c hc)).1
  · rw [sign_pos hx0, sign_pos hy0]

/-- Near `2` from the left, a function analytic at `2` has constant sign. -/
private lemma s9_sign_eventually (g : ℝ → ℝ) (hg : AnalyticAt ℝ g 2) :
    ∃ s : SignType, ∀ᶠ α in nhdsWithin (2 : ℝ) (Set.Iio 2), SignType.sign (g α) = s := by
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exact ⟨0, (h0.filter_mono nhdsWithin_le_nhds).mono (fun α h => by rw [h, sign_zero])⟩
  · have hcont : ∀ᶠ α in nhds (2 : ℝ), ContinuousAt g α :=
      hg.eventually_analyticAt.mono (fun α h => h.continuousAt)
    have hev : ∀ᶠ α in nhdsWithin (2 : ℝ) (Set.Iio 2), g α ≠ 0 ∧ ContinuousAt g α := by
      have h1 : ∀ᶠ α in nhdsWithin (2 : ℝ) (Set.Iio 2), g α ≠ 0 :=
        hne.filter_mono (nhdsWithin_mono _ (fun x hx => ne_of_lt hx))
      have h2 : ∀ᶠ α in nhdsWithin (2 : ℝ) (Set.Iio 2), ContinuousAt g α :=
        hcont.filter_mono nhdsWithin_le_nhds
      exact h1.and h2
    obtain ⟨b, hb, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp hev
    have hb2 : b < 2 := hb
    have hg' : ∀ x ∈ Set.Ioo b 2, g x ≠ 0 ∧ ContinuousAt g x := fun x hx => hsub hx
    have ha0 : (b + 2) / 2 ∈ Set.Ioo b 2 := ⟨by linarith, by linarith⟩
    refine ⟨SignType.sign (g ((b + 2) / 2)), ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hb2] with α hα
    rcases le_total α ((b + 2) / 2) with h | h
    · exact s9_ivt_aux g b hg' α _ hα ha0 h
    · exact (s9_ivt_aux g b hg' _ α ha0 hα h).symm

/-- The deterministic strategies used for `p₂`: output `1` on the inputs mapped into `{0, 1}`. -/
private def s9f (σ : Equiv.Perm (Fin 4)) : Fin 4 → Fin 2 :=
  fun i => if ((σ i : Fin 4) : ℕ) < 2 then 1 else 0

private lemma s9_local : curve 2 ∈ LocalSet (Fin 4) (Fin 4) 2 2 := by
  have hmem : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))),
      detBehavior (s9f σ) (s9f σ) ∈
        (Set.range fun fg : (Fin 4 → Fin 2) × (Fin 4 → Fin 2) => detBehavior fg.1 fg.2) :=
    fun σ _ => ⟨(s9f σ, s9f σ), rfl⟩
  have hpos : (0 : ℝ) < ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))), (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  have h := Finset.centerMass_mem_convexHull (R := ℝ) Finset.univ (w := fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one) hpos hmem
  unfold LocalSet
  convert h using 1
  ext ⟨a, b, i, j⟩
  rw [Finset.centerMass]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, one_smul,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  set hh : Fin 4 → Fin 4 → ℝ := fun k l =>
    if a = (if (k : ℕ) < 2 then 1 else 0) ∧ b = (if (l : ℕ) < 2 then 1 else 0) then 1 else 0
    with hhdef
  have e : ∀ σ : Equiv.Perm (Fin 4),
      detBehavior (s9f σ) (s9f σ) (a, b, i, j) = hh (σ i) (σ j) := fun σ => rfl
  simp only [e]
  by_cases hij : i = j
  · subst hij
    rw [s12_C1 i (fun k => hh k k)]
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl <;>
    simp only [Fin.sum_univ_four, hhdef] <;>
    simp (config := {decide := true}) only [curve, if_true, if_false, and_true, and_false,
      true_and, false_and] <;> norm_num
  · rw [s12_C2 i j hij hh]
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl <;>
    simp only [Fin.sum_univ_four, hhdef] <;>
    simp (config := {decide := true}) only [curve, hij, if_true, if_false, and_true, and_false,
      true_and, false_and] <;> norm_num

theorem solution :
    curve 2 ∈ LocalSet (Fin 4) (Fin 4) 2 2 ∧
      ∀ C : Set (Behavior (Fin 4) (Fin 4) 2 2),
        Cq (Fin 4) (Fin 4) 2 2 ⊆ C → C ⊆ Cqc (Fin 4) (Fin 4) →
          ¬ IsSemianalyticAt C (curve 2) := by
  refine ⟨s9_local, ?_⟩
  rintro C hCq hCqc ⟨U, hUo, hpU, N, f, sv, hfa, hCU⟩
  have hγa : ∀ x, AnalyticAt ℝ (fun α => curve α x) 2 := by
    intro x
    have h := (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (s12cp x)) 2 (Set.mem_univ _)
    have e : (fun α => curve α x) = fun α => (s12cp x).eval α := funext (fun α => s12_curve_eval α x)
    rw [e]
    exact h
  have hγ : AnalyticAt ℝ (fun α => curve α) 2 := analyticAt_pi_iff.mpr hγa
  have hg : ∀ r, AnalyticAt ℝ (fun α => f r (curve α)) 2 := fun r =>
    (hfa r (curve 2) hpU).comp hγ
  have hs : ∀ r, ∃ s : SignType, ∀ᶠ α in nhdsWithin (2 : ℝ) (Set.Iio 2),
      SignType.sign (f r (curve α)) = s := fun r => s9_sign_eventually _ (hg r)
  choose s hs using hs
  have hU : ∀ᶠ α in nhdsWithin (2 : ℝ) (Set.Iio 2), curve α ∈ U :=
    (hγ.continuousAt.eventually_mem (hUo.mem_nhds hpU)).filter_mono nhdsWithin_le_nhds
  have hall : ∀ᶠ α in nhdsWithin (2 : ℝ) (Set.Iio 2),
      curve α ∈ U ∧ ∀ r, SignType.sign (f r (curve α)) = s r :=
    hU.and (Filter.eventually_all.mpr hs)
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp hall
  have hb2 : b < 2 := hb
  set β := max b (3 / 2) with hβ
  have hβ1 : 1 < β := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hβ2 : β < 2 := max_lt hb2 (by norm_num)
  have hpos : 0 < 2 - β := by linarith
  -- a quantum point `p_{2 - 2/m}` in the interval gives `s ∈ sv`
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / (2 - β) + 3)
  have hdiv : 0 < 2 / (2 - β) := div_pos (by norm_num) hpos
  have hm3 : 3 ≤ m := by
    have : (3 : ℝ) < m := by linarith
    exact_mod_cast this.le
  have hmpos : (0 : ℝ) < m := by linarith
  have hαm : β < 2 - 2 / (m : ℝ) := by
    have h1 : 2 / (2 - β) < m := by linarith
    have h2 : 2 / (m : ℝ) < 2 - β := by
      rw [div_lt_iff₀ hmpos]
      rw [div_lt_iff₀ hpos] at h1
      linarith
    linarith
  have hαm2 : 2 - 2 / (m : ℝ) < 2 := by
    have : 0 < 2 / (m : ℝ) := div_pos (by norm_num) hmpos
    linarith
  have hinm := hsub ⟨lt_of_le_of_lt (le_max_left _ _) hαm, hαm2⟩
  have hmemC : curve (2 - 2 / (m : ℝ)) ∈ C ∩ U := ⟨hCq (s12_curve_mem m hm3), hinm.1⟩
  rw [hCU] at hmemC
  have hsv : s ∈ sv := by
    have heq : (fun r => SignType.sign (f r (curve (2 - 2 / (m : ℝ))))) = s := funext hinm.2
    rw [← heq]
    exact hmemC.2
  -- a non-quantum point `α* = 2 - 4/(2n+1)` in the interval would then lie in `C ⊆ C_qc`
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (2 - β))
  have hnpos : (0 : ℝ) < 2 * n + 1 := by positivity
  set αs : ℝ := 2 - 4 / (2 * (n : ℝ) + 1) with hαs
  have hαs1 : β < αs := by
    have h2 : 4 / (2 * (n : ℝ) + 1) < 2 - β := by
      rw [div_lt_iff₀ hnpos]
      rw [div_lt_iff₀ hpos] at hn
      nlinarith
    rw [hαs]; linarith
  have hαs2 : αs < 2 := by
    have : 0 < 4 / (2 * (n : ℝ) + 1) := div_pos (by norm_num) hnpos
    rw [hαs]; linarith
  have hins := hsub ⟨lt_of_le_of_lt (le_max_left _ _) hαs1, hαs2⟩
  have hmemS : curve αs ∈ {x | x ∈ U ∧ (fun r => SignType.sign (f r x)) ∈ sv} := by
    refine ⟨hins.1, ?_⟩
    have heq : (fun r => SignType.sign (f r (curve αs))) = s := funext hins.2
    show (fun r => SignType.sign (f r (curve αs))) ∈ sv
    rw [heq]
    exact hsv
  rw [← hCU] at hmemS
  obtain ⟨k, hk3, hk⟩ := s9_class αs (by linarith) hαs2 (hCqc hmemS.1)
  have hkpos : (0 : ℝ) < k := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    linarith
  have hkey : (2 * (n : ℝ) + 1) = 2 * k := by
    rw [hαs] at hk
    have h4 : 4 / (2 * (n : ℝ) + 1) = 2 / (k : ℝ) := by linarith
    field_simp at h4
    linarith
  have hnat : 2 * n + 1 = 2 * k := by exact_mod_cast hkey
  omega
