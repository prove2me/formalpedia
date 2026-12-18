-- Prove2me | solution 1 for QBehNSA.proposition_S12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:15:08.903717+00:00
-- url     : https://prove2.me/submissions/f99b8451-1f0c-48ed-8177-708869e6dbaa

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_28.hex_0b.Def_QBehNSA_Curve
import Definitions.hex_9d.hex_30.Def_QBehNSA_Semialgebraic
import Theorems.hex_86.hex_77.Thm_QBehNSA_proposition_S3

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

private lemma s12_eval_comp (f : MvPolynomial (Fin 2 × Fin 2 × Fin 4 × Fin 4) ℝ) (α : ℝ) :
    MvPolynomial.eval (curve α) f = (MvPolynomial.aeval s12cp f).eval α := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, s12_curve_eval]

/-- Near `2` from the left, a real polynomial has constant sign. -/
private lemma s12_sign_eventually (g : Polynomial ℝ) :
    ∃ s : SignType, ∀ᶠ α in nhdsWithin (2 : ℝ) (Set.Iio 2), SignType.sign (g.eval α) = s := by
  by_cases hg : g = 0
  · exact ⟨0, Filter.Eventually.of_forall (fun α => by simp [hg])⟩
  obtain ⟨h, hgh, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hg 2
  generalize g.rootMultiplicity 2 = k at hgh
  have h2 : h.eval 2 ≠ 0 := by
    intro h0
    exact hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  refine ⟨(-1) ^ k * SignType.sign (h.eval 2), ?_⟩
  have hcont : Filter.Tendsto (fun α => h.eval α) (nhdsWithin 2 (Set.Iio 2)) (nhds (h.eval 2)) :=
    (h.continuous.tendsto 2).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ α in nhdsWithin (2 : ℝ) (Set.Iio 2),
      SignType.sign (h.eval α) = SignType.sign (h.eval 2) := by
    rcases lt_or_gt_of_ne h2 with hlt | hgt
    · filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with α hα
      rw [sign_neg hα, sign_neg hlt]
    · filter_upwards [hcont.eventually (lt_mem_nhds hgt)] with α hα
      rw [sign_pos hα, sign_pos hgt]
  filter_upwards [hev, self_mem_nhdsWithin] with α hα hlt
  rw [hgh, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sign_mul, sign_pow, hα, sign_neg (sub_neg.mpr hlt)]

theorem solution (R : Set (Behavior (Fin 4) (Fin 4) 2 2)) (hR : IsSemialgebraic R)
    (hq : Cq (Fin 4) (Fin 4) 2 2 ⊆ R) :
    ∃ β : ℝ, 1 < β ∧ β < 2 ∧ ∀ α : ℝ, β < α → α < 2 → curve α ∈ R := by
  obtain ⟨N, f, sv, hRdef⟩ := hR
  have hs : ∀ r, ∃ s : SignType, ∀ᶠ α in nhdsWithin (2 : ℝ) (Set.Iio 2),
      SignType.sign (MvPolynomial.eval (curve α) (f r)) = s := by
    intro r
    obtain ⟨s, hs⟩ := s12_sign_eventually (MvPolynomial.aeval s12cp (f r))
    exact ⟨s, hs.mono (fun α h => by rw [s12_eval_comp]; exact h)⟩
  choose s hs using hs
  have hall : ∀ᶠ α in nhdsWithin (2 : ℝ) (Set.Iio 2),
      ∀ r, SignType.sign (MvPolynomial.eval (curve α) (f r)) = s r :=
    Filter.eventually_all.mpr hs
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp hall
  have hb2 : b < 2 := hb
  set β := max b (3 / 2) with hβ
  have hβ1 : 1 < β := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hβ2 : β < 2 := max_lt hb2 (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / (2 - β) + 3)
  have hpos : 0 < 2 - β := by linarith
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
  have hmem : curve (2 - 2 / (m : ℝ)) ∈ R := hq (s12_curve_mem m hm3)
  rw [hRdef] at hmem
  have hsv : s ∈ sv := by
    have hin := hsub ⟨lt_of_le_of_lt (le_max_left _ _) hαm, hαm2⟩
    have heq : (fun r => SignType.sign (MvPolynomial.eval (curve (2 - 2 / (m : ℝ))) (f r))) = s :=
      funext hin
    rw [← heq]
    exact hmem
  refine ⟨β, hβ1, hβ2, fun α hα1 hα2 => ?_⟩
  rw [hRdef]
  have hin := hsub ⟨lt_of_le_of_lt (le_max_left _ _) hα1, hα2⟩
  have heq : (fun r => SignType.sign (MvPolynomial.eval (curve α) (f r))) = s := funext hin
  show (fun r => SignType.sign (MvPolynomial.eval (curve α) (f r))) ∈ sv
  rw [heq]
  exact hsv
