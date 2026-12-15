-- Prove2me | solution 1 for FermionModewise.orthogonal_preserves_clifford
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:28:34.16548+00:00
-- url     : https://prove2.me/submissions/efb830cb-937f-4e63-889a-f46b8d6a8da1

import Mathlib
import Definitions.hex_f0.hex_12.Def_FermionModewise_IsCanonicalFamily
import Definitions.hex_53.hex_ea.Def_FermionModewise_majorana
import Definitions.hex_4c.hex_77.Def_FermionModewise_fcm

open Matrix

namespace FermionModewise

lemma maj_herm {ι μ : Type} [Fintype ι] [DecidableEq ι] (b : μ → Matrix ι ι ℂ) (p : μ × Fin 2) :
    (majorana b p)ᴴ = majorana b p := by
  unfold majorana
  split_ifs
  · simp [conjTranspose_add, add_comm]
  · simp [conjTranspose_smul, conjTranspose_sub]
    rw [← smul_neg, neg_sub]

lemma CAR4 {ι μ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq μ] (b : μ → Matrix ι ι ℂ)
    (hb : IsCAR b) (i j : μ) :
    b i * b j + b j * b i = 0 ∧ b i * (b j)ᴴ + (b j)ᴴ * b i = (if i = j then 1 else 0 : Matrix ι ι ℂ) ∧
    (b i)ᴴ * b j + b j * (b i)ᴴ = (if i = j then 1 else 0 : Matrix ι ι ℂ) ∧
    (b i)ᴴ * (b j)ᴴ + (b j)ᴴ * (b i)ᴴ = 0 := by
  obtain ⟨h1, h2⟩ := hb
  refine ⟨h1 i j, h2 i j, ?_, ?_⟩
  · have := h2 j i
    by_cases h : i = j
    · subst h; simpa [add_comm] using this
    · simp only [h, Ne.symm h, if_false] at this ⊢; rwa [add_comm]
  · have := congrArg conjTranspose (h1 j i)
    simpa [conjTranspose_add, conjTranspose_mul] using this

lemma cliff_aux {ι : Type} [Fintype ι] [DecidableEq ι] (x y x' y' d : Matrix ι ι ℂ)
    (h1 : x * y + y * x = 0) (h2 : x * y' + y' * x = d) (h3 : x' * y + y * x' = d)
    (h4 : x' * y' + y' * x' = 0) :
    ((x + x') * (y + y') + (y + y') * (x + x') = d + d) ∧
    ((x + x') * (Complex.I • (y - y')) + (Complex.I • (y - y')) * (x + x') = 0) ∧
    ((Complex.I • (x - x')) * (y + y') + (y + y') * (Complex.I • (x - x')) = 0) ∧
    ((Complex.I • (x - x')) * (Complex.I • (y - y')) + (Complex.I • (y - y')) * (Complex.I • (x - x')) = d + d) := by
  have hh2 : d + d = (x * y + y * x) + (x * y' + y' * x) + (x' * y + y * x') + (x' * y' + y' * x') := by
    rw [h1, h2, h3, h4]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hh2]; simp only [mul_add, add_mul]; abel
  · have : (x + x') * (Complex.I • (y - y')) + (Complex.I • (y - y')) * (x + x') =
        Complex.I • ((x * y + y * x) - (x * y' + y' * x) + (x' * y + y * x') - (x' * y' + y' * x')) := by
      simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]; module
    rw [this, h1, h2, h3, h4]; simp
  · have : (Complex.I • (x - x')) * (y + y') + (y + y') * (Complex.I • (x - x')) =
        Complex.I • ((x * y + y * x) + (x * y' + y' * x) - (x' * y + y * x') - (x' * y' + y' * x')) := by
      simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]; module
    rw [this, h1, h2, h3, h4]; simp
  · have : (Complex.I • (x - x')) * (Complex.I • (y - y')) + (Complex.I • (y - y')) * (Complex.I • (x - x')) =
        (-1 : ℂ) • ((x * y + y * x) - (x * y' + y' * x) - (x' * y + y * x') + (x' * y' + y' * x')) := by
      simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I]
      match_scalars <;> simp [Complex.I_sq]
    rw [this, h1, h2, h3, h4]; simp

lemma maj_clifford {ι μ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq μ] (b : μ → Matrix ι ι ℂ)
    (hb : IsCAR b) (p q : μ × Fin 2) :
    majorana b p * majorana b q + majorana b q * majorana b p =
      (if p = q then (2 : ℂ) else 0) • (1 : Matrix ι ι ℂ) := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, e⟩ := q
  obtain ⟨h1, h2, h3, h4⟩ := CAR4 b hb i j
  have e0 : ∀ k, majorana b (k, 0) = b k + (b k)ᴴ := by intro k; simp [majorana]
  have e1 : ∀ k, majorana b (k, 1) = Complex.I • (b k - (b k)ᴴ) := by intro k; simp [majorana]
  have h01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  obtain ⟨c1, c2, c3, c4⟩ := cliff_aux _ _ _ _ _ h1 h2 h3 h4
  have hd : (if i = j then (1 : Matrix ι ι ℂ) else 0) + (if i = j then (1 : Matrix ι ι ℂ) else 0)
      = (if i = j then (2 : ℂ) else 0) • (1 : Matrix ι ι ℂ) := by
    split_ifs <;> simp [two_smul]
  rcases h01 a with rfl | rfl <;> rcases h01 e with rfl | rfl
  · rw [e0, e0, c1, hd]; simp [Prod.ext_iff]
  · rw [e0, e1, c2]; simp [Prod.ext_iff]
  · rw [e1, e0, c3]; simp [Prod.ext_iff]
  · rw [e1, e1, c4, hd]; simp [Prod.ext_iff]

section part2
variable {ι μ : Type} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

noncomputable def gtf (b : μ → Matrix ι ι ℂ) (O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ)
    (p : μ × Fin 2) : Matrix ι ι ℂ := ∑ q, ((O p q : ℝ) : ℂ) • majorana b q

noncomputable def cf (γ : μ × Fin 2 → Matrix ι ι ℂ) (i : μ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (γ (i, 0) - Complex.I • γ (i, 1))

lemma gtf_herm (b : μ → Matrix ι ι ℂ) (O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (p) :
    (gtf b O p)ᴴ = gtf b O p := by
  simp [gtf, conjTranspose_sum, conjTranspose_smul, maj_herm]

lemma mulsum {κ : Type} [Fintype κ] (u v : κ → ℂ) (X : κ → Matrix ι ι ℂ) :
    (∑ a, u a • X a) * (∑ b, v b • X b) = ∑ a, ∑ b, (u a * v b) • (X a * X b) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_smul_comm]

lemma mulsum_swap {κ : Type} [Fintype κ] (u v : κ → ℂ) (X : κ → Matrix ι ι ℂ) :
    (∑ b, v b • X b) * (∑ a, u a • X a) = ∑ a, ∑ b, (u a * v b) • (X b * X a) := by
  rw [mulsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]

lemma gtf_cliff (b : μ → Matrix ι ι ℂ) (hb : IsCAR b) (O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ)
    (hO : O ∈ Matrix.orthogonalGroup (μ × Fin 2) ℝ) (p q : μ × Fin 2) :
    gtf b O p * gtf b O q + gtf b O q * gtf b O p =
      (if p = q then (2 : ℂ) else 0) • (1 : Matrix ι ι ℂ) := by
  have hO' : O * Oᵀ = 1 := by
    have := Matrix.mem_orthogonalGroup_iff _ _ |>.1 hO
    simpa using this
  unfold gtf
  rw [mulsum_swap (fun a => ((O p a : ℝ) : ℂ)) (fun a => ((O q a : ℝ) : ℂ)), mulsum, ← Finset.sum_add_distrib]
  have : ∀ a, ∑ b_1, (((O p a : ℝ) : ℂ) * ((O q b_1 : ℝ) : ℂ)) • (majorana b a * majorana b b_1) +
      ∑ b_1, (((O p a : ℝ) : ℂ) * ((O q b_1 : ℝ) : ℂ)) • (majorana b b_1 * majorana b a) =
      (((O p a : ℝ) : ℂ) * ((O q a : ℝ) : ℂ) * 2) • (1 : Matrix ι ι ℂ) := by
    intro a
    rw [← Finset.sum_add_distrib]
    simp only [← smul_add, maj_clifford b hb]
    simp [smul_smul]
  simp only [this]
  rw [← Finset.sum_smul]
  congr 1
  have h2 := congrFun (congrFun hO' p) q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h2
  have h3 : (∑ a, ((O p a : ℝ) : ℂ) * ((O q a : ℝ) : ℂ) * 2) = ((∑ a, O p a * O q a : ℝ) : ℂ) * 2 := by
    push_cast; rw [Finset.sum_mul]
  rw [h3, h2]; by_cases h : p = q <;> simp [h]


lemma cf_car (γ : μ × Fin 2 → Matrix ι ι ℂ) (hh : ∀ p, (γ p)ᴴ = γ p)
    (cl : ∀ p q, γ p * γ q + γ q * γ p = (if p = q then (2 : ℂ) else 0) • (1 : Matrix ι ι ℂ)) :
    IsCAR (cf γ) := by
  have hc : ∀ i, (cf γ i)ᴴ = (1 / 2 : ℂ) • (γ (i, 0) + Complex.I • γ (i, 1)) := by
    intro i
    simp [cf, conjTranspose_smul, conjTranspose_sub, hh]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have c00 := cl (i, 0) (j, 0)
    have c01 := cl (i, 0) (j, 1)
    have c10 := cl (i, 1) (j, 0)
    have c11 := cl (i, 1) (j, 1)
    simp only [Prod.mk.injEq, and_true, and_false, if_false, zero_smul] at c00 c01 c10 c11
    unfold cf
    have : (1 / 2 : ℂ) • (γ (i, 0) - Complex.I • γ (i, 1)) * ((1 / 2 : ℂ) • (γ (j, 0) - Complex.I • γ (j, 1))) +
        (1 / 2 : ℂ) • (γ (j, 0) - Complex.I • γ (j, 1)) * ((1 / 2 : ℂ) • (γ (i, 0) - Complex.I • γ (i, 1))) =
        (1 / 4 : ℂ) • (γ (i, 0) * γ (j, 0) + γ (j, 0) * γ (i, 0)) -
        (Complex.I / 4) • (γ (i, 0) * γ (j, 1) + γ (j, 1) * γ (i, 0)) -
        (Complex.I / 4) • (γ (i, 1) * γ (j, 0) + γ (j, 0) * γ (i, 1)) -
        (1 / 4 : ℂ) • (γ (i, 1) * γ (j, 1) + γ (j, 1) * γ (i, 1)) := by
      simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]
      match_scalars <;> (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring)
    rw [this, c00, c01, c10, c11]
    simp
  · have c00 := cl (i, 0) (j, 0)
    have c01 := cl (i, 0) (j, 1)
    have c10 := cl (i, 1) (j, 0)
    have c11 := cl (i, 1) (j, 1)
    simp at c01 c10
    simp only [Prod.mk.injEq, and_true] at c00 c11
    rw [hc j]
    unfold cf
    have : (1 / 2 : ℂ) • (γ (i, 0) - Complex.I • γ (i, 1)) * ((1 / 2 : ℂ) • (γ (j, 0) + Complex.I • γ (j, 1))) +
        (1 / 2 : ℂ) • (γ (j, 0) + Complex.I • γ (j, 1)) * ((1 / 2 : ℂ) • (γ (i, 0) - Complex.I • γ (i, 1))) =
        (1 / 4 : ℂ) • (γ (i, 0) * γ (j, 0) + γ (j, 0) * γ (i, 0)) +
        (Complex.I / 4) • (γ (i, 0) * γ (j, 1) + γ (j, 1) * γ (i, 0)) -
        (Complex.I / 4) • (γ (i, 1) * γ (j, 0) + γ (j, 0) * γ (i, 1)) +
        (1 / 4 : ℂ) • (γ (i, 1) * γ (j, 1) + γ (j, 1) * γ (i, 1)) := by
      simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]
      match_scalars <;> (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring)
    rw [this, c00, c01, c10, c11]
    split_ifs
    · simp [smul_smul]
      rw [← add_smul]; norm_num
    · simp


lemma maj_cf (γ : μ × Fin 2 → Matrix ι ι ℂ) (hh : ∀ p, (γ p)ᴴ = γ p) :
    majorana (cf γ) = γ := by
  have hc : ∀ i, (cf γ i)ᴴ = (1 / 2 : ℂ) • (γ (i, 0) + Complex.I • γ (i, 1)) := by
    intro i
    simp [cf, conjTranspose_smul, conjTranspose_sub, hh]
  funext ⟨i, a⟩
  fin_cases a
  · simp only [majorana, Fin.zero_eta, Fin.isValue, if_true, hc]
    unfold cf
    module
  · simp only [majorana, Fin.mk_one, Fin.isValue, one_ne_zero, if_false, hc]
    unfold cf
    match_scalars <;> (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring)

lemma cf_rep (b : μ → Matrix ι ι ℂ) (O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) :
    ∃ u v : Matrix μ μ ℂ, ∀ i, cf (gtf b O) i = ∑ j, (u i j • b j + v i j • (b j)ᴴ) := by
  have e0 : ∀ k, majorana b (k, 0) = b k + (b k)ᴴ := by intro k; simp [majorana]
  have e1 : ∀ k, majorana b (k, 1) = Complex.I • (b k - (b k)ᴴ) := by intro k; simp [majorana]
  refine ⟨Matrix.of fun i j => (1 / 2 : ℂ) * (((O (i,0) (j,0) : ℝ) : ℂ) + Complex.I * ((O (i,0) (j,1) : ℝ) : ℂ)
      - Complex.I * (((O (i,1) (j,0) : ℝ) : ℂ) + Complex.I * ((O (i,1) (j,1) : ℝ) : ℂ))),
    Matrix.of fun i j => (1 / 2 : ℂ) * (((O (i,0) (j,0) : ℝ) : ℂ) - Complex.I * ((O (i,0) (j,1) : ℝ) : ℂ)
      - Complex.I * (((O (i,1) (j,0) : ℝ) : ℂ) - Complex.I * ((O (i,1) (j,1) : ℝ) : ℂ))), fun i => ?_⟩
  unfold cf gtf
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e0, e1, Finset.smul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Fin.isValue, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  match_scalars <;> simp [Complex.I_sq] <;> ring_nf <;> simp [Complex.I_sq]

noncomputable def Lf (ψ : ι → ℂ) : Matrix ι ι ℂ →ₗ[ℂ] ℂ where
  toFun X := star ψ ⬝ᵥ (X *ᵥ ψ)
  map_add' X Y := by simp [add_mulVec, dotProduct_add]
  map_smul' c X := by simp [smul_mulVec, dotProduct_smul]

lemma gtf_fcm (b : μ → Matrix ι ι ℂ) (O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (ψ : ι → ℂ) :
    fcm (gtf b O) ψ = O * fcm (majorana b) ψ * Oᵀ := by
  ext p q
  simp only [fcm, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  have key : gtf b O p * gtf b O q - gtf b O q * gtf b O p =
      ∑ a, ∑ b', (((O p a : ℝ) : ℂ) * ((O q b' : ℝ) : ℂ)) •
        (majorana b a * majorana b b' - majorana b b' * majorana b a) := by
    unfold gtf
    rw [mulsum, mulsum_swap (fun a => ((O p a : ℝ) : ℂ)) (fun a => ((O q a : ℝ) : ℂ)) (majorana b),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [smul_sub]
  have hL : ∀ X : Matrix ι ι ℂ, star ψ ⬝ᵥ (X *ᵥ ψ) = Lf ψ X := fun X => rfl
  have h1 : ((1 / (2 * Complex.I)) * (star ψ ⬝ᵥ ((gtf b O p * gtf b O q - gtf b O q * gtf b O p) *ᵥ ψ))).re =
      ∑ a, ∑ b', O p a * O q b' *
        ((1 / (2 * Complex.I)) * (star ψ ⬝ᵥ ((majorana b a * majorana b b' - majorana b b' * majorana b a) *ᵥ ψ))).re := by
    rw [key, hL, map_sum]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [mul_left_comm, ← hL]
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
  rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  ring

end part2

end FermionModewise

open FermionModewise

theorem solution {ι μ : Type} [Fintype ι] [DecidableEq ι] [Fintype μ]
    [DecidableEq μ] (b : μ → Matrix ι ι ℂ) (hb : IsCAR b)
    (O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (hO : O ∈ Matrix.orthogonalGroup (μ × Fin 2) ℝ)
    (ψ : ι → ℂ) :
    let γt : μ × Fin 2 → Matrix ι ι ℂ := fun p => ∑ q, ((O p q : ℝ) : ℂ) • majorana b q
    let c : μ → Matrix ι ι ℂ := fun i => (1 / 2 : ℂ) • (γt (i, 0) - Complex.I • γt (i, 1))
    (∀ p, (γt p)ᴴ = γt p) ∧
      (∀ p q, γt p * γt q + γt q * γt p = (if p = q then (2 : ℂ) else 0) • (1 : Matrix ι ι ℂ)) ∧
      IsCanonicalFamily b c ∧ majorana c = γt ∧
      fcm γt ψ = O * fcm (majorana b) ψ * Oᵀ := by
  intro γt c
  have hh : ∀ p, (gtf b O p)ᴴ = gtf b O p := gtf_herm b O
  have cl := gtf_cliff b hb O hO
  refine ⟨hh, cl, ⟨cf_car _ hh cl, cf_rep b O⟩, maj_cf _ hh, gtf_fcm b O ψ⟩
