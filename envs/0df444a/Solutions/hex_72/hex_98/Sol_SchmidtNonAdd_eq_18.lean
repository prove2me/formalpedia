-- Prove2me | solution 1 for SchmidtNonAdd.eq_18
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T16:22:11.541864+00:00
-- url     : https://prove2.me/submissions/715b22a8-6ab1-4ec4-96fc-323191551247

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence
import Theorems.hex_b8.hex_3f.Thm_SchmidtNonAdd_eq_17

open Filter Topology
open scoped Matrix ComplexOrder

noncomputable section

open SchmidtNonAdd

private lemma omega_apply (α : ℝ) (a b : Fin 2) :
    omega α a b = if a = b then ((1 / 2 : ℝ) : ℂ) else ((α / 2 : ℝ) : ℂ) := by
  have hsqrt : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [one_div_mul_one_div, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmax : maxCoh 2 a b = ((1 / 2 : ℝ) : ℂ) := by
    simp only [maxCoh, proj, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast hsqrt
  simp only [omega, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hmax]
  split_ifs
  · push_cast; ring
  · push_cast; ring

private lemma proj_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℂ) :
    (proj w).PosSemidef := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, proj, mul_comm]
  · intro x
    let s : ℂ := x.sum fun i xi => star (w i) * xi
    have hsum : (x.sum fun i xi => x.sum fun j xj => star xi * proj w i j * xj) = star s * s := by
      simp only [s, Finsupp.sum, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [proj, Matrix.of_apply]
      ring
    rw [hsum]
    exact star_mul_self_nonneg s

private lemma coherenceRankVec_comp_equiv {ι κ : Type*} (e : κ ≃ ι) (v : ι → ℂ) :
    coherenceRankVec (v ∘ e) = coherenceRankVec v := by
  simp only [coherenceRankVec]
  have hsupp : Function.support (v ∘ e) = e ⁻¹' Function.support v := by
    ext x
    simp [Function.mem_support]
  rw [hsupp, ← e.image_symm_eq_preimage]
  exact Set.ncard_image_of_injective _ e.symm.injective

private lemma coherenceNumber_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (ρ : Matrix ι ι ℂ) :
    coherenceNumber (ρ.reindex e e) = coherenceNumber ρ := by
  unfold coherenceNumber
  congr 1
  ext k
  constructor
  · rintro ⟨m, v, hrank, hdecomp⟩
    refine ⟨m, fun a => v a ∘ e, fun a => ?_, ?_⟩
    · rw [coherenceRankVec_comp_equiv]
      exact hrank a
    · ext i j
      have h := congr_fun (congr_fun hdecomp (e i)) (e j)
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, proj] using h
  · rintro ⟨m, v, hrank, hdecomp⟩
    refine ⟨m, fun a => v a ∘ e.symm, fun a => ?_, ?_⟩
    · rw [coherenceRankVec_comp_equiv]
      exact hrank a
    · ext i j
      have h := congr_fun (congr_fun hdecomp (e.symm i)) (e.symm j)
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, proj] using h

private lemma l1Norm_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (ρ : Matrix ι ι ℂ) :
    l1Norm (ρ.reindex e e) = l1Norm ρ := by
  unfold l1Norm
  refine Finset.sum_bij (fun p _ => (e.symm p.1, e.symm p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
    exact fun h => hp (e.symm.injective h)
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.symm.injective h.1) (e.symm.injective h.2)
  · intro q hq
    refine ⟨(e q.1, e q.2), ?_, by simp⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hq ⊢
    exact fun h => hq (e.injective h)
  · intro p _
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]

theorem solution (n : ℕ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    l1Norm (tensorPow (omega α) n) + 1 = (1 + α) ^ n ∧
      (coherenceNumber (tensorPow (omega α) n) : ℝ) ≥ (1 + α) ^ n := by
  have hdiag : ∀ i : Fin n → Fin 2, tensorPow (omega α) n i i = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by
    intro i
    simp only [tensorPow, Matrix.of_apply, omega_apply, ↓reduceIte, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    push_cast
    rfl
  have hsum_diag : ∑ i : Fin n → Fin 2, ‖tensorPow (omega α) n i i‖ = 1 := by
    simp only [hdiag, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n),
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  have hl1_eq : l1Norm (tensorPow (omega α) n) + 1 = (1 + α) ^ n := by
    rw [l1Norm]
    have hunion : (Finset.univ : Finset (Fin n → Fin 2)).offDiag ∪
        (Finset.univ : Finset (Fin n → Fin 2)).diag = Finset.univ ×ˢ Finset.univ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_union, Finset.mem_offDiag, Finset.mem_diag, Finset.mem_product,
        Finset.mem_univ, true_and, iff_true]
      exact ne_or_eq i j
    have hdisj : Disjoint (Finset.univ : Finset (Fin n → Fin 2)).offDiag
        (Finset.univ : Finset (Fin n → Fin 2)).diag := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_offDiag] at hp1
      simp only [Finset.mem_diag] at hp2
      exact hp1.2.2 hp2.2
    have hsplit : ∑ p ∈ (Finset.univ : Finset (Fin n → Fin 2)).offDiag,
          ‖tensorPow (omega α) n p.1 p.2‖ + 1 =
        ∑ p : (Fin n → Fin 2) × (Fin n → Fin 2), ‖tensorPow (omega α) n p.1 p.2‖ := by
      rw [← hsum_diag, ← Finset.sum_diag (f := fun p : (Fin n → Fin 2) × (Fin n → Fin 2) =>
            ‖tensorPow (omega α) n p.1 p.2‖),
        ← Finset.sum_union hdisj, hunion, Finset.univ_product_univ]
    rw [hsplit]
    have hnorm : ∀ p : (Fin n → Fin 2) × (Fin n → Fin 2),
        ‖tensorPow (omega α) n p.1 p.2‖ = ∏ k : Fin n, ‖omega α (p.1 k) (p.2 k)‖ := by
      intro p
      simp [tensorPow, norm_prod]
    simp_rw [hnorm]
    let ePair : ((Fin n → Fin 2) × (Fin n → Fin 2)) ≃ (Fin n → Fin 2 × Fin 2) :=
      { toFun := fun p k => (p.1 k, p.2 k)
        invFun := fun f => (fun k => (f k).1, fun k => (f k).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv ePair
      (fun p => ∏ k : Fin n, ‖omega α (p.1 k) (p.2 k)‖)
      (fun f => ∏ k : Fin n, ‖omega α (f k).1 (f k).2‖)
      (fun p => rfl)]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (x : Fin 2 × Fin 2) => ‖omega α x.1 x.2‖)]
    have hfactor : ∑ x : Fin 2 × Fin 2, ‖omega α x.1 x.2‖ = 1 + α := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [omega_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
        Complex.norm_real]
      rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ α / 2)]
      ring
    simp [hfactor]
  refine ⟨hl1_eq, ?_⟩
  -- Prove IsDensityMatrix (tensorPow (omega α) n)
  let u : Fin 3 → Fin 2 → ℂ := fun s i =>
    match s with
    | ⟨0, _⟩ => if i = 0 then ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ) else 0
    | ⟨1, _⟩ => if i = 1 then ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ) else 0
    | ⟨2, _⟩ => ((Real.sqrt (α / 2) : ℝ) : ℂ)
  have homega_decomp : omega α = ∑ s : Fin 3, proj (u s) := by
    ext a b
    rw [omega_apply, Matrix.sum_apply, Fin.sum_univ_three]
    have hsq1 : Real.sqrt ((1 - α) / 2) * Real.sqrt ((1 - α) / 2) = (1 - α) / 2 :=
      Real.mul_self_sqrt (by linarith)
    have hsq2 : Real.sqrt (α / 2) * Real.sqrt (α / 2) = α / 2 :=
      Real.mul_self_sqrt (by linarith)
    fin_cases a <;> fin_cases b <;>
      simp only [proj, Matrix.of_apply, u, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
        map_zero, mul_zero, zero_mul, add_zero, zero_add, Complex.star_def, Complex.conj_ofReal]
    · norm_cast; rw [hsq1, hsq2]; ring
    · norm_cast; exact hsq2.symm
    · norm_cast; exact hsq2.symm
    · norm_cast; rw [hsq1, hsq2]; ring
  have hpow_decomp : tensorPow (omega α) n =
      ∑ f : Fin n → Fin 3, proj (fun i => ∏ k : Fin n, u (f k) (i k)) := by
    ext i j
    simp only [tensorPow, Matrix.of_apply, homega_decomp, Matrix.sum_apply]
    rw [Fintype.prod_sum (fun k s => proj (u s) (i k) (j k))]
    apply Finset.sum_congr rfl
    intro f _
    simp only [proj, Matrix.of_apply, Finset.prod_mul_distrib, star_prod]
  have hpsd : (tensorPow (omega α) n).PosSemidef := by
    rw [hpow_decomp]
    refine Finset.sum_induction _ (fun M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ => M.PosSemidef)
      (fun _ _ hA hB => hA.add hB) Matrix.PosSemidef.zero (fun f _ => proj_posSemidef _)
  have htr : (tensorPow (omega α) n).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, hdiag, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    norm_cast
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  -- Reindex to Fin d and apply SchmidtNonAdd.eq_17
  let d := Fintype.card (Fin n → Fin 2)
  let e : (Fin n → Fin 2) ≃ Fin d := Fintype.equivFin (Fin n → Fin 2)
  let ρ' := (tensorPow (omega α) n).reindex e e
  have hρ' : QAlgorithms.IsDensityMatrix ρ' := by
    refine ⟨?_, ?_⟩
    · exact hpsd.submatrix e.symm
    · rw [← htr]
      simp only [ρ', Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have h17 := SchmidtNonAdd.eq_17 d ρ' hρ'
  rw [coherenceNumber_reindex, l1Norm_reindex, hl1_eq] at h17
  exact h17
