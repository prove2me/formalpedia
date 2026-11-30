-- Prove2me | solution 1 for CommutativeRankNC.Approximation.Aux.lemma_5_1_math
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:09:23.396603+00:00
-- url     : https://prove2.me/submissions/c161afe3-1425-4b09-9169-171ab55be366

import Mathlib
import Definitions.hex_ec.hex_be.Def_CommutativeRankNC_Approximation_Boosting
import Theorems.hex_d0.hex_f2.Thm_CommutativeRankNC_Approximation_theorem_3_5
namespace CommutativeRankNC.Approximation
namespace PolMinors
open Matrix
variable {K : Type*} [Field K]
theorem det_map' {R S : Type*} [CommRing R] [CommRing S] {m : Type*} [Fintype m] [DecidableEq m]
    (f : R →+* S) (A : Matrix m m R) : (A.map f).det = f A.det := (f.map_det A).symm
theorem rank_ge_of_minor {m n : Type*} [Fintype n] {r : ℕ} (M : Matrix m n K)
    (rows : Fin r → m) (cols : Fin r → n) (h : (M.submatrix rows cols).det ≠ 0) :
    r ≤ M.rank := by
  have h1 := Matrix.rank_submatrix_le M rows cols
  rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at h1
  exact h1
theorem exists_minor {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n K) :
    ∃ (rows : Fin M.rank → m) (cols : Fin M.rank → n),
      (M.submatrix rows cols).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K M.col
  haveI : Finite κ := Finite.of_injective a ha
  haveI : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hsp]
    exact linearIndependent_iff_card_eq_finrank_span.mp hli
  obtain e := (Fintype.equivFinOfCardEq hcard).symm
  set cols : Fin M.rank → n := a ∘ e with hcols
  set N : Matrix m (Fin M.rank) K := M.submatrix id cols with hN
  have hNli : LinearIndependent K Nᵀ.row := by
    have : Nᵀ.row = (M.col ∘ a) ∘ e := by
      funext j i; rfl
    rw [this]; exact hli.comp e e.injective
  have hNr : N.rank = M.rank := by
    rw [← Matrix.rank_transpose, hNli.rank_matrix, Fintype.card_fin]
  obtain ⟨κ', b, hb, hsp', hli'⟩ := exists_linearIndependent' K N.row
  haveI : Finite κ' := Finite.of_injective b hb
  haveI : Fintype κ' := Fintype.ofFinite κ'
  have hcard' : Fintype.card κ' = M.rank := by
    rw [← hNr, Matrix.rank_eq_finrank_span_row, ← hsp']
    exact linearIndependent_iff_card_eq_finrank_span.mp hli'
  obtain e' := (Fintype.equivFinOfCardEq hcard').symm
  refine ⟨b ∘ e', cols, ?_⟩
  have hP : LinearIndependent K (M.submatrix (b ∘ e') cols).row := by
    have : (M.submatrix (b ∘ e') cols).row = (N.row ∘ b) ∘ e' := by
      funext j i; rfl
    rw [this]; exact hli'.comp e' e'.injective
  have hu := Matrix.linearIndependent_rows_iff_isUnit.mp hP
  exact (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero
theorem rank_le_of_minor_transfer {L : Type*} [Field L] {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n K) (N : Matrix m n L)
    (h : ∀ (r : ℕ) (rows : Fin r → m) (cols : Fin r → n),
      (N.submatrix rows cols).det ≠ 0 → (M.submatrix rows cols).det ≠ 0) :
    N.rank ≤ M.rank := by
  obtain ⟨rows, cols, hd⟩ := exists_minor N
  exact rank_ge_of_minor M rows cols (h _ rows cols hd)
theorem frac_rank_map_le {R R' : Type*} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
    {m n : Type*} [Fintype m] [Fintype n] (f : R →+* R') (M : Matrix m n R) :
    ((M.map f).map (algebraMap R' (FractionRing R'))).rank ≤
      (M.map (algebraMap R (FractionRing R))).rank := by
  apply rank_le_of_minor_transfer
  intro r rows cols hd
  have e1 : ((M.map f).map (algebraMap R' (FractionRing R'))).submatrix rows cols =
      ((M.submatrix rows cols).map f).map (algebraMap R' (FractionRing R')) := rfl
  have e2 : (M.map (algebraMap R (FractionRing R))).submatrix rows cols =
      (M.submatrix rows cols).map (algebraMap R (FractionRing R)) := rfl
  rw [e1, det_map', det_map'] at hd
  rw [e2, det_map']
  intro h0
  apply hd
  have : (M.submatrix rows cols).det = 0 :=
    (IsFractionRing.injective R (FractionRing R)) (by rw [h0, map_zero])
  rw [this, map_zero, map_zero]
theorem rank_map_field_le {R : Type*} [CommRing R] [IsDomain R] {L : Type*} [Field L]
    {m n : Type*} [Fintype m] [Fintype n] (f : R →+* L) (M : Matrix m n R) :
    (M.map f).rank ≤ (M.map (algebraMap R (FractionRing R))).rank := by
  apply rank_le_of_minor_transfer
  intro r rows cols hd
  have e1 : (M.map f).submatrix rows cols = (M.submatrix rows cols).map f := rfl
  have e2 : (M.map (algebraMap R (FractionRing R))).submatrix rows cols =
      (M.submatrix rows cols).map (algebraMap R (FractionRing R)) := rfl
  rw [e1, det_map'] at hd
  rw [e2, det_map']
  intro h0
  apply hd
  have : (M.submatrix rows cols).det = 0 :=
    (IsFractionRing.injective R (FractionRing R)) (by rw [h0, map_zero])
  rw [this, map_zero]
theorem exists_eval_rank_eq {σ : Type*} {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n (MvPolynomial σ ℚ)) :
    ∃ a : σ → ℚ, (M.map (MvPolynomial.eval a)).rank =
      (M.map (algebraMap _ (FractionRing (MvPolynomial σ ℚ)))).rank := by
  obtain ⟨rows, cols, hd⟩ := exists_minor (M.map (algebraMap _ (FractionRing (MvPolynomial σ ℚ))))
  have e2 : (M.map (algebraMap _ (FractionRing (MvPolynomial σ ℚ)))).submatrix rows cols =
      (M.submatrix rows cols).map (algebraMap _ (FractionRing (MvPolynomial σ ℚ))) := rfl
  rw [e2, det_map'] at hd
  have hp : (M.submatrix rows cols).det ≠ 0 := fun h => hd (by rw [h, map_zero])
  have : ∃ a : σ → ℚ, MvPolynomial.eval a (M.submatrix rows cols).det ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hp (MvPolynomial.funext (fun x => by rw [hc x, map_zero]))
  obtain ⟨a, ha⟩ := this
  refine ⟨a, le_antisymm (rank_map_field_le _ M) ?_⟩
  apply rank_ge_of_minor _ rows cols
  have e1 : (M.map (MvPolynomial.eval a)).submatrix rows cols =
      (M.submatrix rows cols).map (MvPolynomial.eval a) := rfl
  rw [e1, det_map']; exact ha
end PolMinors
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace PolLin
open MvPolynomial
variable {k s : ℕ}
noncomputable def zeroOut (S : Finset (Fin k)) :
    MvPolynomial (Fin k × Fin s) ℚ →ₐ[ℚ] MvPolynomial (Fin k × Fin s) ℚ :=
  aeval (fun x => if x.1 ∈ S then X x else 0)
noncomputable def fullSubst (p : MvPolynomial (Fin s) ℚ) : MvPolynomial (Fin k × Fin s) ℚ :=
  eval₂Hom C (fun i => ∑ j : Fin k, X (j, i)) p
theorem subst_eq_zeroOut (S : Finset (Fin k)) (p : MvPolynomial (Fin s) ℚ) :
    eval₂Hom C (fun i => ∑ j ∈ S, (X (j, i) : MvPolynomial (Fin k × Fin s) ℚ)) p =
      zeroOut S (fullSubst p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [fullSubst, zeroOut]
  | add p q hp hq => simp only [map_add, hp, hq, fullSubst]
  | mul_X p i hp =>
    simp only [map_mul, hp, fullSubst]
    congr 1
    simp only [eval₂Hom_X', map_sum, zeroOut, aeval_X]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
theorem zeroOut_monomial (S : Finset (Fin k)) (b : Fin k × Fin s →₀ ℕ) (c : ℚ) :
    zeroOut S (monomial b c) =
      if (∀ x ∈ b.support, x.1 ∈ S) then monomial b c else 0 := by
  rw [zeroOut, aeval_monomial]
  split_ifs with h
  · rw [monomial_eq]
    congr 1
    apply Finset.prod_congr rfl
    intro x hx
    dsimp only
    rw [if_pos (h x hx)]
  · push Not at h
    obtain ⟨x, hx, hxS⟩ := h
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero hx
    dsimp only
    rw [if_neg hxS]
    exact zero_pow (Finsupp.mem_support_iff.mp hx)
theorem coeff_zeroOut (S : Finset (Fin k)) (q : MvPolynomial (Fin k × Fin s) ℚ)
    (a : Fin k × Fin s →₀ ℕ) :
    coeff a (zeroOut S q) = if (∀ x ∈ a.support, x.1 ∈ S) then coeff a q else 0 := by
  classical
  conv_lhs => rw [q.as_sum]
  rw [map_sum, coeff_sum]
  simp_rw [zeroOut_monomial, apply_ite (coeff a), coeff_monomial, coeff_zero]
  by_cases ha : a ∈ q.support
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd ha h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp ha]; simp
    · intro b hb
      have : b ≠ a := fun h => ha (h ▸ hb)
      simp [this]
theorem alt_sum_superset (T : Finset (Fin k)) :
    ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      ((-1 : ℚ) ^ (k - S.card) * if T ⊆ S then 1 else 0) =
      if T = Finset.univ then 1 else 0 := by
  classical
  by_cases hT : T = Finset.univ
  · subst hT
    rw [if_pos rfl, Finset.sum_eq_single Finset.univ]
    · simp
    · intro S _ hS
      rw [if_neg]; · simp
      intro h; exact hS (Finset.univ_subset_iff.mp h)
    · intro h; simp at h
  · rw [if_neg hT]
    obtain ⟨j, hj⟩ : ∃ j, j ∉ T := by
      by_contra h; push Not at h; exact hT (Finset.eq_univ_iff_forall.mpr h)
    refine Finset.sum_involution (fun S _ => symmDiff S {j}) ?_ ?_ ?_ ?_
    · intro S _
      have hsub : T ⊆ symmDiff S {j} ↔ T ⊆ S := by
        constructor
        · intro h x hx
          have := h hx
          rw [Finset.mem_symmDiff] at this
          rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · rw [Finset.mem_singleton] at h1; exact absurd (h1 ▸ hx) hj
        · intro h x hx
          rw [Finset.mem_symmDiff]
          left; refine ⟨h hx, ?_⟩
          rw [Finset.mem_singleton]; rintro rfl; exact hj hx
      by_cases hS : T ⊆ S
      · have hS' : T ⊆ symmDiff S {j} := hsub.mpr hS
        rw [if_pos hS, if_pos hS', mul_one, mul_one]
        have hle : S.card ≤ k := by simpa using Finset.card_le_univ S
        by_cases hjS : j ∈ S
        · have hc : (symmDiff S {j}).card + 1 = S.card := by
            have : symmDiff S {j} = S.erase j := by
              ext x; simp [Finset.mem_symmDiff]; constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact ⟨h2, h1⟩
                · subst h1; exact absurd hjS h2
              · rintro ⟨h1, h2⟩; exact Or.inl ⟨h2, h1⟩
            rw [this, Finset.card_erase_add_one hjS]
          have : k - (symmDiff S {j}).card = (k - S.card) + 1 := by omega
          rw [this, pow_succ]; ring
        · have hc : (symmDiff S {j}).card = S.card + 1 := by
            have : symmDiff S {j} = insert j S := by
              ext x; simp [Finset.mem_symmDiff]; constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact Or.inr h1
                · exact Or.inl h1
              · rintro (h1 | h1)
                · subst h1; exact Or.inr ⟨rfl, hjS⟩
                · refine Or.inl ⟨h1, ?_⟩; rintro rfl; exact hjS h1
            rw [this, Finset.card_insert_of_notMem hjS]
          have hle2 : S.card + 1 ≤ k := by
            have := Finset.card_le_univ (insert j S)
            rw [Finset.card_insert_of_notMem hjS] at this; simpa using this
          have : k - S.card = (k - (symmDiff S {j}).card) + 1 := by omega
          rw [this, pow_succ]; ring
      · have hS' : ¬ T ⊆ symmDiff S {j} := fun h => hS (hsub.mp h)
        rw [if_neg hS, if_neg hS']; simp
    · intro S _ h
      intro hS
      have : symmDiff S {j} ≠ S := by
        intro h2
        have : j ∈ symmDiff S {j} ↔ j ∈ S := by rw [h2]
        rw [Finset.mem_symmDiff] at this
        by_cases hjS : j ∈ S <;> simp_all
      exact this hS
    · intro S _; simp
    · intro S _; simp [symmDiff_symmDiff_cancel_right]
theorem neg_one_pow_eq_C (e : ℕ) :
    ((-1 : MvPolynomial (Fin k × Fin s) ℚ) ^ e) = C ((-1 : ℚ) ^ e) := by
  simp [map_pow, map_neg, map_one]
theorem coeff_polarize (p : MvPolynomial (Fin s) ℚ) (a : Fin k × Fin s →₀ ℕ) :
    coeff a (polarize k p) =
      (if a.support.image Prod.fst = Finset.univ then 1 else 0) * coeff a (fullSubst p) := by
  classical
  unfold polarize
  rw [coeff_sum]
  simp_rw [neg_one_pow_eq_C, coeff_C_mul]
  have : ∀ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      (-1 : ℚ) ^ (k - S.card) *
        coeff a (eval₂Hom C (fun i => ∑ j ∈ S, (X (j, i) : MvPolynomial (Fin k × Fin s) ℚ)) p) =
      ((-1 : ℚ) ^ (k - S.card) * if a.support.image Prod.fst ⊆ S then 1 else 0) *
        coeff a (fullSubst p) := by
    intro S _
    rw [subst_eq_zeroOut, coeff_zeroOut]
    have hiff : (∀ x ∈ a.support, x.1 ∈ S) ↔ a.support.image Prod.fst ⊆ S := by
      constructor
      · intro h y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact h x hx
      · intro h x hx; exact h (Finset.mem_image_of_mem _ hx)
    by_cases h : a.support.image Prod.fst ⊆ S
    · rw [if_pos (hiff.mpr h), if_pos h]; ring
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]; ring
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul, alt_sum_superset]
theorem fullSubst_isHomogeneous {p : MvPolynomial (Fin s) ℚ} (hp : p.IsHomogeneous k) :
    (fullSubst (k := k) p).IsHomogeneous k := by
  have := hp.eval₂ (C : ℚ →+* MvPolynomial (Fin k × Fin s) ℚ) (fun i => ∑ j : Fin k, X (j, i))
    (fun r => isHomogeneous_C _ r)
    (fun i => IsHomogeneous.sum _ _ _ (fun j _ => isHomogeneous_X ℚ (j, i)))
  rw [one_mul] at this
  unfold fullSubst; rw [coe_eval₂Hom]; exact this
theorem polarize_bucketLinear {p : MvPolynomial (Fin s) ℚ} (hp : p.IsHomogeneous k)
    (bucket : Fin k) : BucketLinear (polarize k p) bucket := by
  classical
  intro a ha
  rw [mem_support_iff, coeff_polarize] at ha
  have hT : a.support.image Prod.fst = Finset.univ := by
    by_contra h; rw [if_neg h, zero_mul] at ha; exact ha rfl
  rw [if_pos hT, one_mul] at ha
  have hdeg := fullSubst_isHomogeneous (k := k) hp ha
  have htot : ∑ x : Fin k × Fin s, a x = k := by
    have hw : (Finsupp.weight 1) a = ∑ x : Fin k × Fin s, a x := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp
      · intro i; simp
    omega
  rw [Fintype.sum_prod_type] at htot
  set f : Fin k → ℕ := fun j => ∑ i : Fin s, a (j, i) with hf
  have hpos : ∀ j, 1 ≤ f j := by
    intro j
    have : j ∈ a.support.image Prod.fst := by rw [hT]; exact Finset.mem_univ j
    obtain ⟨x, hx, hxj⟩ := Finset.mem_image.mp this
    have hx' : 1 ≤ a x := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)
    calc 1 ≤ a x := hx'
      _ = a (j, x.2) := by rw [← hxj]
      _ ≤ f j := Finset.single_le_sum (f := fun i => a (j, i)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ x.2)
  have hsum : ∑ j, f j = k := htot
  have hle : f bucket ≤ 1 := by
    have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ bucket)
    have h2 : (Finset.univ.erase bucket).card ≤ ∑ j ∈ Finset.univ.erase bucket, f j := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum (fun j _ => hpos j)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
    have hk : 1 ≤ k := by
      have := bucket.isLt; omega
    omega
  exact le_antisymm hle (hpos bucket)
end PolLin
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace PolHom
open MvPolynomial
def MatHom {σ ι κ : Type*} (M : Matrix ι κ (MvPolynomial σ ℚ)) (d : ℕ) : Prop :=
  ∀ i j, (M i j).IsHomogeneous d
variable {σ : Type*}
theorem matHom_mul {ι κ ν' : Type*} [Fintype κ] {M : Matrix ι κ (MvPolynomial σ ℚ)}
    {N : Matrix κ ν' (MvPolynomial σ ℚ)} {a b : ℕ} (hM : MatHom M a) (hN : MatHom N b) :
    MatHom (M * N) (a + b) := by
  intro i j
  rw [Matrix.mul_apply]
  exact IsHomogeneous.sum _ _ _ (fun l _ => (hM i l).mul (hN l j))
theorem matHom_one {ι : Type*} [DecidableEq ι] : MatHom (1 : Matrix ι ι (MvPolynomial σ ℚ)) 0 := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs
  · exact isHomogeneous_one σ ℚ
  · exact isHomogeneous_zero σ ℚ 0
theorem matHom_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial σ ℚ)}
    (hM : MatHom M 1) (e : ℕ) : MatHom (M ^ e) e := by
  induction e with
  | zero => simpa using (matHom_one (σ := σ) (ι := ι))
  | succ e ih => rw [pow_succ]; exact matHom_mul ih hM
theorem matHom_submatrix {ι κ ι' κ' : Type*} {M : Matrix ι κ (MvPolynomial σ ℚ)} {d : ℕ}
    (hM : MatHom M d) (f : ι' → ι) (g : κ' → κ) : MatHom (M.submatrix f g) d :=
  fun i j => hM (f i) (g j)
theorem matHom_neg_one_pow_smul {ι κ : Type*} {M : Matrix ι κ (MvPolynomial σ ℚ)} {d : ℕ}
    (hM : MatHom M d) (e : ℕ) : MatHom ((-1 : MvPolynomial σ ℚ) ^ e • M) d := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  have : ((-1 : MvPolynomial σ ℚ) ^ e) = C ((-1 : ℚ) ^ e) := by simp
  rw [this]
  exact (hM i j).C_mul _
theorem matHom_schur {n r : ℕ} (hr : r ≤ n) (Cm : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hC : MatHom Cm 1) (j : ℕ) : MatHom (schurCoefficient hr Cm j) (j + 1) := by
  unfold schurCoefficient
  dsimp only
  split_ifs with hj
  · subst hj; exact matHom_submatrix hC _ _
  · apply matHom_neg_one_pow_smul
    have h1 := matHom_mul (matHom_mul (matHom_submatrix hC (bottomIndex hr) (topIndex hr))
      (matHom_pow (matHom_submatrix hC (topIndex hr) (topIndex hr)) (j - 1)))
      (matHom_submatrix hC (topIndex hr) (bottomIndex hr))
    have : 1 + (j - 1) + 1 = j + 1 := by omega
    rw [this] at h1
    exact h1
theorem matHom_polynomialPencil {n m : ℕ} (B : Fin m → QMatrix n) :
    MatHom (polynomialPencil B) 1 := by
  intro u v
  unfold polynomialPencil
  exact IsHomogeneous.sum _ _ _ (fun i _ => by
    simpa using (isHomogeneous_X ℚ i).mul (isHomogeneous_C (Fin m) (B i u v)))
theorem homogenizedJ_isHomogeneous {n m : ℕ} {A : QMatrix n} (S : Normalization A)
    (B : Fin m → QMatrix n) (k : ℕ) (u v : Fin k × Fin (n - S.r)) :
    (homogenizedJ S B k u v).IsHomogeneous k := by
  unfold homogenizedJ
  split_ifs with h
  · have hd := matHom_schur S.le _ (matHom_polynomialPencil (normalizedTuple S B))
      (u.1.val - v.1.val) u.2 v.2
    have := (isHomogeneous_X_pow (R := ℚ) (0 : Fin (m+1)) (k - (u.1.val - v.1.val) - 1)).mul
      (hd.rename_isHomogeneous (f := Fin.succ))
    have hk : k - (u.1.val - v.1.val) - 1 + (u.1.val - v.1.val + 1) = k := by
      have := u.1.isLt; omega
    rw [hk] at this
    exact this
  · exact isHomogeneous_zero _ _ _
end PolHom
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace PolDiag
open MvPolynomial
variable {s : ℕ}
theorem eval₂_scale {σ : Type*} {p : MvPolynomial σ ℚ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℚ) :
    eval₂Hom C (fun i => C c * X i) p = C (c ^ d) * p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum, Finset.mul_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [eval₂Hom_monomial, monomial_eq]
  have hdeg : (Finsupp.weight 1) b = d := hp (mem_support_iff.mp hb)
  have hw : (Finsupp.weight 1) b = ∑ i ∈ b.support, b i := by
    rw [Finsupp.weight_apply]; simp [Finsupp.sum]
  unfold Finsupp.prod
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hw, hdeg, ← map_pow]
  ring
theorem diag_subst {k : ℕ} (S : Finset (Fin k)) (p : MvPolynomial (Fin s) ℚ) :
    rename (Prod.snd : Fin k × Fin s → Fin s)
        (eval₂Hom C (fun i => ∑ j ∈ S, (X (j, i) : MvPolynomial (Fin k × Fin s) ℚ)) p) =
      eval₂Hom C (fun i => C (S.card : ℚ) * X i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, eval₂Hom_X', map_sum, rename_X]
    congr 1
    rw [Finset.sum_const, nsmul_eq_mul]
    simp
theorem stirling_factorial (k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      (-1 : ℚ) ^ (k - S.card) * (S.card : ℚ) ^ k = (k.factorial : ℚ) := by
  have h1 := Finset.sum_powerset_apply_card
    (fun j => (-1 : ℚ) ^ (k - j) * (j : ℚ) ^ k) (x := (Finset.univ : Finset (Fin k)))
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  rw [h1]
  have h2 := fwdDiff_iter_eq_sum_shift (1 : ℚ) (fun r : ℚ => r ^ k) k 0
  rw [fwdDiff_iter_eq_factorial] at h2
  simp only [zero_add, nsmul_eq_mul, mul_one] at h2
  have h3 : ((k.factorial : ℚ → ℚ) 0) = (k.factorial : ℚ) := rfl
  rw [h3] at h2
  rw [h2]
  apply Finset.sum_congr rfl
  intro j _
  rw [zsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring
theorem diag_polarize {k : ℕ} {p : MvPolynomial (Fin s) ℚ} (hp : p.IsHomogeneous k) :
    rename (Prod.snd : Fin k × Fin s → Fin s) (polarize k p) = C (k.factorial : ℚ) * p := by
  unfold polarize
  rw [map_sum]
  have : ∀ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      rename (Prod.snd : Fin k × Fin s → Fin s)
        ((-1 : MvPolynomial (Fin k × Fin s) ℚ) ^ (k - S.card) *
          eval₂Hom C (fun i => ∑ j ∈ S, (X (j, i) : MvPolynomial (Fin k × Fin s) ℚ)) p) =
      C ((-1 : ℚ) ^ (k - S.card) * (S.card : ℚ) ^ k) * p := by
    intro S _
    rw [map_mul, diag_subst, eval₂_scale hp, map_pow, map_neg, map_one, map_mul]
    have : ((-1 : MvPolynomial (Fin s) ℚ) ^ (k - S.card)) = C ((-1 : ℚ) ^ (k - S.card)) := by simp
    rw [this]; ring
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← map_sum, stirling_factorial]
end PolDiag
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace PolRound
open MvPolynomial
theorem rank_map_field_eq {K L : Type*} [Field K] [Field L] {m n : Type*} [Fintype m] [Fintype n]
    (f : K →+* L) (M : Matrix m n K) : (M.map f).rank = M.rank := by
  apply le_antisymm
  · apply PolMinors.rank_le_of_minor_transfer
    intro r rows cols hd h0
    apply hd
    have e1 : (M.map f).submatrix rows cols = (M.submatrix rows cols).map f := rfl
    rw [e1, PolMinors.det_map', h0, map_zero]
  · apply PolMinors.rank_le_of_minor_transfer
    intro r rows cols hd h0
    apply hd
    have e1 : (M.map f).submatrix rows cols = (M.submatrix rows cols).map f := rfl
    rw [e1, PolMinors.det_map'] at h0
    exact (map_eq_zero f).mp h0
theorem rank_add_le' {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  classical
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  calc Module.finrank K (LinearMap.range (A.mulVecLin + B.mulVecLin))
      ≤ Module.finrank K ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _
theorem rank_smul_le' {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]
    (c : K) (A : Matrix m n K) : (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, Matrix.rank_zero]; exact Nat.zero_le _
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)]
theorem rank_sum_le {K : Type*} [Field K] {m n ι : Type*} [Fintype m] [Fintype n]
    (F : Finset ι) (M : ι → Matrix m n K) : (∑ i ∈ F, M i).rank ≤ ∑ i ∈ F, (M i).rank := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le' _ _).trans (Nat.add_le_add_left ih _)
theorem eval_aeval' {σ τ : Type*} (a : τ → ℚ) (g : σ → MvPolynomial τ ℚ) (p : MvPolynomial σ ℚ) :
    eval a (aeval g p) = eval (fun x => eval a (g x)) p := by
  rw [aeval_eq_bind₁]
  simp only [eval, coe_eval₂Hom]
  have := eval₂Hom_bind₁ (RingHom.id ℚ) a g p
  simpa [coe_eval₂Hom] using this
theorem eval_eval₂Hom_C {σ τ : Type*} (a : τ → ℚ) (g : σ → MvPolynomial τ ℚ) (p : MvPolynomial σ ℚ) :
    eval a (eval₂Hom C g p) = eval (fun x => eval a (g x)) p := by
  have : eval₂Hom C g p = aeval g p := rfl
  rw [this, eval_aeval']
variable {k s : ℕ}
def upd (t : Fin k) (a : Fin k × Fin s → ℚ) (y : Fin s → ℚ) : Fin k × Fin s → ℚ :=
  fun x => if x.1 = t then y x.2 else a x
theorem lin_factor (e : Fin s → ℕ) (he : ∑ i, e i = 1) (y : Fin s → ℚ) :
    ∏ i, y i ^ e i = ∑ i, y i * ∏ i', (Pi.single i (1 : ℚ) i') ^ e i' := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i0, e i0 ≠ 0 := by
    by_contra h; push Not at h; simp [h] at he
  have hsplit := Finset.add_sum_erase Finset.univ e (Finset.mem_univ i0)
  have h1 : e i0 = 1 := by omega
  have h0 : ∀ i ≠ i0, e i = 0 := by
    intro i hi
    have : ∑ j ∈ Finset.univ.erase i0, e j = 0 := by omega
    exact (Finset.sum_eq_zero_iff.mp this) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  have hL : ∏ i, y i ^ e i = y i0 := by
    rw [Finset.prod_eq_single i0]
    · rw [h1, pow_one]
    · intro i _ hi; rw [h0 i hi, pow_zero]
    · intro h; exact absurd (Finset.mem_univ i0) h
  rw [hL, Finset.sum_eq_single i0]
  · rw [Finset.prod_eq_one]; · ring
    intro i' _
    by_cases h : i' = i0
    · subst h; simp
    · rw [h0 i' h, pow_zero]
  · intro i _ hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i0)]; · ring
    rw [h1, pow_one, Pi.single_apply, if_neg (Ne.symm hi)]
  · intro h; exact absurd (Finset.mem_univ i0) h
theorem eval_monomial_upd (t : Fin k) (a : Fin k × Fin s → ℚ) (y : Fin s → ℚ)
    (b : Fin k × Fin s →₀ ℕ) (c : ℚ) :
    eval (upd t a y) (monomial b c) =
      c * (∏ i, y i ^ b (t, i)) * ∏ j ∈ Finset.univ.erase t, ∏ i, a (j, i) ^ b (j, i) := by
  classical
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t), mul_assoc]
  congr 2
  · apply Finset.prod_congr rfl; intro i _; simp [upd]
  · apply Finset.prod_congr rfl; intro j hj
    apply Finset.prod_congr rfl; intro i _
    simp [upd, (Finset.mem_erase.mp hj).1]
theorem eval_upd_linear (t : Fin k) (p : MvPolynomial (Fin k × Fin s) ℚ)
    (hp : BucketLinear p t) (a : Fin k × Fin s → ℚ) (y : Fin s → ℚ) :
    eval (upd t a y) p = ∑ i, y i * eval (upd t a (Pi.single i 1)) p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  simp_rw [eval_monomial_upd]
  rw [lin_factor (fun i => b (t, i)) (hp b hb) y, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring
def mix (t : ℕ) (E : ℕ → Fin s → ℚ) (a : Fin k × Fin s → ℚ) : Fin k × Fin s → ℚ :=
  fun x => if x.1.val < t then E x.1.val x.2 else a x
noncomputable def phi (t : ℕ) (E : ℕ → Fin s → ℚ) :
    MvPolynomial (Fin k × Fin s) ℚ →ₐ[ℚ] MvPolynomial (Fin k × Fin s) ℚ :=
  aeval (fun x => if x.1.val < t then C (E x.1.val x.2) else X x)
theorem eval_phi (t : ℕ) (E : ℕ → Fin s → ℚ) (a : Fin k × Fin s → ℚ) (p : MvPolynomial (Fin k × Fin s) ℚ) :
    eval a (phi t E p) = eval (mix t E a) p := by
  rw [phi, eval_aeval']
  have : (fun x : Fin k × Fin s => eval a (if x.1.val < t then C (E x.1.val x.2) else X x)) =
      mix t E a := by
    funext x; unfold mix; split_ifs <;> simp
  rw [this]
noncomputable def fracRank {σ ι : Type*} [Fintype ι] (M : Matrix ι ι (MvPolynomial σ ℚ)) : ℕ :=
  (M.map (algebraMap _ (FractionRing (MvPolynomial σ ℚ)))).rank
noncomputable def linPencil {ι : Type*} {m : ℕ} (M : Fin m → Matrix ι ι ℚ) :
    Matrix ι ι (MvPolynomial (Fin m) ℚ) :=
  fun u v => ∑ i, X i * C (M i u v)
theorem linPencil_eval {ι : Type*} {m : ℕ} (M : Fin m → Matrix ι ι ℚ) (y : Fin m → ℚ) :
    (linPencil M).map (eval y) = ∑ i, y i • M i := by
  funext u v
  simp [linPencil, Matrix.sum_apply, mul_comm]
theorem thm35_general {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (M : Fin m → Matrix ι ι ℚ) :
    ∃ e ∈ signSupport m 4, cZero * (fracRank (linPencil M) : ℝ) ≤
      ((∑ i, signValue (e i) • M i).rank : ℝ) := by
  set eqv := Fintype.equivFin ι
  obtain ⟨e, he, hle⟩ := theorem_3_5 (fun i => (M i).submatrix eqv.symm eqv.symm)
  refine ⟨e, he, ?_⟩
  have h1 : (genericPencil (fun i => (M i).submatrix eqv.symm eqv.symm)) =
      ((linPencil M).map (algebraMap _ (FractionRing (MvPolynomial (Fin m) ℚ)))).submatrix
        eqv.symm eqv.symm := by
    funext u v; simp [genericPencil, linPencil]
  have h2 : pencilEval (fun i => (M i).submatrix eqv.symm eqv.symm) (fun i => signValue (e i)) =
      (∑ i, signValue (e i) • M i).submatrix eqv.symm eqv.symm := by
    funext u v; simp [pencilEval, Matrix.sum_apply]
  rw [h1, Matrix.rank_submatrix] at hle
  rw [h2, Matrix.rank_submatrix] at hle
  exact hle
theorem round_step {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (P : Matrix ι ι (MvPolynomial (Fin k × Fin (m+1)) ℚ)) (t : ℕ) (ht : t < k)
    (hP : ∀ u v, BucketLinear (P u v) ⟨t, ht⟩) (E : ℕ → Fin (m+1) → ℚ) :
    ∃ e ∈ signSupport (m+1) 4,
      cZero * (fracRank (P.map (phi t E)) : ℝ) ≤
        (fracRank (P.map (phi (t+1) (Function.update E t (fun i => signValue (e i))))) : ℝ) := by
  classical
  set T : Fin k := ⟨t, ht⟩
  obtain ⟨a, ha⟩ := PolMinors.exists_eval_rank_eq (P.map (phi t E))
  set base := mix t E a with hbase
  set M : Fin (m+1) → Matrix ι ι ℚ := fun i u v => eval (upd T base (Pi.single i 1)) (P u v)
  have hlin : ∀ y, P.map (eval (upd T base y)) = ∑ i, y i • M i := by
    intro y; funext u v
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, M]
    exact eval_upd_linear T (P u v) (hP u v) base y
  have hupd : upd T base (fun i => base (T, i)) = base := by
    funext x; unfold upd; split_ifs with h
    · rw [← h]
    · rfl
  have hQ : (P.map (phi t E)).map (eval a) = P.map (eval base) := by
    funext u v; simp [Matrix.map_apply, eval_phi, hbase]
  have hρ : fracRank (P.map (phi t E)) ≤ fracRank (linPencil M) := by
    unfold fracRank
    rw [← ha, hQ, ← hupd, hlin, ← linPencil_eval]
    exact PolMinors.rank_map_field_le _ _
  obtain ⟨e, he, hle⟩ := thm35_general M
  refine ⟨e, he, ?_⟩
  set E' := Function.update E t (fun i => signValue (e i))
  have hmix : mix (t+1) E' a = upd T base (fun i => signValue (e i)) := by
    funext x
    unfold mix upd
    by_cases hx : x.1 = T
    · have : x.1.val = t := by rw [hx]
      rw [if_pos (by omega), if_pos hx, this]; simp [E']
    · have hne : x.1.val ≠ t := fun h => hx (Fin.ext h)
      rw [if_neg hx, hbase]; unfold mix
      by_cases hlt : x.1.val < t
      · rw [if_pos (by omega), if_pos hlt]; simp [E', hne]
      · rw [if_neg (by omega), if_neg hlt]
  have hfin : ((∑ i, signValue (e i) • M i).rank : ℝ) ≤ (fracRank (P.map (phi (t+1) E')) : ℝ) := by
    have h1 : (P.map (phi (t+1) E')).map (eval a) = ∑ i, signValue (e i) • M i := by
      rw [← hlin, ← hmix]; funext u v; simp [Matrix.map_apply, eval_phi]
    have := PolMinors.rank_map_field_le (eval a) (P.map (phi (t+1) E'))
    rw [h1] at this
    exact_mod_cast this
  calc cZero * (fracRank (P.map (phi t E)) : ℝ)
      ≤ cZero * (fracRank (linPencil M) : ℝ) := by
        apply mul_le_mul_of_nonneg_left (by exact_mod_cast hρ); norm_num [cZero]
    _ ≤ _ := hle
    _ ≤ _ := hfin
theorem phi_zero (E : ℕ → Fin s → ℚ) (p : MvPolynomial (Fin k × Fin s) ℚ) :
    phi 0 E p = p := by
  unfold phi
  have : (fun x : Fin k × Fin s => if x.1.val < 0 then C (E x.1.val x.2) else X x) = X := by
    funext x; simp
  rw [this, aeval_X_left_apply]
theorem round_all {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (P : Matrix ι ι (MvPolynomial (Fin k × Fin (m+1)) ℚ))
    (hP : ∀ u v (j : Fin k), BucketLinear (P u v) j) :
    ∀ t ≤ k, ∃ E : ℕ → Fin (m+1) → ℚ,
      (∀ j < t, ∃ e ∈ signSupport (m+1) 4, E j = fun i => signValue (e i)) ∧
      cZero ^ t * (fracRank P : ℝ) ≤ (fracRank (P.map (phi t E)) : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun _ _ => 0, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
    have : P.map (phi 0 (fun _ _ => (0 : ℚ))) = P := by
      funext u v; simp [phi_zero]
    rw [this, pow_zero, one_mul]
  | succ t ih =>
    intro ht
    obtain ⟨E, hE, hr⟩ := ih (by omega)
    obtain ⟨e, he, hstep⟩ := round_step P t (by omega) (fun u v => hP u v ⟨t, by omega⟩) E
    refine ⟨Function.update E t (fun i => signValue (e i)), ?_, ?_⟩
    · intro j hj
      by_cases hjt : j = t
      · subst hjt; exact ⟨e, he, by simp⟩
      · obtain ⟨e', he', h'⟩ := hE j (by omega)
        exact ⟨e', he', by simp [hjt, h']⟩
    · calc cZero ^ (t+1) * (fracRank P : ℝ) = cZero * (cZero ^ t * (fracRank P : ℝ)) := by ring
        _ ≤ cZero * (fracRank (P.map (phi t E)) : ℝ) := by
          apply mul_le_mul_of_nonneg_left hr; norm_num [cZero]
        _ ≤ _ := hstep
theorem fracRank_phi_all {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι (MvPolynomial (Fin k × Fin s) ℚ)) (E : ℕ → Fin s → ℚ) :
    fracRank (P.map (phi k E)) = (P.map (eval (fun x : Fin k × Fin s => E x.1.val x.2))).rank := by
  unfold fracRank
  have : (P.map (phi k E)).map (algebraMap _ (FractionRing (MvPolynomial (Fin k × Fin s) ℚ))) =
      (P.map (eval (fun x : Fin k × Fin s => E x.1.val x.2))).map
        (algebraMap ℚ (FractionRing (MvPolynomial (Fin k × Fin s) ℚ))) := by
    funext u v
    simp only [Matrix.map_apply]
    have hc : phi k E (P u v) = C (eval (fun x : Fin k × Fin s => E x.1.val x.2) (P u v)) := by
      unfold phi
      have hg : (fun x : Fin k × Fin s => if x.1.val < k then C (E x.1.val x.2) else X x) =
          fun x => C (E x.1.val x.2) := by
        funext x; rw [if_pos x.1.isLt]
      rw [hg]
      induction P u v using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]
    rw [hc, IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin k × Fin s) ℚ)
      (FractionRing (MvPolynomial (Fin k × Fin s) ℚ)), MvPolynomial.algebraMap_eq]
  rw [this, rank_map_field_eq]
end PolRound
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace PolDehom
open MvPolynomial PolRound
theorem schur_map {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {n r : ℕ} (hr : r ≤ n)
    (C : Matrix (Fin n) (Fin n) R) (j : ℕ) :
    (schurCoefficient hr C j).map f = schurCoefficient hr (C.map f) j := by
  unfold schurCoefficient
  dsimp only
  split_ifs with hj
  · rfl
  · rw [Matrix.map_smul', Matrix.map_mul, Matrix.map_mul, Matrix.map_pow]
    · simp [map_pow, map_neg, map_one, Matrix.submatrix_map]
    · intro a b; simp
theorem pencil_eval {n m : ℕ} {A : QMatrix n} (S : Normalization A) (B : Fin m → QMatrix n)
    (x : Fin m → ℚ) :
    (polynomialPencil (normalizedTuple S B)).map (eval x) =
      (S.left : QMatrix n) * pencilEval B x * (S.right : QMatrix n) := by
  funext u v
  simp only [Matrix.map_apply, polynomialPencil, map_sum, map_mul, eval_X, eval_C,
    pencilEval, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, normalizedTuple,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
theorem eval_scale {σ : Type*} {p : MvPolynomial σ ℚ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℚ)
    (y : σ → ℚ) : eval (fun i => c * y i) p = c ^ d * eval y p := by
  have h := congrArg (eval y) (PolDiag.eval₂_scale hp c)
  rw [eval_eval₂Hom_C] at h
  simpa using h
theorem hJ_entry {n m : ℕ} {A : QMatrix n} (S : Normalization A) (B : Fin m → QMatrix n) (k : ℕ)
    (y : Fin (m+1) → ℚ) (u v : Fin k × Fin (n - S.r)) :
    ((homogenizedJ S B k).map (eval y)) u v =
      if v.1 ≤ u.1 then y 0 ^ (k - (u.1.val - v.1.val) - 1) *
        eval (y ∘ Fin.succ) (schurCoefficient S.le (polynomialPencil (normalizedTuple S B))
          (u.1.val - v.1.val) u.2 v.2) else 0 := by
  simp only [Matrix.map_apply, homogenizedJ]
  split_ifs
  · rw [map_mul, map_pow, eval_X, eval_rename]
  · simp
theorem sJ_entry {n m : ℕ} {A : QMatrix n} (S : Normalization A) (B : Fin m → QMatrix n) (k : ℕ)
    (b : Fin m → ℚ) (u v : Fin k × Fin (n - S.r)) :
    scalarJ S (pencilEval B b) k u v =
      if v.1 ≤ u.1 then eval b (schurCoefficient S.le (polynomialPencil (normalizedTuple S B))
          (u.1.val - v.1.val) u.2 v.2) else 0 := by
  unfold scalarJ truncatedSchur
  split_ifs
  · rw [← pencil_eval, ← schur_map]; rfl
  · rfl
theorem dehom {n m : ℕ} {A : QMatrix n} (S : Normalization A) (B : Fin m → QMatrix n) (k : ℕ)
    (hk : 0 < k) (bt : Fin (m+1) → ℤ) :
    ((homogenizedJ S B k).map (eval (fun i => (bt i : ℚ)))).rank ≤
      (scalarJ S (pencilEval B (directionFromSum bt)) k).rank := by
  classical
  by_cases h0 : bt 0 = 0
  · 
    set J := scalarJ S (pencilEval B (directionFromSum bt)) k
    have hb : directionFromSum bt = fun i => (bt i.succ : ℚ) := by
      funext i; simp [directionFromSum, h0]
    have key : (homogenizedJ S B k).map (eval (fun i => (bt i : ℚ))) =
        Matrix.diagonal (fun u : Fin k × Fin (n - S.r) => if u.1.val = k - 1 then (1 : ℚ) else 0) * J *
        Matrix.diagonal (fun v : Fin k × Fin (n - S.r) => if v.1.val = 0 then (1 : ℚ) else 0) := by
      funext u v
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hJ_entry]
      simp only [J, sJ_entry, hb, h0, Int.cast_zero]
      have hu := u.1.isLt
      have hv := v.1.isLt
      by_cases hle : v.1 ≤ u.1
      · have hle' : v.1.val ≤ u.1.val := hle
        by_cases hd : u.1.val - v.1.val = k - 1
        · have h1 : u.1.val = k - 1 := by omega
          have h2 : v.1.val = 0 := by omega
          rw [if_pos hle, if_pos hle, if_pos h1, if_pos h2, hd]
          have h3 : k - (k - 1) - 1 = 0 := by omega
          rw [h3, pow_zero, one_mul, one_mul, mul_one]
          rfl
        · rw [if_pos hle, if_pos hle, zero_pow (by omega), zero_mul]
          split_ifs <;> first | (exfalso; omega) | ring
      · rw [if_neg hle, if_neg hle]; ring
    rw [key]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · set b := directionFromSum bt
    have hb : (fun i => (bt i : ℚ)) ∘ Fin.succ = fun i => (bt 0 : ℚ) * b i := by
      funext i
      simp only [Function.comp, b, directionFromSum, if_neg h0]
      field_simp
    have key : (homogenizedJ S B k).map (eval (fun i => (bt i : ℚ))) =
        ((bt 0 : ℚ) ^ k) • scalarJ S (pencilEval B b) k := by
      funext u v
      rw [hJ_entry, Matrix.smul_apply, sJ_entry, hb]
      split_ifs with hle
      · rw [eval_scale (PolHom.matHom_schur S.le _
          (PolHom.matHom_polynomialPencil (normalizedTuple S B)) (u.1.val - v.1.val) u.2 v.2),
          smul_eq_mul, ← mul_assoc, ← pow_add]
        congr 2
        have := u.1.isLt; have hle' : v.1.val ≤ u.1.val := hle; omega
      · simp
    rw [key, Matrix.rank_smul_of_mem_nonZeroDivisors]
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (by exact_mod_cast h0))
theorem eq18 {n m : ℕ} {A : QMatrix n} (S : Normalization A) (B : Fin m → QMatrix n) (k : ℕ) :
    (genericJ S B k).rank ≤ fracRank (homogenizedJ S B k) := by
  set ψ : MvPolynomial (Fin (m+1)) ℚ →ₐ[ℚ] MvPolynomial (Fin m) ℚ :=
    aeval (Fin.cases 1 X) with hψ
  have h1 : (homogenizedJ S B k).map ψ.toRingHom = polynomialJ S B k := by
    funext u v
    simp only [Matrix.map_apply, homogenizedJ, polynomialJ, truncatedSchur]
    split_ifs
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, hψ, aeval_X,
        Fin.cases_zero, one_pow, one_mul, aeval_rename]
      have : (Fin.cases (1 : MvPolynomial (Fin m) ℚ) X ∘ Fin.succ) = X := by
        funext i; simp
      rw [this, aeval_X_left_apply]
    · simp
  have := PolMinors.frac_rank_map_le ψ.toRingHom (homogenizedJ S B k)
  rw [h1] at this
  exact this
end PolDehom
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace PolFam
open MvPolynomial PolRound
def ds (q : ℕ) : (ℕ → ℕ) → ℕ → ℕ
  | _, 0 => 0
  | a, k+1 => a 0 + q * ds q (fun i => a (i+1)) k
theorem ds_lt {q : ℕ} (hq : 0 < q) : ∀ (k : ℕ) (a : ℕ → ℕ), (∀ i, a i < q) → ds q a k < q ^ k := by
  intro k
  induction k with
  | zero => intro a _; simp [ds]
  | succ k ih =>
    intro a ha
    have h1 := ih (fun i => a (i+1)) (fun i => ha (i+1))
    have h2 := ha 0
    simp only [ds, pow_succ]
    have : q * ds q (fun i => a (i + 1)) k ≤ q * (q ^ k - 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : q * (q ^ k - 1) = q ^ k * q - q := by
      rw [Nat.mul_sub, mul_one, mul_comm]
    have h4 : q ≤ q ^ k * q := Nat.le_mul_of_pos_left q (pow_pos hq k)
    omega
theorem ds_digit {q : ℕ} (hq : 0 < q) : ∀ (k : ℕ) (a : ℕ → ℕ), (∀ i, a i < q) →
    ∀ j < k, (ds q a k / q ^ j) % q = a j := by
  intro k
  induction k with
  | zero => intro a _ j hj; omega
  | succ k ih =>
    intro a ha j hj
    simp only [ds]
    cases j with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0)]
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have : (a 0 + q * ds q (fun i => a (i + 1)) k) / q = ds q (fun i => a (i + 1)) k := by
        rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ha 0), zero_add]
      rw [this]
      exact ih (fun i => a (i+1)) (fun i => ha (i+1)) j (by omega)
theorem fieldCard_pos (m : ℕ) : 0 < fieldCard m := by unfold fieldCard; positivity
theorem seedCard_pos (m : ℕ) : 0 < seedCard m 4 := by unfold seedCard; exact pow_pos (fieldCard_pos m) 4
theorem mem_signSupport {m : ℕ} {e : SignVector m} (he : e ∈ signSupport m 4) :
    ∃ a < seedCard m 4, signSeed m 4 a = e := by
  unfold signSupport signList at he
  rw [List.mem_toFinset, List.mem_map] at he
  obtain ⟨a, ha, rfl⟩ := he
  exact ⟨a, List.mem_range.mp ha, rfl⟩
theorem subsetSum_mem (k m : ℕ) (e : ℕ → SignVector (m+1))
    (he : ∀ j < k, e j ∈ signSupport (m+1) 4) (T : Finset (Fin k)) :
    ∃ b ∈ directionFamily k m, ∃ bt : Fin (m+1) → ℤ, b = directionFromSum bt ∧
      ∀ i, (bt i : ℚ) = ∑ j ∈ T, signValue (e j.val i) := by
  classical
  set q := seedCard (m+1) 4
  have hq := seedCard_pos (m+1)
  have hex : ∀ j, ∃ a < q, j < k → signSeed (m+1) 4 a = e j := by
    intro j
    by_cases hj : j < k
    · obtain ⟨a, ha, h⟩ := mem_signSupport (he j hj); exact ⟨a, ha, fun _ => h⟩
    · exact ⟨0, hq, fun h => absurd h hj⟩
  choose a ha hae using hex
  set tuple := ds q a k
  set ind : ℕ → ℕ := fun j => if (∃ h : j < k, (⟨j, h⟩ : Fin k) ∈ T) then 1 else 0
  set subset := ds 2 ind k
  have hind : ∀ i, ind i < 2 := by intro i; simp only [ind]; split_ifs <;> omega
  set bt := subsetSignSum k (m+1) tuple subset
  refine ⟨directionFromSum bt, ?_, bt, rfl, ?_⟩
  · unfold directionFamily directionList
    rw [List.mem_toFinset, List.mem_flatMap]
    refine ⟨tuple, List.mem_range.mpr (ds_lt hq k a ha), ?_⟩
    rw [List.mem_map]
    exact ⟨subset, List.mem_range.mpr (ds_lt (by norm_num) k ind hind), rfl⟩
  · intro i
    simp only [bt, subsetSignSum]
    push_cast
    rw [Finset.sum_range]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ T)]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hzero : ∑ x ∈ Finset.univ.filter (fun j : Fin k => j ∉ T), (if subset.testBit x.val then
        (if signSeed (m + 1) 4 (tuple / seedCard (m + 1) 4 ^ x.val % seedCard (m + 1) 4) i then -1 else 1 : ℚ)
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjT : j ∉ T := (Finset.mem_filter.mp hj).2
      have : subset.testBit j.val = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, ds_digit (by norm_num) k ind hind j.val j.isLt]
        simp [ind, hjT]
      rw [this]; simp
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl
    intro j hjT
    have h1 : subset.testBit j.val = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, ds_digit (by norm_num) k ind hind j.val j.isLt]
      simp [ind, hjT]
    have h2 : tuple / seedCard (m + 1) 4 ^ j.val % seedCard (m + 1) 4 = a j.val :=
      ds_digit hq k a ha j.val j.isLt
    rw [if_pos h1, h2, hae j.val j.isLt]
    unfold signValue
    split_ifs <;> simp
theorem fieldCard_le (m : ℕ) : fieldCard m ≤ 2 * max 2 m := by
  unfold fieldCard fieldDegree
  set x := max 2 m
  have hx : 1 < x := by omega
  have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hx
  rw [Nat.pred_eq_sub_one] at h1
  have hc : 1 ≤ Nat.clog 2 x := by
    by_contra h
    push Not at h
    have : Nat.clog 2 x = 0 := by omega
    have h2 := Nat.le_pow_clog (b := 2) (by norm_num) x
    rw [this] at h2; omega
  have : 2 ^ Nat.clog 2 x = 2 * 2 ^ (Nat.clog 2 x - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega
theorem directionList_length (k m : ℕ) :
    (directionList k m).length = seedCard (m+1) 4 ^ k * 2 ^ k := by
  unfold directionList
  rw [List.length_flatMap]
  simp [List.sum_replicate, List.map_const']
theorem family_card (k m : ℕ) :
    (directionFamily k m).card ≤ 2 ^ (5 * k) * (m + 2) ^ (4 * k) := by
  unfold directionFamily
  refine (List.toFinset_card_le _).trans ?_
  rw [directionList_length]
  unfold seedCard
  have h := fieldCard_le (m+1)
  calc (fieldCard (m+1) ^ 4) ^ k * 2 ^ k ≤ ((2 * (m + 2)) ^ 4) ^ k * 2 ^ k := by
        apply Nat.mul_le_mul_right
        apply Nat.pow_le_pow_left
        apply Nat.pow_le_pow_left
        omega
    _ = 2 ^ (5 * k) * (m + 2) ^ (4 * k) := by
        rw [← pow_mul, mul_pow, show 5 * k = 4 * k + k by ring, pow_add]; ring
theorem subsetSignSum_abs (k s tuple subset : ℕ) (i : Fin s) :
    |subsetSignSum k s tuple subset i| ≤ k := by
  unfold subsetSignSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ Finset.range k, |(if subset.testBit j then
          (if signSeed s 4 ((tuple / seedCard s 4 ^ j) % seedCard s 4) i then -1 else 1) else 0 : ℤ)|
      ≤ ∑ j ∈ Finset.range k, (1 : ℤ) := by
        apply Finset.sum_le_sum; intro j _; split_ifs <;> simp
    _ = k := by simp
theorem coord_bound (k m : ℕ) (hk : 0 < k) :
    ∀ b ∈ directionFamily k m, ∀ i, (b i).num.natAbs ≤ k ∧ (b i).den ≤ k := by
  intro b hb i
  unfold directionFamily directionList at hb
  rw [List.mem_toFinset, List.mem_flatMap] at hb
  obtain ⟨tuple, _, hb⟩ := hb
  rw [List.mem_map] at hb
  obtain ⟨subset, _, rfl⟩ := hb
  set bt := subsetSignSum k (m+1) tuple subset
  have hz : ∀ j, (bt j).natAbs ≤ k := by
    intro j; have := subsetSignSum_abs k (m+1) tuple subset j
    have : ((bt j).natAbs : ℤ) ≤ k := by rw [Int.natCast_natAbs]; exact this
    exact_mod_cast this
  unfold directionFromSum
  split_ifs with h0
  · rw [Rat.num_intCast, Rat.den_intCast]; exact ⟨hz _, hk⟩
  · rw [Rat.intCast_div_eq_divInt]
    constructor
    · have hd := Rat.num_dvd (bt i.succ) h0
      by_cases hz0 : bt i.succ = 0
      · rw [hz0]; simp
      · exact (Int.natAbs_le_of_dvd_ne_zero hd hz0).trans (hz _)
    · have hd := Int.natCast_dvd.mp (Rat.den_dvd (bt i.succ) (bt 0))
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) hd
      have h2 := hz 0
      omega
end PolFam
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
namespace PolMain
open MvPolynomial PolRound
theorem perm_unit {n : ℕ} (π : Equiv.Perm (Fin n)) : IsUnit ((Equiv.Perm.sign π : ℤ) : ℚ) := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
theorem exists_normalization {n : ℕ} (A : QMatrix n) : Nonempty (Normalization A) := by
  classical
  obtain ⟨V, U, e, hV, hU, hN⟩ := Matrix.exists_rank_normal_form A
  have hr : A.rank ≤ n := by simpa using Matrix.rank_le_width A
  have hcard : A.rank + (Fintype.card (Fin n) - A.rank) = n := by simp; omega
  set e0 : Fin n ≃ Fin A.rank ⊕ Fin (Fintype.card (Fin n) - A.rank) :=
    (finSumFinEquiv.trans (finCongr hcard)).symm with he0
  set π : Equiv.Perm (Fin n) := e0.trans e.symm
  set P : QMatrix n := (1 : QMatrix n).submatrix π id
  set P' : QMatrix n := (1 : QMatrix n).submatrix id π
  have hP : IsUnit P := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp only [P, Matrix.det_permute, Matrix.det_one, mul_one]
    exact perm_unit π
  have hP' : IsUnit P' := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp only [P', Matrix.det_permute', Matrix.det_one, mul_one]
    exact perm_unit π
  have hblock : ∀ x y : Fin A.rank ⊕ Fin (Fintype.card (Fin n) - A.rank),
      Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) ℚ) 0 0
        (0 : Matrix (Fin (Fintype.card (Fin n) - A.rank)) (Fin (Fintype.card (Fin n) - A.rank)) ℚ) x y =
      if e0.symm x = e0.symm y ∧ (e0.symm x).val < A.rank then 1 else 0 := by
    intro x y
    rcases x with a | a <;> rcases y with b | b <;>
      simp [he0, Matrix.fromBlocks, Matrix.one_apply, Fin.ext_iff] <;> omega
  refine ⟨⟨A.rank, hr, rfl, (hP.mul hV).unit, (hU.mul hP').unit, ?_⟩⟩
  simp only [IsUnit.unit_spec]
  have : P * V * A * (U * P') = P * (V * A * U) * P' := by simp only [Matrix.mul_assoc]
  rw [this, hN]
  have h1 : ∀ M : QMatrix n, P * M = M.submatrix π id := by
    intro M; funext i j
    simp [P, Matrix.mul_apply, Matrix.one_apply]
  have h2 : ∀ M : QMatrix n, M * P' = M.submatrix id π := by
    intro M; funext i j
    simp [P', Matrix.mul_apply, Matrix.one_apply]
  rw [h1, h2]
  funext i j
  simp only [Matrix.submatrix_apply, id]
  rw [hblock]
  simp [π]
theorem pol_rank {n m : ℕ} {A : QMatrix n} (S : Normalization A) (B : Fin m → QMatrix n) (k : ℕ) :
    fracRank (homogenizedJ S B k) ≤ fracRank (polarizedJ S B k) := by
  unfold fracRank
  have h1 := PolMinors.frac_rank_map_le
    (MvPolynomial.rename (Prod.snd : Fin k × Fin (m+1) → Fin (m+1))).toRingHom (polarizedJ S B k)
  have h2 : (polarizedJ S B k).map (MvPolynomial.rename (Prod.snd : Fin k × Fin (m+1) → Fin (m+1))).toRingHom =
      (MvPolynomial.C (k.factorial : ℚ) : MvPolynomial (Fin (m+1)) ℚ) • homogenizedJ S B k := by
    funext u v
    simp only [Matrix.map_apply, polarizedJ, Matrix.smul_apply, smul_eq_mul, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [PolDiag.diag_polarize (PolHom.homogenizedJ_isHomogeneous S B k u v)]
  rw [h2] at h1
  have h3 : ((MvPolynomial.C (k.factorial : ℚ) : MvPolynomial (Fin (m+1)) ℚ) • homogenizedJ S B k).map
      (algebraMap _ (FractionRing (MvPolynomial (Fin (m + 1)) ℚ))) =
      (algebraMap _ (FractionRing (MvPolynomial (Fin (m + 1)) ℚ)) (MvPolynomial.C (k.factorial : ℚ) : MvPolynomial (Fin (m+1)) ℚ)) •
        (homogenizedJ S B k).map (algebraMap _ (FractionRing (MvPolynomial (Fin (m + 1)) ℚ))) := by
    ext u v; simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [h3, Matrix.rank_smul_of_mem_nonZeroDivisors] at h1
  · exact h1
  · apply mem_nonZeroDivisors_of_ne_zero
    intro h0
    have : (MvPolynomial.C (k.factorial : ℚ) : MvPolynomial (Fin (m + 1)) ℚ) = 0 :=
      IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin (m + 1)) ℚ)) (by rw [h0, map_zero])
    rw [MvPolynomial.C_eq_zero] at this
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) this
theorem eval_polarize {k s : ℕ} (a : Fin k × Fin s → ℚ) (p : MvPolynomial (Fin s) ℚ) :
    eval a (polarize k p) = ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset,
      (-1 : ℚ) ^ (k - T.card) * eval (fun i => ∑ j ∈ T, a (j, i)) p := by
  unfold polarize
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [map_mul, eval_eval₂Hom_C]
  simp
theorem main_ineq {n m : ℕ} (B : Fin m → QMatrix n) (A : QMatrix n) (S : Normalization A)
    (k : ℕ) (hk : 0 < k) :
    ∃ b ∈ directionFamily k m, beta k * ((genericJ S B k).rank : ℝ) ≤
      ((scalarJ S (pencilEval B b) k).rank : ℝ) := by
  classical
  set P := polarizedJ S B k with hPdef
  have hP : ∀ u v (j : Fin k), BucketLinear (P u v) j := fun u v j =>
    PolLin.polarize_bucketLinear (PolHom.homogenizedJ_isHomogeneous S B k u v) j
  obtain ⟨E, hE, hr⟩ := round_all P hP k le_rfl
  rw [fracRank_phi_all] at hr
  choose e he hEe using hE
  set e' : ℕ → SignVector (m+1) := fun j => if h : j < k then e j h else fun _ => false
  have he' : ∀ j < k, e' j ∈ signSupport (m+1) 4 := fun j hj => by simp [e', hj, he]
  have hEe' : ∀ j < k, E j = fun i => signValue (e' j i) := fun j hj => by simp [e', hj, hEe]
  set a : Fin k × Fin (m+1) → ℚ := fun x => E x.1.val x.2 with ha
  set y : Finset (Fin k) → Fin (m+1) → ℚ := fun T i => ∑ j ∈ T, a (j, i) with hy
  set H := homogenizedJ S B k with hH
  have hsplit : P.map (eval a) = ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset,
      ((-1 : ℚ) ^ (k - T.card)) • H.map (eval (y T)) := by
    funext u v
    simp only [hPdef, polarizedJ, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [eval_polarize]
  obtain ⟨T0, hT0, hmax⟩ := Finset.exists_max_image ((Finset.univ : Finset (Fin k)).powerset)
    (fun T => (H.map (eval (y T))).rank) ⟨∅, by simp⟩
  have hsum : (P.map (eval a)).rank ≤ 2 ^ k * (H.map (eval (y T0))).rank := by
    rw [hsplit]
    refine (rank_sum_le _ _).trans ?_
    calc ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset,
          (((-1 : ℚ) ^ (k - T.card)) • H.map (eval (y T))).rank
        ≤ ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset, (H.map (eval (y T0))).rank :=
          Finset.sum_le_sum (fun T hT => (rank_smul_le' _ _).trans (hmax T hT))
      _ = 2 ^ k * (H.map (eval (y T0))).rank := by simp [Finset.card_powerset]
  obtain ⟨b, hb, bt, hbt, hbti⟩ := PolFam.subsetSum_mem k m e' he' T0
  have hyT : y T0 = fun i => (bt i : ℚ) := by
    funext i
    rw [hbti]
    simp only [hy, ha]
    apply Finset.sum_congr rfl
    intro j _
    rw [hEe' j.val j.isLt]
  have hd := PolDehom.dehom S B k hk bt
  rw [← hyT, ← hbt] at hd
  have h18 := PolDehom.eq18 S B k
  have h55 := pol_rank S B k
  refine ⟨b, hb, ?_⟩
  have hbeta : beta k * 2 ^ k = cZero ^ k := by
    unfold beta cZero; rw [← mul_pow]; norm_num
  have hb0 : 0 ≤ beta k := by unfold beta; positivity
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hg : ((genericJ S B k).rank : ℝ) ≤ (fracRank P : ℝ) := by exact_mod_cast h18.trans h55
  have hsumR : ((P.map (eval a)).rank : ℝ) ≤ 2 ^ k * ((H.map (eval (y T0))).rank : ℝ) := by
    exact_mod_cast hsum
  have hdR : ((H.map (eval (y T0))).rank : ℝ) ≤ ((scalarJ S (pencilEval B b) k).rank : ℝ) := by
    exact_mod_cast hd
  have key : beta k * 2 ^ k * ((genericJ S B k).rank : ℝ) ≤
      2 ^ k * ((scalarJ S (pencilEval B b) k).rank : ℝ) := by
    rw [hbeta]
    calc cZero ^ k * ((genericJ S B k).rank : ℝ) ≤ cZero ^ k * (fracRank P : ℝ) :=
          mul_le_mul_of_nonneg_left hg (by unfold cZero; positivity)
      _ ≤ ((P.map (eval a)).rank : ℝ) := hr
      _ ≤ _ := hsumR.trans (mul_le_mul_of_nonneg_left hdR h2k.le)
  nlinarith
end PolMain
end CommutativeRankNC.Approximation
open CommutativeRankNC.Approximation in
theorem solution (k : ℕ) (hk : 0 < k) :
    ∃ C d : ℕ, 0 < C ∧ ∀ m : ℕ,
      (directionFamily k m).card ≤ C * (m+2)^d ∧
      (∀ b ∈ directionFamily k m, ∀ i, (b i).num.natAbs ≤ k ∧ (b i).den ≤ k) ∧
      ∀ (n : ℕ) (B : Fin m → QMatrix n) (A : QMatrix n), A ∈ matrixSpace B →
        Nonempty (Normalization A) ∧ ∀ S : Normalization A, ∃ b ∈ directionFamily k m,
          beta k * ((genericJ S B k).rank : ℝ) ≤ ((scalarJ S (pencilEval B b) k).rank : ℝ) := by
  refine ⟨2 ^ (5 * k), 4 * k, by positivity, fun m => ⟨PolFam.family_card k m,
    PolFam.coord_bound k m hk, fun n B A _ => ⟨PolMain.exists_normalization A,
      fun S => PolMain.main_ineq B A S k hk⟩⟩⟩
