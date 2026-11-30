-- Prove2me | solution 1 for CommutativeRankNC.Approximation.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:51:03.283209+00:00
-- url     : https://prove2.me/submissions/6b1a4273-d8a1-433e-8a88-853400be9bb0

import Mathlib
import Definitions.hex_d4.hex_6e.Def_CommutativeRankNC_Approximation_Schur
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
open CommutativeRankNC.Approximation in
theorem solution {n m : ℕ} (B : Fin m → QMatrix n) (A : QMatrix n)
    (hA : A ∈ matrixSpace B) (S : Normalization A) (k : ℕ) (hk : 0 < k) :
    polynomialMatrixRank (homogenizedJ S B k) ≤
      polynomialMatrixRank (polarizedJ S B k) := by
  unfold polynomialMatrixRank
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
