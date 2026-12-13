-- Prove2me | solution 1 for QAlgorithms.Papers.Haah19.qsp_product_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-13T01:29:08.963639+00:00
-- url     : https://prove2.me/submissions/432d828e-7e90-4439-aac2-86448c594aea

import Definitions.hex_4a.hex_c5.Def_QAlgorithms_Defs_LaurentQSP
import Definitions.hex_63.hex_28.Def_HaahQSP_Decomp_Setting
import Theorems.hex_5b.hex_f8.Thm_HaahQSP_Decomp_theorem_2
set_option autoImplicit false
open QAlgorithms
open scoped Matrix
private lemma isRankOneProjector_iff_isRankOneProj (P : HaahQSP.Decomp.Mat2) :
    IsRankOneProjector P ↔ HaahQSP.Decomp.IsRankOneProj P := by
  have hiff : P * P = P → (P.rank = 1 ↔ Matrix.trace P = 1) := fun hP =>
    ⟨fun hrank => by_contra fun htr => by
      have htr' : P 0 0 + P 1 1 - 1 ≠ 0 := by simpa [Matrix.trace, Fin.sum_univ_two, sub_ne_zero] using htr
      have hb : P 0 1 = 0 := (mul_eq_zero.mp (by have h := congr_fun (congr_fun hP 0) 1; simp only [Matrix.mul_apply, Fin.sum_univ_two] at h; linear_combination h)).resolve_right htr'
      have hc : P 1 0 = 0 := (mul_eq_zero.mp (by have h := congr_fun (congr_fun hP 1) 0; simp only [Matrix.mul_apply, Fin.sum_univ_two] at h; linear_combination h)).resolve_right htr'
      have ha : P 0 0 = 0 ∨ P 0 0 = 1 := by
        have h := congr_fun (congr_fun hP 0) 0; simp only [Matrix.mul_apply, Fin.sum_univ_two, hb, hc, mul_zero, add_zero] at h
        exact (mul_eq_zero.mp (by linear_combination h : P 0 0 * (P 0 0 - 1) = 0)).imp id fun h1 => by linear_combination h1
      have hd : P 1 1 = 0 ∨ P 1 1 = 1 := by
        have h := congr_fun (congr_fun hP 1) 1; simp only [Matrix.mul_apply, Fin.sum_univ_two, hb, hc, mul_zero, zero_add] at h
        exact (mul_eq_zero.mp (by linear_combination h : P 1 1 * (P 1 1 - 1) = 0)).imp id fun h1 => by linear_combination h1
      rcases ha with ha0 | ha1 <;> rcases hd with hd0 | hd1
      · have : P = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [*]
        simp [this] at hrank
      · exact htr (by simp [Matrix.trace, Fin.sum_univ_two, ha0, hd1])
      · exact htr (by simp [Matrix.trace, Fin.sum_univ_two, ha1, hd0])
      · have : P = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [*]
        rw [this, Matrix.rank_one, Fintype.card_fin] at hrank; omega,
    fun htr => by
      have hne0 : P.rank ≠ 0 := fun hr0 => by
        have hbot := (Submodule.finrank_eq_zero (R := ℂ) (M := Fin 2 → ℂ)).mp hr0
        have h0 : P = 0 := by ext i j; have hmem : P.mulVecLin (Pi.single j 1) = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ ⟨Pi.single j 1, rfl⟩); simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using congr_fun hmem i
        simp [h0] at htr
      have hne2 : P.rank ≠ 2 := fun hr2 => by
        have hinj := LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (hr2.trans (Module.finrank_fin_fun ℂ).symm)))
        have hv : ∀ j : Fin 2, P.mulVecLin ((1 - P).mulVec (Pi.single j 1)) = P.mulVecLin 0 := fun j => by rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hP, sub_self, Matrix.zero_mulVec, Matrix.mulVec_zero]
        have h1 : P = 1 := by ext i j; exact (sub_eq_zero.mp (by simpa [Matrix.mulVec_single] using congr_fun (hinj (hv j)) i)).symm
        simp [h1, Matrix.trace] at htr
      have := Matrix.rank_le_width P; omega⟩
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, (hiff h1).mp h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, (hiff h2).mpr h3⟩⟩

private lemma laurentMatEval_add (A B : LaurentPolynomial HaahQSP.Decomp.Mat2) (η : ℂ) :
    laurentMatEval (A + B) η = laurentMatEval A η + laurentMatEval B η :=
  Finsupp.sum_add_index' (fun _ => smul_zero _) (fun _ _ _ => smul_add _ _ _)
private lemma laurentMatEval_C_mul_T (M : HaahQSP.Decomp.Mat2) (k : ℤ) (η : ℂ) :
    laurentMatEval (LaurentPolynomial.C M * LaurentPolynomial.T k) η = (η ^ k) • M := by
  simp only [laurentMatEval, ← LaurentPolynomial.single_eq_C_mul_T]; exact Finsupp.sum_single_index (smul_zero _)
private lemma laurentMatEval_mul (A B : LaurentPolynomial HaahQSP.Decomp.Mat2) {η : ℂ} (hη : η ≠ 0) :
    laurentMatEval (A * B) η = laurentMatEval A η * laurentMatEval B η := by
  induction A using LaurentPolynomial.induction_on' with
  | add A₁ A₂ h₁ h₂ => simp only [add_mul, laurentMatEval_add, h₁, h₂]
  | C_mul_T i M => induction B using LaurentPolynomial.induction_on' with
    | add B₁ B₂ h₁ h₂ => simp only [mul_add, laurentMatEval_add, h₁, h₂]
    | C_mul_T j N =>
      have hmul : (LaurentPolynomial.C M * LaurentPolynomial.T i) * (LaurentPolynomial.C N * LaurentPolynomial.T j) =
          LaurentPolynomial.C (M * N) * LaurentPolynomial.T (i + j) := by
        rw [mul_assoc, ← mul_assoc (LaurentPolynomial.T i), LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add, ← mul_assoc, ← map_mul]
      rw [hmul, laurentMatEval_C_mul_T, laurentMatEval_C_mul_T, laurentMatEval_C_mul_T, zpow_add₀ hη, smul_mul_smul_comm, mul_smul]
private lemma laurentMatEval_prodPrim (n : ℕ) (P : Fin n → HaahQSP.Decomp.Mat2) {η : ℂ} (hη : η ≠ 0) :
    laurentMatEval (List.ofFn fun j => primitiveMatrix (P j)).prod η = HaahQSP.Decomp.prodPrim n P η := by
  have hlist : ∀ L : List (LaurentPolynomial HaahQSP.Decomp.Mat2),
      laurentMatEval L.prod η = (L.map fun x => laurentMatEval x η).prod := fun L => by
    induction L with
    | nil => rw [List.prod_nil, List.map_nil, List.prod_nil,
        show (1 : LaurentPolynomial HaahQSP.Decomp.Mat2) = LaurentPolynomial.C 1 * LaurentPolynomial.T 0 by simp, laurentMatEval_C_mul_T]; simp
    | cons x xs ih => simp [List.prod_cons, laurentMatEval_mul x xs.prod hη, ih]
  rw [hlist, List.map_ofFn]
  simp only [HaahQSP.Decomp.prodPrim, Function.comp_def, primitiveMatrix, laurentMatEval_add,
    laurentMatEval_C_mul_T, HaahQSP.Decomp.prim, zpow_one, zpow_neg_one]

private lemma laurentMatEval_eq_of_eq {A B : LaurentPolynomial HaahQSP.Decomp.Mat2}
    (hAB : ∀ t : ℂ, t ≠ 0 → laurentMatEval A t = laurentMatEval B t) : A = B := by
  refine sub_eq_zero.mp ?_; set H := A - B
  ext j r c; let s := H.coeff.support; let N : ℕ := s.sup Int.natAbs
  let p : Polynomial ℂ := ∑ k ∈ s, Polynomial.C ((H.coeff k) r c) * Polynomial.X ^ (k + N).toNat
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p <|
    (Set.infinite_range_of_injective (f := fun n : ℕ => (n : ℂ) + 1) fun a b hab =>
      by exact_mod_cast add_right_cancel hab).mono fun x hx => by
      rcases hx with ⟨m, rfl⟩
      have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hH : laurentMatEval H ((m : ℂ) + 1) = 0 := by have hadd := laurentMatEval_add H B ((m : ℂ) + 1); rw [show H + B = A from sub_add_cancel A B, hAB _ hm] at hadd; exact add_right_cancel (hadd.symm.trans (zero_add _).symm)
      have hsum : p.eval ((m : ℂ) + 1) = ((m : ℂ) + 1) ^ (N : ℤ) * (laurentMatEval H ((m : ℂ) + 1)) r c := by
        simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, laurentMatEval, Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkN : 0 ≤ k + (N : ℤ) := by have := Finset.le_sup (f := Int.natAbs) hk; dsimp only [N, s] at *; omega
        rw [← zpow_natCast ((m : ℂ) + 1), Int.toNat_of_nonneg hkN, zpow_add₀ hm]; ring
      change p.eval ((m : ℂ) + 1) = 0; rw [hsum, hH, Matrix.zero_apply, mul_zero]
  by_cases hj : j ∈ s
  · have hc := congr_arg (fun q : Polynomial ℂ => q.coeff (j + N).toNat) hp0
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single j] at hc
    · simpa using hc
    · intro k hk hkj; have hkN := Finset.le_sup (f := Int.natAbs) hk; have hjN := Finset.le_sup (f := Int.natAbs) hj
      dsimp only [N, s] at *; rw [if_neg (by omega)]
    · exact fun hjn => absurd hj hjn
  · simp [Finsupp.notMem_support_iff.mp hj]

private lemma laurentMatEval_eq_eval {n : ℕ} {F : LaurentPolynomial HaahQSP.Decomp.Mat2}
    (hF : ∀ j : ℤ, (n : ℤ) < |j| → F.coeff j = 0) (t : ℂ) :
    laurentMatEval F t = HaahQSP.Decomp.eval n F.coeff t :=
  Finset.sum_subset (fun j hj => by_contra fun hnot => Finsupp.mem_support_iff.mp hj <| hF j <|
    lt_abs.mpr (by simp only [Finset.mem_Icc, not_and, not_le] at hnot; omega))
    (fun j _ hj => by simp [Finsupp.notMem_support_iff.mp hj])

theorem solution :
    (∀ (n : ℕ) (P : Fin n → Matrix (Fin 2) (Fin 2) ℂ), (∀ j, IsRankOneProjector (P j)) →
      IsQSPClassE n (List.ofFn fun j => primitiveMatrix (P j)).prod) ∧
    (∀ (n : ℕ) (F : LaurentPolynomial (Matrix (Fin 2) (Fin 2) ℂ)), IsQSPClassE n F → HasQSPDegree n F →
      ∃! D : Matrix.specialUnitaryGroup (Fin 2) ℂ × (Fin n → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j, IsRankOneProjector (D.2 j)) ∧
          F = LaurentPolynomial.C (D.1 : Matrix (Fin 2) (Fin 2) ℂ) * (List.ofFn fun j => primitiveMatrix (D.2 j)).prod) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n) (F : LaurentPolynomial (Matrix (Fin 2) (Fin 2) ℂ)), IsQSPClassE n F → HasQSPDegree n F →
      ∀ (E0 : Matrix.specialUnitaryGroup (Fin 2) ℂ) (P : Fin n → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j, IsRankOneProjector (P j)) →
        F = LaurentPolynomial.C (E0 : Matrix (Fin 2) (Fin 2) ℂ) * (List.ofFn fun j => primitiveMatrix (P j)).prod →
        P ⟨n - 1, by omega⟩ =
          ((F.coeff (n : ℤ))ᴴ * F.coeff (n : ℤ)).trace⁻¹ • ((F.coeff (n : ℤ))ᴴ * F.coeff (n : ℤ))) := by
  have toESet : ∀ {n : ℕ} {F : LaurentPolynomial HaahQSP.Decomp.Mat2}, IsQSPClassE n F → HaahQSP.Decomp.ESet n F.coeff :=
    fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, fun η hη => laurentMatEval_eq_eval h1 η ▸ h2 η hη⟩, fun k hk => h3 _ (by simpa [add_comm] using hk)⟩
  have hC : ∀ (M : HaahQSP.Decomp.Mat2) (t : ℂ), laurentMatEval (LaurentPolynomial.C M) t = M := fun M t => by simpa using laurentMatEval_C_mul_T M 0 t
  refine ⟨fun n P hP => ?_, fun n F hE hdeg => ?_, fun n hn F hE hdeg E0 P hP hF => ?_⟩
  · obtain ⟨C, ⟨⟨hC1, hC2⟩, hC3⟩, hCeval⟩ := (HaahQSP.Decomp.theorem_2 n).1 P fun j => (isRankOneProjector_iff_isRankOneProj (P j)).mp (hP j)
    let G := (List.ofFn fun j => primitiveMatrix (P j)).prod
    let F : LaurentPolynomial HaahQSP.Decomp.Mat2 := ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), LaurentPolynomial.C (C j) * LaurentPolynomial.T j
    have hFcoeff : ∀ k : ℤ, F.coeff k = C k := fun k => by
      simp only [F, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply]
      by_cases hk : k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)
      · rw [Finset.sum_eq_single k (fun j _ hj => Finsupp.single_eq_of_ne' hj) (fun h => absurd hk h), Finsupp.single_eq_same]
      · rw [Finset.sum_eq_zero fun j hj => Finsupp.single_eq_of_ne' (by rintro rfl; exact hk hj)]; exact (hC1 k (lt_abs.mpr (by simp only [Finset.mem_Icc, not_and, not_le] at hk; omega))).symm
    have hGcoeff : ∀ k : ℤ, G.coeff k = C k := fun k => (laurentMatEval_eq_of_eq fun t ht => by
      have hFeval : laurentMatEval F t = HaahQSP.Decomp.eval n C t := by rw [laurentMatEval_eq_eval (fun j hj => (hFcoeff j).symm ▸ hC1 j hj) t]; simp only [HaahQSP.Decomp.eval, hFcoeff]
      calc laurentMatEval G t = HaahQSP.Decomp.prodPrim n P t := laurentMatEval_prodPrim n P ht
        _ = HaahQSP.Decomp.eval n C t := (hCeval t ht).symm
        _ = laurentMatEval F t := hFeval.symm) ▸ hFcoeff k
    refine ⟨⟨fun j hj => (hGcoeff j).symm ▸ hC1 j hj, fun η hη => ?_⟩, fun j hj => ?_⟩
    · have hne : η ≠ 0 := by intro h0; simp [h0] at hη
      rw [laurentMatEval_prodPrim n P hne, ← hCeval η hne]; exact hC2 η hη
    · rw [hGcoeff j]; convert hC3 (j + n) hj using 2; ring
  · obtain ⟨E, ⟨hE1, hE2, hEeval⟩, hEuniq⟩ := (HaahQSP.Decomp.theorem_2 n).2.1 F.coeff (toESet hE) hdeg
    refine ⟨(⟨E.1, hE1⟩, E.2), ⟨fun j => (isRankOneProjector_iff_isRankOneProj _).mpr (hE2 j), laurentMatEval_eq_of_eq fun t ht => by rw [laurentMatEval_mul _ _ ht, hC, laurentMatEval_eq_eval hE.1.1 t, hEeval t ht, laurentMatEval_prodPrim n E.2 ht]⟩, ?_⟩
    rintro ⟨⟨E0, hE0su⟩, P⟩ ⟨hP, hF⟩
    have hpair := hEuniq (E0, P) ⟨hE0su, fun j => (isRankOneProjector_iff_isRankOneProj _).mp (hP j), fun t ht => by rw [← laurentMatEval_eq_eval hE.1.1 t, hF, laurentMatEval_mul _ _ ht, hC, laurentMatEval_prodPrim n P ht]⟩
    have h1 : E0 = E.1 := congr_arg Prod.fst hpair; have h2 : P = E.2 := congr_arg Prod.snd hpair
    exact Prod.ext (Subtype.ext h1) h2
  · exact (HaahQSP.Decomp.theorem_2 n).2.2 hn F.coeff E0.1 P (toESet hE) hdeg E0.2 (fun j => (isRankOneProjector_iff_isRankOneProj _).mp (hP j))
      (fun t ht => by rw [← laurentMatEval_eq_eval hE.1.1 t, hF, laurentMatEval_mul _ _ ht, hC, laurentMatEval_prodPrim n P ht])
