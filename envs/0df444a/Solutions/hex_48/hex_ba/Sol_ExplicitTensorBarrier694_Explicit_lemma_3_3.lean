-- Prove2me | solution 1 for ExplicitTensorBarrier694.Explicit.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:03:54.746975+00:00
-- url     : https://prove2.me/submissions/9f2c40af-8390-4c50-a1ca-c18ee98da8ba

import Mathlib
import Definitions.hex_c6.hex_62.Def_ExplicitTensorBarrier694_Explicit_PolynomialFamily
import Theorems.hex_90.hex_f2.Thm_ExplicitTensorBarrier694_Explicit_lemma_3_1

open Polynomial ExplicitTensorBarrier694.Explicit

namespace L33Aux


/-- If the evaluation of a square polynomial matrix at `a` has an `r`-dimensional kernel,
then `(X - a)^r` divides its determinant. -/
theorem pow_dvd_det_of_ker {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ[X]) (a : ℂ) :
    (X - C a) ^ Module.finrank ℂ (LinearMap.ker ((M.map (eval a)).mulVecLin)) ∣ M.det := by
  classical
  set A : Matrix n n ℂ := M.map (eval a) with hA
  set K := LinearMap.ker A.mulVecLin
  obtain ⟨K', hK⟩ := Submodule.exists_isCompl K
  set r := Module.finrank ℂ K
  let bK := Module.finBasis ℂ K
  let bK' := Module.finBasis ℂ K'
  let B : Module.Basis (Fin r ⊕ Fin (Module.finrank ℂ K')) ℂ (n → ℂ) :=
    (bK.prod bK').map (Submodule.prodEquivOfIsCompl K K' hK)
  have hB : ∀ i, B (Sum.inl i) = (bK i : n → ℂ) := by
    intro i
    simp only [B, Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply, Sum.elim_inl, LinearMap.coe_inl, Function.comp_apply]; simp
  have hcard : Fintype.card (Fin r ⊕ Fin (Module.finrank ℂ K')) = Fintype.card n := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let e := Fintype.equivOfCardEq hcard
  let B' := B.reindex e
  let P : Matrix n n ℂ := (Pi.basisFun ℂ n).toMatrix B'
  have hP : IsUnit P.det := by
    have := (Pi.basisFun ℂ n).isUnit_det B'
    rwa [Module.Basis.det_apply] at this
  have hPij : ∀ i j, P i j = B (e.symm j) i := by
    intro i j
    simp [P, B', Module.Basis.toMatrix_apply]
  set MP := M * P.map C with hMP
  have hroot : ∀ i j, (e.symm j).isLeft → IsRoot (MP i j) a := by
    intro i j hj
    obtain ⟨k, hk⟩ : ∃ k, e.symm j = Sum.inl k := by
      cases h : e.symm j with
      | inl k => exact ⟨k, rfl⟩
      | inr k => rw [h] at hj; simp at hj
    have hmem : (bK k : n → ℂ) ∈ K := (bK k).2
    have h0 : A.mulVec (bK k : n → ℂ) = 0 := hmem
    have : eval a (MP i j) = (A * P) i j := by
      rw [hMP, hA]
      simp only [Matrix.mul_apply, Matrix.map_apply, eval_finsetSum, eval_mul, eval_C]
    rw [IsRoot.def, this, Matrix.mul_apply]
    have h1 := congrFun h0 i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hPij, hk, hB]
  let d : n → ℂ[X] := fun j => if (e.symm j).isLeft then X - C a else 1
  let Q : Matrix n n ℂ[X] := fun i j => if (e.symm j).isLeft then MP i j /ₘ (X - C a) else MP i j
  have hQ : MP = Q * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [Q, d]
    split_ifs with h
    · rw [mul_comm, mul_divByMonic_eq_iff_isRoot.mpr (hroot i j h)]
    · rw [mul_one]
  have hprod : ∏ j, d j = (X - C a) ^ r := by
    rw [← e.prod_comp]
    simp only [d, Equiv.symm_apply_apply, Fintype.prod_sum_type, Sum.isLeft_inl, Sum.isLeft_inr,
      if_true, Bool.false_eq_true, if_false, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hdet : M.det * C P.det = Q.det * (X - C a) ^ r := by
    have h1 : MP.det = M.det * C P.det := by
      rw [hMP, Matrix.det_mul]
      congr 1
      exact (RingHom.map_det C P).symm
    rw [← h1, hQ, Matrix.det_mul, Matrix.det_diagonal, hprod]
  have hu : IsUnit (C P.det : ℂ[X]) := Polynomial.isUnit_C.mpr hP
  rw [← hu.dvd_mul_right, hdet]
  exact dvd_mul_left _ _

/-- Kernel dimension is bounded by the root multiplicity of the determinant. -/
theorem finrank_ker_le_rootMultiplicity {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ[X]) (hM : M.det ≠ 0) (a : ℂ) :
    Module.finrank ℂ (LinearMap.ker ((M.map (eval a)).mulVecLin)) ≤ rootMultiplicity a M.det :=
  (le_rootMultiplicity_iff hM).mpr (pow_dvd_det_of_ker M a)

/-- Sum of root multiplicities at distinct points is at most the degree. -/
theorem sum_rootMultiplicity_le {L : ℕ} (p : ℂ[X]) (hp : p ≠ 0) (t : Fin L → ℂ)
    (ht : Function.Injective t) : ∑ j, rootMultiplicity (t j) p ≤ p.natDegree := by
  classical
  have h1 : ∑ j, rootMultiplicity (t j) p = ∑ x ∈ Finset.univ.image t, p.roots.count x := by
    rw [Finset.sum_image (fun x _ y _ h => ht h)]
    simp [count_roots]
  rw [h1]
  refine le_trans ?_ (card_roots' p)
  calc ∑ x ∈ Finset.univ.image t, p.roots.count x
      = ∑ x ∈ Finset.univ.image t, Multiset.count x (p.roots.filter (· ∈ Finset.univ.image t)) := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [Multiset.count_filter_of_pos hx]
    _ ≤ ∑ x ∈ (p.roots.filter (· ∈ Finset.univ.image t)).toFinset,
          Multiset.count x (p.roots.filter (· ∈ Finset.univ.image t)) := by
        rw [← Finset.sum_filter_ne_zero]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          simp only [Finset.mem_filter] at hx
          rw [Multiset.mem_toFinset]
          exact Multiset.count_ne_zero.mp hx.2
        · intros; exact Nat.zero_le _
    _ = Multiset.card (p.roots.filter (· ∈ Finset.univ.image t)) := Multiset.toFinset_sum_count_eq _
    _ ≤ Multiset.card p.roots := Multiset.card_le_card (Multiset.filter_le _ _)

/-- Degree of a determinant. -/
theorem natDegree_det_le {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ[X]) (D : ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ Fintype.card n * D := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def]
  refine (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : n, D := Finset.sum_le_sum (fun i _ => hM _ _)
    _ = Fintype.card n * D := by simp



lemma card_wedge (a p : ℕ) : Fintype.card (WedgeIndex a p) = a.choose p := by
  unfold WedgeIndex
  rw [Fintype.card_subtype]
  rw [show (Finset.univ.filter fun I : Finset (Fin a) => I.card = p) =
      Finset.powersetCard p Finset.univ by
    ext I; simp [Finset.mem_powersetCard]]
  simp [Finset.card_powersetCard]

/-- Koszul matrix of a polynomial tensor. -/
noncomputable def koszulX {a b c : ℕ} (p : ℕ) (T : Fin a → Fin b → Fin c → ℂ[X]) :
    Matrix (WedgeIndex a (p + 1) × Fin c) (WedgeIndex a p × Fin b) ℂ[X] := by
  classical
  exact fun row col => ∑ l : Fin a,
    if l ∉ col.1.val ∧ insert l col.1.val = row.1.val then
      C ((-1 : ℂ) ^ (col.1.val.filter (fun i => i < l)).card) * T l col.2 row.2
    else 0

lemma koszulX_map_eval {a b c : ℕ} (p : ℕ) (T : Fin a → Fin b → Fin c → ℂ[X]) (x : ℂ) :
    (koszulX p T).map (eval x) = koszul p (fun l u v => eval x (T l u v)) := by
  ext row col
  simp only [Matrix.map_apply, koszulX, koszul, eval_finsetSum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  split_ifs <;> simp

lemma natDegree_koszulX_le {a b c : ℕ} (p : ℕ) (T : Fin a → Fin b → Fin c → ℂ[X]) (D : ℕ)
    (hT : ∀ l u v, (T l u v).natDegree ≤ D) (row col) :
    (koszulX p T row col).natDegree ≤ D := by
  simp only [koszulX]
  apply natDegree_sum_le_of_forall_le
  intro l _
  split_ifs
  · exact (natDegree_C_mul_le _ _).trans (hT _ _ _)
  · simp

/-- Diagonal scaling of the first factor does not affect injectivity of a Koszul matrix. -/
lemma koszul_inj_of_scale {a b c : ℕ} (p : ℕ) (g : Fin a → ℂ) (hg : ∀ l, g l ≠ 0)
    (T : Tensor a b c)
    (h : Function.Injective (koszul p (fun l u v => g l * T l u v)).mulVec) :
    Function.Injective (koszul p T).mulVec := by
  classical
  have key : ∀ v, (koszul p T).mulVec v = 0 → v = 0 := by
    intro v hv
    let w : WedgeIndex a p × Fin b → ℂ := fun col => (∏ x ∈ col.1.val, g x) * v col
    have hw : (koszul p (fun l u v => g l * T l u v)).mulVec w = 0 := by
      funext row
      have hr := congrFun hv row
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr ⊢
      calc ∑ col, koszul p (fun l u v => g l * T l u v) row col * w col
          = (∏ x ∈ row.1.val, g x) * ∑ col, koszul p T row col * v col := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun col _ => ?_)
            simp only [koszul, w, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun l _ => ?_)
            split_ifs with hc
            · obtain ⟨hl, hins⟩ := hc
              rw [← hins, Finset.prod_insert hl]
              ring
            · simp
        _ = 0 := by rw [hr, mul_zero]
    have hw0 : w = 0 := h (hw.trans (Matrix.mulVec_zero _).symm)
    funext col
    have h1 := congrFun hw0 col
    simp only [w, Pi.zero_apply, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 (Finset.prod_ne_zero_iff.mpr (fun x _ => hg x))
    · exact h1
  intro v w hvw
  have := key (v - w) (by rw [Matrix.mulVec_sub, hvw, sub_self])
  exact sub_eq_zero.mp this


lemma ker_submatrix {m m' k : Type} [Fintype k] (K : Matrix m k ℂ) (σ : m' ≃ m) :
    LinearMap.ker ((K.submatrix σ id).mulVecLin) = LinearMap.ker K.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h
    funext r
    have := congrFun h (σ.symm r)
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix] using this
  · intro h
    funext r
    have := congrFun h (σ r)
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix] using this

lemma inj_iff_ker {m k : Type} [Fintype k] (K : Matrix m k ℂ) :
    Function.Injective K.mulVec ↔ LinearMap.ker K.mulVecLin = ⊥ := by
  rw [LinearMap.ker_eq_bot]; rfl

lemma det_ne_zero_of_inj {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (h : Function.Injective A.mulVec) : A.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp h)).ne_zero

lemma inj_of_det_ne_zero {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (h : A.det ≠ 0) : Function.Injective A.mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h))

lemma eval_det {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ[X]) (x : ℂ) :
    eval x M.det = (M.map (eval x)).det := by
  rw [← coe_evalRingHom, RingHom.map_det]; rfl

theorem main (e : ℕ) (he : 2 ≤ e) (f : Fin (2 * e - 1) → Polynomial ℂ) (hf : PolynomialData e f)
    (L : ℕ) (t : Fin L → ℂ) (ht : Function.Injective t) :
    (∑ j : Fin L, polynomialNullity f (t j)) ≤
      e * Nat.choose (2 * e - 1) (e - 1) * (e ^ 2 - 1) := by
  classical
  have hcard : Fintype.card (WedgeIndex (2 * e - 1) (e - 1) × Fin e) =
      Fintype.card (WedgeIndex (2 * e - 1) (e - 1 + 1) × Fin e) := by
    simp only [Fintype.card_prod, card_wedge, Fintype.card_fin]
    rw [Nat.choose_symm_of_eq_add (by omega : 2 * e - 1 = (e - 1) + (e - 1 + 1))]
  let σ := Fintype.equivOfCardEq hcard
  let d : Fin (2 * e - 1) → ℕ := fun l => (f l).natDegree
  -- the polynomial matrix M_f(X)
  let PT : Fin (2 * e - 1) → Fin e → Fin e → ℂ[X] :=
    fun l u v => (f l).comp (C ((2 : ℂ) ^ (u.val + v.val)) * X)
  let N := (koszulX (e - 1) PT).submatrix σ id
  have hNeval : ∀ x, N.map (eval x) = (polynomialKoszul f x).submatrix σ id := by
    intro x
    rw [show N.map (eval x) = ((koszulX (e - 1) PT).map (eval x)).submatrix σ id from rfl,
      koszulX_map_eval]
    unfold polynomialKoszul
    congr 2
    funext l u v
    simp [PT, polynomialTensor, eval_comp]
  -- the rescaled matrix, polynomial in x = 1/t
  let QT : Fin (2 * e - 1) → Fin e → Fin e → ℂ[X] := fun l u v =>
    ∑ k ∈ Finset.range (d l + 1), C ((f l).coeff k * ((2 : ℂ) ^ (u.val + v.val)) ^ k) * X ^ (d l - k)
  let NQ := (koszulX (e - 1) QT).submatrix σ id
  have hNQeval : ∀ x, NQ.map (eval x) =
      (koszul (e - 1) (fun l u v => eval x (QT l u v))).submatrix σ id := by
    intro x
    rw [show NQ.map (eval x) = ((koszulX (e - 1) QT).map (eval x)).submatrix σ id from rfl,
      koszulX_map_eval]
  let bv : Fin (2 * e - 1) → Fin e → ℂ := fun l u => (2 : ℂ) ^ (d l * u.val)
  have hgp : GeneralPosition bv := by
    intro I hI
    have hc : Fintype.card I = e := by simpa using hI
    let φ : Fin e ≃ I := (Fintype.equivFinOfCardEq hc).symm
    rw [← linearIndependent_equiv φ]
    have hv : Function.Injective (fun k : Fin e => (2 : ℂ) ^ (d (φ k).val)) := by
      intro k k' hkk
      have h1 : ((2 ^ d (φ k).val : ℕ) : ℂ) = ((2 ^ d (φ k').val : ℕ) : ℂ) := by
        push_cast; exact hkk
      have h2 := Nat.pow_right_injective (le_refl 2) (Nat.cast_injective h1)
      exact φ.injective (Subtype.val_injective (hf.2.1 h2))
    have := Matrix.linearIndependent_rows_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hv)
    have heq : ((fun l : I => bv l.val) ∘ φ) =
        fun i => Matrix.vandermonde (fun k => (2 : ℂ) ^ (d (φ k).val)) i := by
      funext k u
      simp [Matrix.vandermonde_apply, bv, pow_mul]
    rw [heq]
    exact this
  have h31 := lemma_3_1 e he (Pi.basisFun ℂ _) bv bv hgp hgp
  have hLeq : generalPositionTensor (Pi.basisFun ℂ _) bv bv = fun l u v => bv l u * bv l v := by
    funext l u v
    simp [generalPositionTensor, ExplicitTensorBarrier694.Explicit.pure, Finset.sum_apply,
      Pi.single_apply]
  have hQ0 : (fun l u v => eval 0 (QT l u v)) = fun l u v => bv l u * bv l v := by
    funext l u v
    simp only [QT, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [Finset.sum_eq_single (d l)]
    · have hm : (f l).coeff (d l) = 1 := (hf.1 l).coeff_natDegree
      simp only [hm, Nat.sub_self, pow_zero, mul_one, one_mul, bv]
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    · intro k hk hkd
      have : d l - k ≠ 0 := by simp at hk; omega
      simp [zero_pow this]
    · intro h; simp at h
  have hQx : ∀ x : ℂ, x ≠ 0 → (fun l u v => eval x (QT l u v)) =
      fun l u v => x ^ (d l) * polynomialTensor f x⁻¹ l u v := by
    intro x hx
    funext l u v
    simp only [QT, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, polynomialTensor]
    rw [eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' : k ≤ d l := by simp at hk; omega
    rw [show x ^ d l = x ^ (d l - k) * x ^ k by rw [← pow_add, Nat.sub_add_cancel hk']]
    rw [mul_pow, inv_pow]
    field_simp
  have hNQ0 : NQ.det ≠ 0 := by
    intro h0
    have hne : (NQ.map (eval 0)).det ≠ 0 := by
      rw [hNQeval, hQ0, ← hLeq]
      apply det_ne_zero_of_inj
      rw [inj_iff_ker, ker_submatrix, ← inj_iff_ker]
      exact h31.1
    apply hne
    rw [← eval_det, h0, eval_zero]
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (NQ.det.roots.toFinset ∪ {0})
  simp only [Finset.mem_union, Multiset.mem_toFinset, Finset.mem_singleton, not_or] at hx
  obtain ⟨hxr, hx0⟩ := hx
  have hxdet : (NQ.map (eval x)).det ≠ 0 := by
    rw [← eval_det]
    intro h
    exact hxr ((mem_roots hNQ0).mpr h)
  have hinjx : Function.Injective
      (koszul (e - 1) (fun l u v => x ^ (d l) * polynomialTensor f x⁻¹ l u v)).mulVec := by
    have := inj_of_det_ne_zero _ hxdet
    rw [hNQeval, inj_iff_ker, ker_submatrix, ← inj_iff_ker, hQx x hx0] at this
    exact this
  have hinj := koszul_inj_of_scale (e - 1) (fun l => x ^ (d l)) (fun l => pow_ne_zero _ hx0)
    (polynomialTensor f x⁻¹) hinjx
  have hN0 : N.det ≠ 0 := by
    intro h0
    have hne : (N.map (eval x⁻¹)).det ≠ 0 := by
      rw [hNeval]
      apply det_ne_zero_of_inj
      rw [inj_iff_ker, ker_submatrix, ← inj_iff_ker]
      exact hinj
    apply hne
    rw [← eval_det, h0, eval_zero]
  have hnull : ∀ j, polynomialNullity f (t j) ≤ rootMultiplicity (t j) N.det := by
    intro j
    have := finrank_ker_le_rootMultiplicity N hN0 (t j)
    rw [hNeval, ker_submatrix] at this
    exact this
  have hdeg : ∀ i j, (N i j).natDegree ≤ e ^ 2 - 1 := by
    intro i j
    apply natDegree_koszulX_le
    intro l u v
    have h1 : (C ((2 : ℂ) ^ (u.val + v.val)) * X).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans natDegree_X_le
    have h2 := hf.2.2 l
    calc (PT l u v).natDegree ≤ (f l).natDegree * (C ((2 : ℂ) ^ (u.val + v.val)) * X).natDegree :=
          natDegree_comp_le
      _ ≤ (f l).natDegree * 1 := Nat.mul_le_mul_left _ h1
      _ ≤ e ^ 2 - 1 := by omega
  calc (∑ j : Fin L, polynomialNullity f (t j))
      ≤ ∑ j, rootMultiplicity (t j) N.det := Finset.sum_le_sum (fun j _ => hnull j)
    _ ≤ N.det.natDegree := sum_rootMultiplicity_le _ hN0 t ht
    _ ≤ Fintype.card (WedgeIndex (2 * e - 1) (e - 1) × Fin e) * (e ^ 2 - 1) :=
        natDegree_det_le N _ hdeg
    _ = e * Nat.choose (2 * e - 1) (e - 1) * (e ^ 2 - 1) := by
        simp only [Fintype.card_prod, card_wedge, Fintype.card_fin]
        ring

end L33Aux

theorem solution (e : ℕ) (he : 2 ≤ e)
    (f : Fin (2 * e - 1) → Polynomial ℂ) (hf : PolynomialData e f)
    (L : ℕ) (t : Fin L → ℂ) (ht : Function.Injective t) :
    (∑ j : Fin L, polynomialNullity f (t j)) ≤
      e * Nat.choose (2 * e - 1) (e - 1) * (e ^ 2 - 1) :=
  L33Aux.main e he f hf L t ht
