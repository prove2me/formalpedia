-- Prove2me | solution 1 for OptLindbladSim.proposition_A_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:15:43.563178+00:00
-- url     : https://prove2.me/submissions/f98f69de-5973-4dcf-a10d-80257e86660d

import Definitions.hex_49.hex_aa.Def_OptLindbladSim_PrivateBlock
import Definitions.hex_0d.hex_bb.Def_OptLindbladSim_GlobalTransducer
import Definitions.hex_16.hex_a4.Def_OptLindbladSim_Polynomials
import Theorems.hex_66.hex_73.Thm_OptLindbladSim_lemma_3_1

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
open scoped Matrix ComplexConjugate ComplexOrder

open OptLindbladSim
open LindbladQueryOptimal.Simulation
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace A1Aux

section Norms

lemma spectral_eq' {a b : Type} [Fintype a] [Fintype b] [DecidableEq b] (A : Matrix a b ℂ) :
    spectral A = ‖A‖ := by
  unfold spectral
  congr

lemma norm_one_le' {n : Type} [Fintype n] [DecidableEq n] : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by simp

lemma isometry_norm_le' {a b : Type} [Fintype a] [Fintype b] [DecidableEq b]
    (X : Matrix a b ℂ) (h : Xᴴ * X = 1) : ‖X‖ ≤ 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self X
  rw [h] at h1
  have h2 := norm_one_le' (n := b)
  nlinarith [norm_nonneg X]

/-- 0/1 matrix of a function. -/
def fmat {Y T : Type} [DecidableEq Y] (f : T → Y) : Matrix Y T ℂ :=
  fun y t => if y = f t then 1 else 0

lemma fmat_isometry {Y T : Type} [Fintype Y] [DecidableEq Y] [DecidableEq T] (f : T → Y)
    (hf : Function.Injective f) : (fmat f)ᴴ * fmat f = 1 := by
  ext t u
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fmat, Matrix.one_apply]
  rw [Finset.sum_eq_single (f u)]
  · by_cases h : t = u
    · subst h; simp
    · simp [hf.ne h, Ne.symm (hf.ne h), h]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma blk_eq {P K A B : Type} [Fintype P] [Fintype K] [DecidableEq P] [DecidableEq K]
    (S : Matrix (P ⊕ K) (P ⊕ K) ℂ) (f : A → P ⊕ K) (g : B → P ⊕ K) :
    (fmat f)ᴴ * S * fmat g = fun a b => S (f a) (g b) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fmat]
  rw [Finset.sum_eq_single (g b)]
  · rw [Finset.sum_eq_single (f a)]
    · simp
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma unitary_norm_le {n : Type} [Fintype n] [DecidableEq n] (S : Matrix n n ℂ)
    (hS : LindbladQueryOptimal.Simulation.unitary S) : ‖S‖ ≤ 1 :=
  isometry_norm_le' S hS.1

lemma blk11_norm_le {P K : Type} [Fintype P] [Fintype K] [DecidableEq P] [DecidableEq K]
    (S : Matrix (P ⊕ K) (P ⊕ K) ℂ) (hS : LindbladQueryOptimal.Simulation.unitary S) :
    ‖blk11 S‖ ≤ 1 := by
  have h : blk11 S = (fmat (Sum.inr : K → P ⊕ K))ᴴ * S * fmat (Sum.inr : K → P ⊕ K) := by
    rw [blk_eq]; ext a b; rfl
  rw [h]
  have h1 : ‖(fmat (Sum.inr : K → P ⊕ K))ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact isometry_norm_le' _ (fmat_isometry _ Sum.inr_injective)
  have h2 : ‖fmat (Sum.inr : K → P ⊕ K)‖ ≤ 1 :=
    isometry_norm_le' _ (fmat_isometry _ Sum.inr_injective)
  have h3 := unitary_norm_le S hS
  calc ‖(fmat (Sum.inr : K → P ⊕ K))ᴴ * S * fmat (Sum.inr : K → P ⊕ K)‖
      ≤ ‖(fmat (Sum.inr : K → P ⊕ K))ᴴ * S‖ * ‖fmat (Sum.inr : K → P ⊕ K)‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(fmat (Sum.inr : K → P ⊕ K))ᴴ‖ * ‖S‖) * ‖fmat (Sum.inr : K → P ⊕ K)‖ := by
        gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * 1) * 1 := by
        gcongr
    _ = 1 := by norm_num

lemma dot_self_re {n : Type} [Fintype n] (v : n → ℂ) : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

lemma psd_norm_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq m]
    (A : Matrix m n ℂ) (τ : ℝ) (hτ : 0 ≤ τ)
    (h : ((τ : ℂ) • (1 : Matrix n n ℂ) - Aᴴ * A).PosSemidef) : ‖A‖ ≤ Real.sqrt τ := by
  have hdot : ∀ v : n → ℂ, (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)).re ≤ τ * (star v ⬝ᵥ v).re := by
    intro v
    have h1 := h.dotProduct_mulVec_nonneg v
    have h2 : star v ⬝ᵥ (((τ : ℂ) • (1 : Matrix n n ℂ) - Aᴴ * A) *ᵥ v) =
        (τ : ℂ) * (star v ⬝ᵥ v) - star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.star_mulVec,
        Matrix.dotProduct_mulVec]
    rw [h2] at h1
    have h3 := (Complex.nonneg_iff.mp h1).1
    simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h3
    linarith
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg τ)
  intro x
  have hx : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) x‖ ^ 2 ≤
      (Real.sqrt τ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hτ, EuclideanSpace.norm_sq_eq]
    have := hdot (WithLp.ofLp x)
    rw [dot_self_re, dot_self_re] at this
    simpa using this
  have h0 : 0 ≤ Real.sqrt τ * ‖x‖ := mul_nonneg (Real.sqrt_nonneg τ) (norm_nonneg x)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).mp hx

end Norms


variable {AH AB ι : Type} [Fintype AH] [Fintype AB] [Fintype ι]
  [DecidableEq AH] [DecidableEq AB] [DecidableEq ι] {J m : ℕ}

/-- The basis vector of `H_{j+1} ⊕ K_j` with prefix `π` and local index `ℓ`. -/
def emb (j : Fin J) (π : Str J m) (hπ : ∀ r : Fin J, j ≤ r → π r = 0) :
    Loc AH AB ι m → Glob J m AH AB ι
  | .inl (e, x) => .inl (Function.update π j e, x)
  | .inr p => .inr ⟨j, ⟨π, hπ⟩, p⟩

lemma inBlock_emb (j : Fin J) (π : Str J m) (hπ : ∀ r : Fin J, j ≤ r → π r = 0)
    (ℓ : Loc AH AB ι m) : inBlock j (emb j π hπ ℓ) = true := by
  rcases ℓ with ⟨e, x⟩ | p
  · simp only [emb, inBlock, decide_eq_true_eq]
    intro r hr
    rw [Function.update_of_ne (ne_of_gt hr)]
    exact hπ r hr.le
  · simp [emb, inBlock]

lemma pre_emb (j : Fin J) (π : Str J m) (hπ : ∀ r : Fin J, j ≤ r → π r = 0)
    (ℓ : Loc AH AB ι m) : pre j (emb j π hπ ℓ) = π := by
  rcases ℓ with ⟨e, x⟩ | p
  · funext r
    simp only [emb, pre]
    split_ifs with h
    · rw [Function.update_of_ne (ne_of_lt h)]
    · exact (hπ r (not_lt.mp h)).symm
  · rfl

lemma loc_emb (j : Fin J) (π : Str J m) (hπ : ∀ r : Fin J, j ≤ r → π r = 0)
    (ℓ : Loc AH AB ι m) : loc j (emb j π hπ ℓ) = ℓ := by
  rcases ℓ with ⟨e, x⟩ | p
  · simp [emb, loc]
  · rfl

lemma pre_van (j : Fin J) (o : Glob J m AH AB ι) (h : inBlock j o = true) :
    ∀ r : Fin J, j ≤ r → pre j o r = 0 := by
  rcases o with ⟨w, x⟩ | ⟨k, w, p⟩
  · intro r hr
    simp [pre, not_lt.mpr hr]
  · simp only [inBlock, decide_eq_true_eq] at h
    subst h
    exact w.2

lemma emb_pre_loc (j : Fin J) (o : Glob J m AH AB ι) (h : inBlock j o = true) :
    emb j (pre j o) (pre_van j o h) (loc j o) = o := by
  rcases o with ⟨w, x⟩ | ⟨k, w, p⟩
  · simp only [inBlock, decide_eq_true_eq] at h
    simp only [emb, loc, pre]
    congr 1
    congr 1
    funext r
    by_cases hr : r = j
    · subst hr; simp
    · rw [Function.update_of_ne hr]
      split_ifs with h2
      · rfl
      · exact (h r (lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hr))).symm
  · simp only [inBlock, decide_eq_true_eq] at h
    subst h
    rfl

/-- Summing over a fibre of `(pre, loc)` on the block `H_{j+1} ⊕ K_j`. -/
lemma fiber_sum (j : Fin J) (π : Str J m) (hπ : ∀ r : Fin J, j ≤ r → π r = 0)
    (f : Glob J m AH AB ι → ℂ) :
    ∑ o, (if inBlock j o = true ∧ pre j o = π then f o else 0) =
      ∑ ℓ : Loc AH AB ι m, f (emb j π hπ ℓ) := by
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (loc j) (emb j π hπ)
  · intro a _; exact Finset.mem_univ _
  · intro ℓ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨inBlock_emb j π hπ ℓ, pre_emb j π hπ ℓ⟩
  · intro o ho
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
    obtain ⟨h1, h2⟩ := ho
    have := emb_pre_loc j o h1
    subst h2
    exact this
  · intro ℓ _
    exact loc_emb j π hπ ℓ
  · intro o ho
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
    obtain ⟨h1, h2⟩ := ho
    have := emb_pre_loc j o h1
    subst h2
    rw [this]

lemma eq_of_pre_loc (j : Fin J) (o i : Glob J m AH AB ι) (ho : inBlock j o = true)
    (hi : inBlock j i = true) (hp : pre j o = pre j i) (hl : loc j o = loc j i) : o = i := by
  rw [← emb_pre_loc j o ho, ← emb_pre_loc j i hi]
  have : ∀ (π π' : Str J m) (h : ∀ r : Fin J, j ≤ r → π r = 0)
      (h' : ∀ r : Fin J, j ≤ r → π' r = 0) (ℓ : Loc AH AB ι m), π = π' →
      emb j π h ℓ = emb j π' h' ℓ := by
    intro π π' h h' ℓ e; subst e; rfl
  rw [hl]
  exact this _ _ _ _ _ hp

lemma Gj_mul_apply_in {n : Type} (G : Op (Loc AH AB ι m)) (j : Fin J)
    (T : Matrix (Glob J m AH AB ι) n ℂ) (o : Glob J m AH AB ι) (y : n) (h : inBlock j o = true) :
    (Gj G j * T) o y = ∑ ℓ, G (loc j o) ℓ * T (emb j (pre j o) (pre_van j o h) ℓ) y := by
  rw [Matrix.mul_apply]
  have key : ∀ i, Gj G j o i * T i y =
      if inBlock j i = true ∧ pre j i = pre j o then G (loc j o) (loc j i) * T i y else 0 := by
    intro i
    simp only [Gj, Matrix.of_apply]
    by_cases hi : inBlock j i = true
    · rw [if_pos hi]
      by_cases hp : pre j i = pre j o
      · rw [if_pos ⟨h, hp.symm⟩, if_pos ⟨hi, hp⟩]
      · rw [if_neg (fun hh => hp hh.2.symm), if_neg (fun hh => hp hh.2), zero_mul]
    · have hne : o ≠ i := fun e => hi (e ▸ h)
      rw [if_neg hi, if_neg hne, if_neg (fun hh => hi hh.1), zero_mul]
  simp_rw [key]
  rw [fiber_sum j (pre j o) (pre_van j o h) (fun i => G (loc j o) (loc j i) * T i y)]
  simp only [loc_emb]

lemma Gj_mul_apply_out {n : Type} (G : Op (Loc AH AB ι m)) (j : Fin J)
    (T : Matrix (Glob J m AH AB ι) n ℂ) (o : Glob J m AH AB ι) (y : n) (h : inBlock j o = false) :
    (Gj G j * T) o y = T o y := by
  rw [Matrix.mul_apply]
  have key : ∀ i, Gj G j o i * T i y = if o = i then T i y else 0 := by
    intro i
    simp only [Gj, Matrix.of_apply]
    by_cases hi : inBlock j i = true
    · have hne : o ≠ i := fun e => by rw [e, hi] at h; exact Bool.noConfusion h
      rw [if_pos hi, if_neg (fun hh => by rw [hh.1] at h; exact Bool.noConfusion h), if_neg hne,
        zero_mul]
    · rw [if_neg hi]
      split_ifs <;> simp
  simp_rw [key]
  simp

lemma Gj_conjTranspose (G : Op (Loc AH AB ι m)) (j : Fin J) :
    (Gj G j)ᴴ = Gj Gᴴ j := by
  ext o i
  simp only [Matrix.conjTranspose_apply, Gj, Matrix.of_apply]
  by_cases ho : inBlock j o = true <;> by_cases hi : inBlock j i = true
  · rw [if_pos ho, if_pos hi]
    by_cases hp : pre j o = pre j i
    · rw [if_pos ⟨hi, hp.symm⟩, if_pos ⟨ho, hp⟩]
    · rw [if_neg (fun hh => hp hh.2.symm), if_neg (fun hh => hp hh.2), star_zero]
  · rw [if_pos ho, if_neg hi, if_neg (fun hh => hi hh.1), star_zero]
    have hne : o ≠ i := fun e => hi (e ▸ ho)
    rw [if_neg hne]
  · have hne : i ≠ o := fun e => ho (e ▸ hi)
    simp [ho, hi, hne]
  · rw [if_neg ho, if_neg hi]
    by_cases e : o = i
    · subst e; simp
    · rw [if_neg (Ne.symm e), if_neg e, star_zero]

lemma Gj_one (j : Fin J) : Gj (1 : Op (Loc AH AB ι m)) j = (1 : Op (Glob J m AH AB ι)) := by
  ext o i
  simp only [Gj, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : inBlock j i = true
  · rw [if_pos hi]
    by_cases e : o = i
    · subst e
      simp [hi]
    · rw [if_neg e]
      split_ifs with h1 h2
      · exact absurd (eq_of_pre_loc j o i h1.1 hi h1.2 h2) e
      · rfl
      · rfl
  · rw [if_neg hi]

lemma Gj_mul (A B : Op (Loc AH AB ι m)) (j : Fin J) :
    Gj A j * Gj B j = Gj (A * B) j := by
  ext o i
  by_cases ho : inBlock j o = true
  · rw [Gj_mul_apply_in A j (Gj B j) o i ho]
    simp only [Gj, Matrix.of_apply, inBlock_emb, pre_emb, loc_emb, if_true, true_and]
    by_cases hi : inBlock j i = true
    · simp only [hi, if_true]
      by_cases hp : pre j o = pre j i
      · simp only [hp, if_true, ho, true_and]
        rfl
      · simp only [hp, if_false, mul_zero, Finset.sum_const_zero, ho, false_and]
        simp
    · simp only [hi, if_false, Bool.false_eq_true]
      rw [if_neg (show ¬ o = i from fun e => hi (e ▸ ho))]
      apply Finset.sum_eq_zero
      intro ℓ _
      rw [if_neg, mul_zero]
      intro e
      apply hi
      rw [← e]
      exact inBlock_emb j _ _ ℓ
  · have ho' : inBlock j o = false := by simpa using ho
    rw [Gj_mul_apply_out A j (Gj B j) o i ho']
    simp only [Gj, Matrix.of_apply, ho, false_and, if_false]
    simp

lemma Gj_unitary (G : Op (Loc AH AB ι m)) (hG : unitary G) (j : Fin J) :
    unitary (Gj G j) := by
  refine ⟨?_, ?_⟩
  · rw [Gj_conjTranspose, Gj_mul, hG.1, Gj_one]
  · rw [Gj_conjTranspose, Gj_mul, hG.2, Gj_one]

/-! ### The query `Q` -/

lemma Qmat_mul_apply_inl {n : Type} (Ωf : Fin J → Op (Priv AH AB ι m))
    (T : Matrix (Glob J m AH AB ι) n ℂ) (a : Pub J m ι) (y : n) :
    (Qmat Ωf * T) (.inl a) y = T (.inl a) y := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [Qmat]

lemma Qmat_mul_apply_inr {n : Type} (Ωf : Fin J → Op (Priv AH AB ι m))
    (T : Matrix (Glob J m AH AB ι) n ℂ) (k : Fin J) (w : {w : Str J m // ∀ r : Fin J, k ≤ r → w r = 0})
    (p : Priv AH AB ι m) (y : n) :
    (Qmat Ωf * T) (.inr ⟨k, w, p⟩) y = ∑ p', Ωf k p p' * T (.inr ⟨k, w, p'⟩) y := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Qmat, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_sigma, Finset.sum_eq_single k]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
    · simp
    · intro w' _ hw'
      apply Finset.sum_eq_zero
      intro p' _
      rw [if_neg, zero_mul]
      rintro ⟨-, h⟩
      exact hw' (Subtype.ext h.symm)
    · simp
  · intro k' _ hk'
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg, zero_mul]
    rintro ⟨h, -⟩
    exact hk' h.symm
  · simp

lemma Qmat_conjTranspose (Ωf : Fin J → Op (Priv AH AB ι m)) :
    (Qmat Ωf)ᴴ = Qmat (fun k => (Ωf k)ᴴ) := by
  ext o i
  rcases o with a | ⟨k, w, p⟩ <;> rcases i with b | ⟨k', w', p'⟩
  · simp only [Matrix.conjTranspose_apply, Qmat, Matrix.of_apply]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  · simp [Matrix.conjTranspose_apply, Qmat]
  · simp [Matrix.conjTranspose_apply, Qmat]
  · simp only [Matrix.conjTranspose_apply, Qmat, Matrix.of_apply]
    by_cases h : k = k' ∧ w.1 = w'.1
    · obtain ⟨rfl, h2⟩ := h
      rw [if_pos ⟨rfl, h2.symm⟩, if_pos ⟨rfl, h2⟩]
    · rw [if_neg (fun hh => h ⟨hh.1.symm, hh.2.symm⟩), if_neg h, star_zero]

lemma Qmat_unitary (Ωf : Fin J → Op (Priv AH AB ι m)) (hΩ : ∀ k, unitary (Ωf k)) :
    unitary (Qmat (J := J) (AH := AH) (AB := AB) (ι := ι) (m := m) Ωf) := by
  have h1 : (Qmat (J := J) (AH := AH) (AB := AB) (ι := ι) (m := m) Ωf)ᴴ * Qmat Ωf = 1 := by
    rw [Qmat_conjTranspose]
    ext o i
    rcases o with a | ⟨k, w, p⟩
    · rw [Qmat_mul_apply_inl]
      rcases i with b | ⟨k', w', p'⟩
      · simp only [Qmat, Matrix.of_apply, Matrix.one_apply, Sum.inl.injEq]
      · simp [Qmat, Matrix.one_apply]
    · rw [Qmat_mul_apply_inr]
      rcases i with b | ⟨k', w', p''⟩
      · simp [Qmat, Matrix.one_apply]
      · simp only [Qmat, Matrix.of_apply]
        by_cases h : k = k' ∧ w.1 = w'.1
        · obtain ⟨rfl, h2⟩ := h
          have hw : w = w' := Subtype.ext h2
          subst hw
          simp only [true_and, if_true]
          have := congrFun (congrFun (hΩ k).1 p) p''
          rw [Matrix.mul_apply] at this
          rw [this, Matrix.one_apply, Matrix.one_apply]
          by_cases hp : p = p''
          · subst hp; simp
          · rw [if_neg hp, if_neg]
            intro hh
            simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at hh
            exact hp hh
        · simp only [if_neg h, mul_zero, Finset.sum_const_zero]
          rw [Matrix.one_apply, if_neg]
          intro hh
          simp only [Sum.inr.injEq, Sigma.mk.injEq] at hh
          obtain ⟨hk, hrest⟩ := hh
          subst hk
          simp only [heq_eq_eq, Prod.mk.injEq] at hrest
          exact h ⟨rfl, congrArg Subtype.val hrest.1⟩
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

lemma list_prod_unitary {n : Type} [Fintype n] [DecidableEq n] (l : List (Op n))
    (h : ∀ U ∈ l, unitary U) : unitary l.prod := by
  induction l with
  | nil => exact ⟨by simp, by simp⟩
  | cons U l ih =>
    rw [List.prod_cons]
    have hU := h U (List.mem_cons_self)
    have hl := ih (fun V hV => h V (List.mem_cons_of_mem _ hV))
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU.1, Matrix.one_mul,
        hl.1]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc l.prod, hl.2,
        Matrix.one_mul, hU.2]

lemma omega_unitary (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) (hUHh : UH.IsHermitian)
    (hUH2 : UH * UH = 1) (hUB : unitary UB) : unitary (omega UH UB) := by
  have hH1 : UHᴴ * UH = 1 := by rw [hUHh.eq, hUH2]
  have hH2 : UH * UHᴴ = 1 := by rw [hUHh.eq, hUH2]
  refine ⟨?_, ?_⟩
  · simp only [omega, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.conjTranspose_conjTranspose, hH1, hUB.1, hUB.2, Matrix.fromBlocks_one]
  · simp only [omega, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.conjTranspose_conjTranspose, hH2, hUB.1, hUB.2, Matrix.fromBlocks_one]

/-! ### Partial products -/

section Path

variable (G : Op (Loc AH AB ι m))

/-- `G_{n-1} ⋯ G_0`. -/
def Pn (n : ℕ) : Op (Glob J m AH AB ι) :=
  (((List.finRange J).map (Gj G)).take n).reverse.prod

lemma Pn_zero : Pn (J := J) G 0 = 1 := by simp [Pn]

lemma Pn_succ (n : ℕ) (hn : n < J) : Pn (J := J) G (n + 1) = Gj G ⟨n, hn⟩ * Pn G n := by
  unfold Pn
  have hget : ((List.finRange J).map (Gj (J := J) G))[n]? = some (Gj G ⟨n, hn⟩) := by
    have hlen : n < ((List.finRange J).map (Gj (J := J) G)).length := by simp [hn]
    rw [List.getElem?_eq_getElem hlen, List.getElem_map, List.getElem_finRange]
    rfl
  rw [List.take_add_one, hget]
  simp only [Option.toList_some, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.prod_cons]

lemma Sgen_eq (Ωf : Fin J → Op (Priv AH AB ι m)) : Sgen G Ωf = Pn G J * Qmat Ωf := by
  unfold Sgen Pn
  rw [List.take_of_length_le (by simp)]

lemma Gj_apply_out (j : Fin J) (o i : Glob J m AH AB ι) (hi : inBlock j i = false) :
    Gj G j o i = if o = i then 1 else 0 := by
  simp [Gj, hi]

lemma Pn_row_le (o : KIdx J m AH AB ι) (n : ℕ) (hn : n ≤ o.1.val) (y : Glob J m AH AB ι) :
    Pn G n (.inr o) y = if (.inr o : Glob J m AH AB ι) = y then 1 else 0 := by
  induction n with
  | zero => rw [Pn_zero, Matrix.one_apply]
  | succ n ih =>
    have hnJ : n < J := by have := o.1.isLt; omega
    rw [Pn_succ G n hnJ, Gj_mul_apply_out]
    · exact ih (by omega)
    · simp only [inBlock, decide_eq_false_iff_not]
      intro h; rw [h] at hn; simp at hn

lemma Pn_row_ge (o : KIdx J m AH AB ι) (n : ℕ) (hn : o.1.val + 1 ≤ n) (hnJ : n ≤ J)
    (y : Glob J m AH AB ι) : Pn G n (.inr o) y = Pn G (o.1.val + 1) (.inr o) y := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hnJ' : n < J := by omega
    rw [Pn_succ G n hnJ', Gj_mul_apply_out]
    · exact ih (by omega)
    · simp only [inBlock, decide_eq_false_iff_not]
      intro h; rw [h] at hn; simp at hn

lemma Pn_col_le (i : KIdx J m AH AB ι) (n : ℕ) (hn : n ≤ i.1.val) (x : Glob J m AH AB ι) :
    Pn G n x (.inr i) = if x = (.inr i : Glob J m AH AB ι) then 1 else 0 := by
  induction n generalizing x with
  | zero => rw [Pn_zero, Matrix.one_apply]
  | succ n ih =>
    have hnJ : n < J := by have := i.1.isLt; omega
    rw [Pn_succ G n hnJ, Matrix.mul_apply]
    simp_rw [ih (by omega)]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Gj_apply_out]
    simp only [inBlock, decide_eq_false_iff_not]
    intro h; rw [h] at hn; simp at hn

end Path

/-! ### The public path -/

section PubPath

variable (oH : AH) (oB : AB) (κ β : ℝ)

lemma G_pub_pub0 (e : Lab m) (x y : ι) :
    Gmat (ι := ι) (m := m) oH oB κ β (.inl (e, x)) (.inl (0, y)) =
      if e = 0 ∧ x = y then Mmat κ β 0 0 else 0 := by
  by_cases he : e = 0
  · subst he
    simp [Gmat, Gvec, Pi.single_apply, Fin.sum_univ_three]
  · simp [Gmat, Gvec, Pi.single_apply, he]

/-- The condition that a public string continues the prefix of `wv` with zeros after `j`. -/
def pcond (j : Fin J) (wv : Str J m) (w' : Str J m) : Prop :=
  (∀ r : Fin J, r < j → w' r = wv r) ∧ (∀ r : Fin J, j < r → w' r = 0)

instance (j : Fin J) (wv w' : Str J m) : Decidable (pcond j wv w') := by
  unfold pcond; infer_instance

lemma Pn_pub (j : Fin J) (wv : {w : Str J m // ∀ r : Fin J, j ≤ r → w r = 0})
    (p' : Priv AH AB ι m) (n : ℕ) (hjn : j.val + 1 ≤ n) (hnJ : n ≤ J) (w' : Str J m) (y : ι) :
    Pn (Gmat oH oB κ β) n (.inl (w', y)) (.inr ⟨j, wv, p'⟩) =
      if pcond j wv.1 w' then
        Mmat κ β 0 0 ^ (n - 1 - j.val) * Gmat oH oB κ β (.inl (w' j, y)) (.inr p') else 0 := by
  induction n, hjn using Nat.le_induction generalizing w' y with
  | base =>
    have hjJ : j.val < J := j.isLt
    rw [Pn_succ _ j.val hjJ, Matrix.mul_apply]
    simp_rw [Pn_col_le _ ⟨j, wv, p'⟩ j.val le_rfl]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hj : (⟨j.val, hjJ⟩ : Fin J) = j := Fin.ext rfl
    rw [hj]
    simp only [Gj, Matrix.of_apply]
    have hib : inBlock j (.inr ⟨j, wv, p'⟩ : Glob J m AH AB ι) = true := by simp [inBlock]
    rw [if_pos hib]
    have hiff : ((∀ r : Fin J, j < r → w' r = 0) ∧
        (fun r => if r < j then w' r else 0) = wv.1) ↔ pcond j wv.1 w' := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun r hr => ?_, h1⟩
        have := congrFun h2 r
        simp only [hr, if_true] at this
        exact this
      · rintro ⟨h1, h2⟩
        refine ⟨h2, funext fun r => ?_⟩
        by_cases hr : r < j
        · simp only [hr, if_true]; exact h1 r hr
        · simp only [hr, if_false]; exact (wv.2 r (not_lt.mp hr)).symm
    have hcond : (inBlock j (.inl (w', y) : Glob J m AH AB ι) = true ∧
        pre j (.inl (w', y) : Glob J m AH AB ι) = pre j (.inr ⟨j, wv, p'⟩ : Glob J m AH AB ι)) ↔
        pcond j wv.1 w' := by
      simp only [inBlock, pre, decide_eq_true_eq]; exact hiff
    have hloc1 : loc j (.inl (w', y) : Glob J m AH AB ι) = .inl (w' j, y) := rfl
    have hloc2 : loc j (.inr ⟨j, wv, p'⟩ : Glob J m AH AB ι) = .inr p' := rfl
    by_cases hc : pcond j wv.1 w'
    · rw [if_pos (hcond.mpr hc), if_pos hc, hloc1, hloc2]; simp
    · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]
  | succ n hjn ih =>
    have hnJ' : n < J := by omega
    rw [Pn_succ _ n hnJ']
    by_cases hb : inBlock (⟨n, hnJ'⟩ : Fin J) (.inl (w', y) : Glob J m AH AB ι) = true
    · rw [Gj_mul_apply_in _ _ _ _ _ hb, Fintype.sum_sum_type]
      have hz : ∑ p'' : Priv AH AB ι m, Gmat oH oB κ β (loc ⟨n, hnJ'⟩ (.inl (w', y))) (.inr p'') *
          Pn (Gmat oH oB κ β) n (emb ⟨n, hnJ'⟩ (pre ⟨n, hnJ'⟩ (.inl (w', y)))
            (pre_van _ _ hb) (.inr p'')) (.inr ⟨j, wv, p'⟩) = 0 := by
        apply Finset.sum_eq_zero
        intro p'' _
        simp only [emb]
        rw [Pn_row_le _ _ n le_rfl]
        rw [if_neg, mul_zero]
        intro h
        simp only [Sum.inr.injEq, Sigma.mk.injEq] at h
        have := congrArg Fin.val h.1
        simp at this
        omega
      rw [hz, add_zero]
      set π := pre ⟨n, hnJ'⟩ (.inl (w', y) : Glob J m AH AB ι) with hπ
      have hπn : π ⟨n, hnJ'⟩ = 0 := by simp [hπ, pre]
      have hπr : ∀ r : Fin J, π r = if r < ⟨n, hnJ'⟩ then w' r else 0 := fun r => by simp [hπ, pre]
      rw [Finset.sum_eq_single ((0 : Lab m), y)]
      · simp only [emb, loc]
        rw [ih (by omega), G_pub_pub0]
        have hupd : Function.update π ⟨n, hnJ'⟩ 0 = π := by
          rw [← hπn]; exact Function.update_eq_self _ _
        rw [hupd]
        have hπj : π j = w' j := by
          rw [hπr]; simp only [show j < (⟨n, hnJ'⟩ : Fin J) from by
            rw [Fin.lt_def]; simp; omega, if_true]
        rw [hπj]
        simp only [inBlock, decide_eq_true_eq] at hb
        have hcond : (w' ⟨n, hnJ'⟩ = 0 ∧ pcond j wv.1 π) ↔ pcond j wv.1 w' := by
          constructor
          · rintro ⟨h0, h1, h2⟩
            refine ⟨fun r hr => ?_, fun r hr => ?_⟩
            · have := h1 r hr
              rw [hπr, if_pos (lt_trans hr (by rw [Fin.lt_def]; simp; omega))] at this
              exact this
            · by_cases hrn : r < ⟨n, hnJ'⟩
              · have := h2 r hr
                rw [hπr, if_pos hrn] at this
                exact this
              · rcases eq_or_lt_of_le (not_lt.mp hrn) with h | h
                · rw [← h]; exact h0
                · exact hb r h
          · rintro ⟨h1, h2⟩
            refine ⟨h2 _ (by rw [Fin.lt_def]; simp; omega), fun r hr => ?_, fun r hr => ?_⟩
            · rw [hπr, if_pos (lt_trans hr (by rw [Fin.lt_def]; simp; omega))]; exact h1 r hr
            · rw [hπr]; split_ifs
              · exact h2 r hr
              · rfl
        by_cases h0 : w' ⟨n, hnJ'⟩ = 0
        · by_cases hc : pcond j wv.1 π
          · rw [if_pos ⟨h0, rfl⟩, if_pos hc, if_pos (hcond.mp ⟨h0, hc⟩)]
            have : n + 1 - 1 - j.val = (n - 1 - j.val) + 1 := by omega
            rw [this, pow_succ]; ring
          · rw [if_pos ⟨h0, rfl⟩, if_neg hc, mul_zero,
              if_neg (fun h => hc (hcond.mpr h).2)]
        · rw [if_neg (fun h => h0 h.1), zero_mul, if_neg (fun h => h0 (hcond.mpr h).1)]
      · rintro ⟨e, y''⟩ _ hne
        simp only [emb, loc]
        rw [ih (by omega) _ _]
        by_cases he : e = 0
        · subst he
          have hy : y'' ≠ y := fun h => hne (by rw [h])
          rw [G_pub_pub0, if_neg (fun h => hy h.2.symm), zero_mul]
        · rw [if_neg, mul_zero]
          rintro ⟨-, h2⟩
          have := h2 ⟨n, hnJ'⟩ (by rw [Fin.lt_def]; simp; omega)
          rw [Function.update_self] at this
          exact he this
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hb' : inBlock (⟨n, hnJ'⟩ : Fin J) (.inl (w', y) : Glob J m AH AB ι) = false := by
        simpa using hb
      rw [Gj_mul_apply_out _ _ _ _ _ hb', ih (by omega) _ _]
      simp only [inBlock, decide_eq_true_eq, not_forall] at hb
      obtain ⟨r, hr, hw⟩ := hb
      have hnc : ¬ pcond j wv.1 w' := fun h => hw (h.2 r (lt_trans (by rw [Fin.lt_def]; simp; omega) hr))
      rw [if_neg hnc, if_neg hnc]

end PubPath

/-! ### Entries of the private block -/

section Entries

lemma Qmat_mul_right_inr {n : Type} (Ωf : Fin J → Op (Priv AH AB ι m))
    (T : Matrix n (Glob J m AH AB ι) ℂ) (x : n) (k : Fin J)
    (w : {w : Str J m // ∀ r : Fin J, k ≤ r → w r = 0}) (p : Priv AH AB ι m) :
    (T * Qmat Ωf) x (.inr ⟨k, w, p⟩) = ∑ p', T x (.inr ⟨k, w, p'⟩) * Ωf k p' p := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Qmat, Matrix.of_apply, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_sigma, Finset.sum_eq_single k]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
    · simp
    · intro w' _ hw'
      apply Finset.sum_eq_zero
      intro p' _
      rw [if_neg, mul_zero]
      rintro ⟨-, h⟩
      exact hw' (Subtype.ext h)
    · simp
  · intro k' _ hk'
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg, mul_zero]
    rintro ⟨h, -⟩
    exact hk' h
  · simp

lemma blk11_Sgen (G : Op (Loc AH AB ι m)) (Ωf : Fin J → Op (Priv AH AB ι m))
    (o i : KIdx J m AH AB ι) :
    blk11 (Sgen G Ωf) o i = ∑ p', Pn G J (.inr o) (.inr ⟨i.1, i.2.1, p'⟩) * Ωf i.1 p' i.2.2 := by
  have : blk11 (Sgen G Ωf) o i = Sgen G Ωf (.inr o) (.inr i) := rfl
  rw [this, Sgen_eq]
  obtain ⟨k, w, p⟩ := i
  exact Qmat_mul_right_inr Ωf _ _ k w p

variable (G : Op (Loc AH AB ι m))

lemma PnJ_lt (o : KIdx J m AH AB ι) (j : Fin J) (wv : {w : Str J m // ∀ r : Fin J, j ≤ r → w r = 0})
    (p' : Priv AH AB ι m) (h : o.1 < j) :
    Pn G J (.inr o) (.inr ⟨j, wv, p'⟩) = 0 := by
  rw [Pn_row_ge G o J (by have := j.isLt; have : o.1.val < j.val := h; omega) le_rfl,
    Pn_col_le G ⟨j, wv, p'⟩ _ (by simp; exact h)]
  rw [if_neg]
  intro e
  simp only [Sum.inr.injEq] at e
  rw [e] at h
  exact lt_irrefl _ h

lemma PnJ_eq (o : KIdx J m AH AB ι) (j : Fin J) (wv : {w : Str J m // ∀ r : Fin J, j ≤ r → w r = 0})
    (p' : Priv AH AB ι m) (h : o.1 = j) :
    Pn G J (.inr o) (.inr ⟨j, wv, p'⟩) = if o.2.1.1 = wv.1 then G (.inr o.2.2) (.inr p') else 0 := by
  rw [Pn_row_ge G o J (by omega) (by have := o.1.isLt; omega)]
  rw [Pn_succ G o.1.val o.1.isLt, Matrix.mul_apply]
  simp_rw [Pn_col_le G ⟨j, wv, p'⟩ o.1.val (by simp [h])]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have ho : (⟨o.1.val, o.1.isLt⟩ : Fin J) = j := by rw [← h]
  rw [ho]
  simp only [Gj, Matrix.of_apply]
  have hib : inBlock j (.inr ⟨j, wv, p'⟩ : Glob J m AH AB ι) = true := by simp [inBlock]
  rw [if_pos hib]
  obtain ⟨k, w, p⟩ := o
  simp only at h
  subst h
  have hio : inBlock k (.inr ⟨k, w, p⟩ : Glob J m AH AB ι) = true := by simp [inBlock]
  have hpre : (inBlock k (.inr ⟨k, w, p⟩ : Glob J m AH AB ι) = true ∧
      pre k (.inr ⟨k, w, p⟩ : Glob J m AH AB ι) = pre k (.inr ⟨k, wv, p'⟩ : Glob J m AH AB ι)) ↔
      w.1 = wv.1 := by
    simp [inBlock, pre]
  by_cases hw : w.1 = wv.1
  · rw [if_pos (hpre.mpr hw), if_pos hw]; rfl
  · rw [if_neg (fun hh => hw (hpre.mp hh)), if_neg hw]

lemma PnJ_gt (oH : AH) (oB : AB) (κ β : ℝ) (o : KIdx J m AH AB ι) (j : Fin J)
    (wv : {w : Str J m // ∀ r : Fin J, j ≤ r → w r = 0}) (p' : Priv AH AB ι m) (h : j < o.1) :
    Pn (Gmat oH oB κ β) J (.inr o) (.inr ⟨j, wv, p'⟩) =
      if pcond j wv.1 o.2.1.1 then
        Mmat κ β 0 0 ^ (o.1.val - 1 - j.val) *
          ∑ y, Gmat oH oB κ β (.inr o.2.2) (.inl (0, y)) *
            Gmat oH oB κ β (.inl (o.2.1.1 j, y)) (.inr p')
      else 0 := by
  rw [Pn_row_ge _ o J (by omega) (by have := o.1.isLt; omega)]
  rw [Pn_succ _ o.1.val o.1.isLt]
  obtain ⟨k, w, p⟩ := o
  simp only at h ⊢
  have hk : (⟨k.val, k.isLt⟩ : Fin J) = k := Fin.ext rfl
  rw [hk]
  have hio : inBlock k (.inr ⟨k, w, p⟩ : Glob J m AH AB ι) = true := by simp [inBlock]
  rw [Gj_mul_apply_in _ _ _ _ _ hio, Fintype.sum_sum_type]
  have hz : ∑ p'' : Priv AH AB ι m, Gmat oH oB κ β (loc k (.inr ⟨k, w, p⟩)) (.inr p'') *
      Pn (Gmat oH oB κ β) k (emb k (pre k (.inr ⟨k, w, p⟩)) (pre_van _ _ hio) (.inr p''))
        (.inr ⟨j, wv, p'⟩) = 0 := by
    apply Finset.sum_eq_zero
    intro p'' _
    simp only [emb]
    rw [Pn_row_le _ _ k.val le_rfl, if_neg, mul_zero]
    intro e
    simp only [Sum.inr.injEq, Sigma.mk.injEq] at e
    rw [e.1] at h
    exact lt_irrefl _ h
  rw [hz, add_zero, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Lab m)]
  · simp only [emb, loc]
    have hpw : pre k (.inr ⟨k, w, p⟩ : Glob J m AH AB ι) = w.1 := rfl
    simp_rw [hpw]
    have hupd : Function.update w.1 k 0 = w.1 :=
      Function.update_eq_self_iff.mpr (w.2 k le_rfl).symm
    simp_rw [hupd]
    simp_rw [Pn_pub oH oB κ β j wv p' k.val (by have : j.val < k.val := h; omega) k.isLt.le]
    by_cases hc : pcond j wv.1 w.1
    · simp only [hc, if_true, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    · simp [hc]
  · intro e _ he
    apply Finset.sum_eq_zero
    intro y _
    simp only [emb]
    rw [Pn_pub oH oB κ β j wv p' k.val (by have : j.val < k.val := h; omega) k.isLt.le]
    rw [if_neg, mul_zero]
    rintro ⟨-, h2⟩
    have := h2 k h
    rw [Function.update_self] at this
    exact he this
  · intro hh; exact absurd (Finset.mem_univ _) hh

end Entries

/-! ### The unperturbed private block `S_11(0)` -/

section Zero

variable (oH : AH) (oB : AB)

/-- `P_⊥ = I − |0⟩⟨0|_{A_B} ⊗ P_L` on `A_B ⊗ E ⊗ S`. -/
def Pp : Op (AB × Lab m × ι) := fun x y => if x = y ∧ ¬ (x.1 = oB ∧ x.2.1 ≠ 0) then 1 else 0

lemma Pp_mul : Pp (ι := ι) (m := m) oB * Pp oB = Pp oB := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · simp only [Pp]
    by_cases hc : (x.1 = oB ∧ x.2.1 ≠ 0) <;> simp [hc]
  · intro z _ hz; simp only [Pp]; rw [if_neg (fun h => hz h.1.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The private-to-private block of a local operator. -/
noncomputable def G11 (G : Op (Loc AH AB ι m)) : Op (Priv AH AB ι m) := Matrix.of fun p'' p' => G (.inr p'') (.inr p')

lemma G0_11 :
    G11 (Gmat (ι := ι) (m := m) oH oB 0 0) =
      Matrix.fromBlocks (Complex.I • (1 : Op (AH × ι))) 0 0
        (Matrix.fromBlocks 0 (-1) (Pp oB) 0) := by
  ext p'' p'
  rcases p'' with ⟨a, x⟩ | ⟨b, f, x⟩ | ⟨b, f, x⟩ <;>
    rcases p' with ⟨a', x'⟩ | ⟨b', f', x'⟩ | ⟨b', f', x'⟩
  all_goals simp [G11, Gmat, Gvec, Pi.single_apply, Fin.sum_univ_three, Mmat, muP, Matrix.fromBlocks,
    Pp, Matrix.one_apply]
  all_goals (try (intro h; subst h))
  all_goals (try (intro h; subst h))
  all_goals (split_ifs <;> aesop)

lemma G0_C (p : Priv AH AB ι m) (y : ι) :
    Gmat (ι := ι) (m := m) oH oB 0 0 (.inr p) (.inl (0, y)) = 0 := by
  rcases p with ⟨a, x⟩ | ⟨b, f, x⟩ | ⟨b, f, x⟩
  all_goals simp [Gmat, Gvec, Pi.single_apply, Fin.sum_univ_three, Mmat, muP]
  all_goals tauto

/-- The diagonal block `A_0 = G_{11}(0) Ω`. -/
noncomputable def A0 (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) : Op (Priv AH AB ι m) :=
  G11 (Gmat (ι := ι) (m := m) oH oB 0 0) * omega UH UB

lemma A0_eq (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) :
    A0 oH oB UH UB = Matrix.fromBlocks (Complex.I • UH) 0 0
      (Matrix.fromBlocks 0 (-UBᴴ) (Pp oB * UB) 0) := by
  rw [A0, G0_11, omega]
  simp [Matrix.fromBlocks_multiply]

lemma fb_diag_mul {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (A C : Op p) (B D : Op q) :
    (Matrix.fromBlocks A 0 0 B : Op (p ⊕ q)) * Matrix.fromBlocks C 0 0 D =
      Matrix.fromBlocks (A * C) 0 0 (B * D) := by
  simp [Matrix.fromBlocks_multiply]

lemma fb_diag_one_add {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (A : Op p) (B : Op q) :
    1 + (Matrix.fromBlocks A 0 0 B : Op (p ⊕ q)) = Matrix.fromBlocks (1 + A) 0 0 (1 + B) := by
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_add]; simp

lemma A0_poly (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) (hUH2 : UH * UH = 1)
    (hUB : unitary UB) :
    A0 oH oB UH UB ^ 2 * (1 + A0 oH oB UH UB ^ 2) = 0 := by
  rw [A0_eq, sq, fb_diag_mul, fb_diag_one_add, fb_diag_mul]
  have hX : (Complex.I • UH) * (Complex.I • UH) = -1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, hUH2, neg_one_smul]
  have hY : (Matrix.fromBlocks 0 (-UBᴴ) (Pp oB * UB) 0 :
      Op ((AB × Lab m × ι) ⊕ (AB × Lab m × ι))) * Matrix.fromBlocks 0 (-UBᴴ) (Pp oB * UB) 0 =
      Matrix.fromBlocks (-(UBᴴ * (Pp oB * UB))) 0 0 (-(Pp oB)) := by
    simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.neg_mul, Matrix.mul_neg, neg_zero]
    rw [Matrix.mul_assoc, hUB.2, Matrix.mul_one]
  have hQ : (UBᴴ * (Pp oB * UB)) * (UBᴴ * (Pp oB * UB)) = UBᴴ * (Pp oB * UB) := by
    calc (UBᴴ * (Pp oB * UB)) * (UBᴴ * (Pp oB * UB)) = UBᴴ * (Pp oB * (UB * UBᴴ) * Pp oB) * UB := by
          simp only [Matrix.mul_assoc]
      _ = UBᴴ * (Pp oB * UB) := by
          rw [hUB.2, Matrix.mul_one, Pp_mul, Matrix.mul_assoc]
  have hP := Pp_mul (ι := ι) (m := m) oB
  rw [hX, hY, fb_diag_one_add, fb_diag_mul]
  have e1 : (-1 : Op (AH × ι)) * (1 + -1) = 0 := by rw [add_neg_cancel, Matrix.mul_zero]
  have e2 : (-(UBᴴ * (Pp oB * UB))) * (1 + -(UBᴴ * (Pp oB * UB))) = 0 := by
    rw [Matrix.mul_add, Matrix.mul_one, neg_mul_neg, hQ, neg_add_cancel]
  have e3 : (-(Pp (ι := ι) (m := m) oB)) * (1 + -(Pp oB)) = 0 := by
    rw [Matrix.mul_add, Matrix.mul_one, neg_mul_neg, hP, neg_add_cancel]
  rw [e1, e2, e3]
  simp

/-- Block-diagonal operators `⊕_j I_{R<j} ⊗ X`. -/
def BD (X : Op (Priv AH AB ι m)) : Op (KIdx J m AH AB ι) :=
  fun o i => if o.1 = i.1 ∧ o.2.1.1 = i.2.1.1 then X o.2.2 i.2.2 else 0

lemma BD_mul (X Y : Op (Priv AH AB ι m)) : BD (J := J) X * BD Y = BD (X * Y) := by
  ext ⟨k, w, p⟩ ⟨k', w', p'⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single k]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
    · simp only [BD, true_and, Matrix.mul_apply]
      by_cases h : k = k' ∧ w.1 = w'.1
      · obtain ⟨rfl, h2⟩ := h
        simp [h2]
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro q _
        rw [if_neg h, mul_zero]
    · intro w'' _ hw
      apply Finset.sum_eq_zero
      intro q _
      simp only [BD]
      rw [if_neg, zero_mul]
      rintro ⟨-, h⟩
      exact hw (Subtype.ext h.symm)
    · simp
  · intro k'' _ hk
    apply Finset.sum_eq_zero
    intro z _
    simp only [BD]
    rw [if_neg, zero_mul]
    rintro ⟨h, -⟩
    exact hk h.symm
  · simp

lemma BD_one : BD (J := J) (1 : Op (Priv AH AB ι m)) = 1 := by
  ext ⟨k, w, p⟩ ⟨k', w', p'⟩
  simp only [BD, Matrix.one_apply]
  by_cases h : k = k' ∧ w.1 = w'.1
  · obtain ⟨rfl, h2⟩ := h
    have : w = w' := Subtype.ext h2
    subst this
    simp
  · rw [if_neg h, if_neg]
    intro e
    simp only [Sigma.mk.injEq] at e
    obtain ⟨h1, h2⟩ := e
    subst h1
    simp only [heq_eq_eq, Prod.mk.injEq] at h2
    exact h ⟨rfl, congrArg Subtype.val h2.1⟩

lemma BD_add (X Y : Op (Priv AH AB ι m)) : BD (J := J) (X + Y) = BD X + BD Y := by
  ext o i; simp only [BD, Matrix.add_apply]; split_ifs <;> simp

lemma BD_zero : BD (J := J) (0 : Op (Priv AH AB ι m)) = 0 := by
  ext o i; simp [BD]

lemma S11zero_eq (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) :
    S11zero J oH oB UH UB = BD (A0 oH oB UH UB) := by
  ext o ⟨j, wv, p⟩
  unfold S11zero
  rw [blk11_Sgen]
  simp only
  rcases lt_trichotomy o.1 j with h | h | h
  · simp_rw [PnJ_lt _ o j wv _ h, zero_mul, Finset.sum_const_zero]
    simp only [BD]; rw [if_neg (fun hh => (ne_of_lt h) hh.1)]
  · simp_rw [PnJ_eq _ o j wv _ h]
    simp only [BD, A0, G11, Matrix.mul_apply, Matrix.of_apply, h, true_and]
    by_cases hw : o.2.1.1 = wv.1
    · simp [hw]
    · simp [hw]
  · simp_rw [PnJ_gt oH oB 0 0 o j wv _ h, G0_C, zero_mul, Finset.sum_const_zero, mul_zero]
    simp only [ite_self, zero_mul, Finset.sum_const_zero]
    simp only [BD]; rw [if_neg (fun hh => (ne_of_gt h) hh.1)]

end Zero

/-! ### Structural claims -/

section Struct

variable (oH : AH) (oB : AB)

lemma Pn_unitary (G : Op (Loc AH AB ι m)) (hG : unitary G) (n : ℕ) :
    unitary (Pn (J := J) G n) := by
  apply list_prod_unitary
  intro U hU
  rw [List.mem_reverse] at hU
  have hU' := List.mem_of_mem_take hU
  rw [List.mem_map] at hU'
  obtain ⟨r, -, rfl⟩ := hU'
  exact Gj_unitary G hG r

lemma Sgen_unitary (G : Op (Loc AH AB ι m)) (hG : unitary G) (UH : Op (AH × ι))
    (UB : Op (AB × Lab m × ι)) (hUHh : UH.IsHermitian) (hUH2 : UH * UH = 1) (hUB : unitary UB) :
    unitary (Sgen (J := J) G (fun _ => omega UH UB)) := by
  rw [Sgen_eq]
  have h1 := Pn_unitary (J := J) G hG J
  have h2 := Qmat_unitary (J := J) (AH := AH) (AB := AB) (ι := ι) (m := m)
    (fun _ => omega UH UB) (fun _ => omega_unitary UH UB hUHh hUH2 hUB)
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Pn G J)ᴴ, h1.1,
      Matrix.one_mul, h2.1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Qmat _), h2.2,
      Matrix.one_mul, h1.2]

lemma G0_unitary (αH αB : ℝ) (hαH : 0 < αH) (hαB : 0 < αB) :
    unitary (Gmat (ι := ι) (m := m) oH oB 0 0) := by
  have h := (OptLindbladSim.lemma_3_1 (ι := ι) (m := m) (AH := AH) (AB := AB) oH oB 0 αH αB
    le_rfl hαH hαB).1
  have hk : kappa 0 αH = 0 := by simp [kappa]
  have hb : betaP 0 αB = 0 := by simp [betaP]
  rwa [hk, hb] at h

lemma S11zero_poly (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) (hUH2 : UH * UH = 1)
    (hUB : unitary UB) :
    Polynomial.aeval (S11zero J oH oB UH UB) pPoly = 0 := by
  simp only [pPoly, map_mul, map_add, map_one, map_pow, Polynomial.aeval_X]
  rw [S11zero_eq, sq, BD_mul, ← BD_one, ← BD_add, BD_mul, ← sq, A0_poly oH oB UH UB hUH2 hUB,
    BD_zero]

lemma S11zero_norm (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) (hUHh : UH.IsHermitian)
    (hUH2 : UH * UH = 1) (hUB : unitary UB) (αH αB : ℝ) (hαH : 0 < αH) (hαB : 0 < αB) :
    spectral (S11zero J oH oB UH UB) ≤ 1 := by
  rw [spectral_eq']
  exact blk11_norm_le _ (Sgen_unitary _ (G0_unitary oH oB αH αB hαH hαB) UH UB hUHh hUH2 hUB)

lemma S11_eq (δ αH αB : ℝ) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) :
    S11 J oH oB δ αH αB UH UB =
      blk11 (Sgen (Gmat oH oB (kappa δ αH) (betaP δ αB)) (fun _ : Fin J => omega UH UB)) := rfl

lemma blk11_lt (κ β : ℝ) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) (o i : KIdx J m AH AB ι)
    (h : o.1 < i.1) :
    blk11 (Sgen (Gmat oH oB κ β) (fun _ : Fin J => omega UH UB)) o i = 0 := by
  obtain ⟨j, wv, p⟩ := i
  rw [blk11_Sgen]
  simp only
  simp_rw [PnJ_lt _ o j wv _ h, zero_mul, Finset.sum_const_zero]

lemma Delta_split (δ αH αB : ℝ) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) :
    Delta J oH oB δ αH αB UH UB =
      Delta1 J oH oB δ αH αB UH UB + Delta0 J oH oB δ αH αB UH UB := by
  ext o i
  simp only [Delta1, Delta0, Matrix.add_apply]
  rcases lt_trichotomy i.1 o.1 with h | h | h
  · by_cases hl : o.2.1.1 i.1 = 0
    · rw [if_neg (fun hh => hh.2 hl), if_pos (Or.inl ⟨h, hl⟩), zero_add]
    · rw [if_pos ⟨h, hl⟩, if_neg, add_zero]
      rintro (⟨-, hh⟩ | hh)
      · exact hl hh
      · rw [hh] at h; exact lt_irrefl _ h
  · rw [if_neg (fun hh => by rw [h] at hh; exact lt_irrefl _ hh.1), if_pos (Or.inr h.symm),
      zero_add]
  · rw [if_neg (fun hh => lt_asymm h hh.1), if_neg, add_zero]
    · simp only [Delta, Matrix.sub_apply, S11_eq, S11zero]
      rw [blk11_lt oH oB _ _ UH UB o i h, blk11_lt oH oB _ _ UH UB o i h, sub_zero]
    · rintro (⟨hh, -⟩ | hh)
      · exact lt_asymm h hh
      · rw [hh] at h; exact lt_irrefl _ h

end Struct

/-! ### Norms of block-structured operators -/

section BlockNorm

open scoped Kronecker

variable {a : Type} [Fintype a] [DecidableEq a]

def amplify {r : Type} [Fintype r] [DecidableEq r] : Op a →⋆ₐ[ℂ] Op (r × a) where
  toFun A := (1 : Op r) ⊗ₖ A
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  map_zero' := Matrix.kronecker_zero _
  map_add' A B := Matrix.kronecker_add _ _ _
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul,
    Matrix.one_kronecker_one, Algebra.algebraMap_eq_smul_one]
  map_star' A := by simp [Matrix.conjTranspose_kronecker, Matrix.star_eq_conjTranspose]

theorem amplify_norm {r : Type} [Fintype r] [DecidableEq r] [Nonempty r] (A : Op a) :
    ‖amplify (r := r) A‖ = ‖A‖ := by
  apply NonUnitalStarAlgHom.norm_map
  intro B C h
  let i : r := Classical.choice inferInstance
  ext j k
  simpa [amplify, Matrix.one_apply] using congrFun (congrFun h (i,j)) (i,k)

lemma kron1_norm {X α β : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] (Y : Matrix α β ℂ) :
    ‖(1 : Matrix X X ℂ) ⊗ₖ Y‖ ≤ ‖Y‖ := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self ((1 : Matrix X X ℂ) ⊗ₖ Y)
  have h2 : ((1 : Matrix X X ℂ) ⊗ₖ Y)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ Y) =
      amplify (r := X) (Yᴴ * Y) := by
    show _ = (1 : Matrix X X ℂ) ⊗ₖ (Yᴴ * Y)
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  rw [h2, amplify_norm, Matrix.l2_opNorm_conjTranspose_mul_self] at h1
  nlinarith [norm_nonneg ((1 : Matrix X X ℂ) ⊗ₖ Y), norm_nonneg Y]

lemma fmat_sandwich_apply {K X α β : Type} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : X × α → K) (g : X × β → K) (M : Matrix (X × α) (X × β) ℂ) (o i : K) :
    (fmat f * M * (fmat g)ᴴ) o i = ∑ u, ∑ v, (if o = f u then 1 else 0) * M u v *
      (if i = g v then 1 else 0) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fmat, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro u _
  split_ifs <;> simp

lemma block_norm_le {K X α β : Type} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : X × α → K) (g : X × β → K) (hf : Function.Injective f) (hg : Function.Injective g)
    (Y : Matrix α β ℂ) (T : Matrix K K ℂ)
    (h1 : ∀ x u x' v, T (f (x, u)) (g (x', v)) = if x = x' then Y u v else 0)
    (h2 : ∀ o i, ((∀ xu, o ≠ f xu) ∨ (∀ xv, i ≠ g xv)) → T o i = 0) :
    ‖T‖ ≤ ‖Y‖ := by
  have hT : T = fmat f * ((1 : Matrix X X ℂ) ⊗ₖ Y) * (fmat g)ᴴ := by
    ext o i
    rw [fmat_sandwich_apply]
    by_cases ho : ∃ xu, o = f xu
    · obtain ⟨⟨x, u⟩, rfl⟩ := ho
      by_cases hi : ∃ xv, i = g xv
      · obtain ⟨⟨x', v⟩, rfl⟩ := hi
        rw [h1, Finset.sum_eq_single (x, u)]
        · rw [Finset.sum_eq_single (x', v)]
          · simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
          · intro w _ hw; rw [if_neg (fun h => hw (hg h).symm), mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro w _ hw
          apply Finset.sum_eq_zero; intro v' _
          rw [if_neg (fun h => hw (hf h).symm), zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · push Not at hi
        rw [h2 _ _ (Or.inr hi)]
        symm
        apply Finset.sum_eq_zero; intro u' _
        apply Finset.sum_eq_zero; intro v' _
        rw [if_neg (hi v'), mul_zero]
    · push Not at ho
      rw [h2 _ _ (Or.inl ho)]
      symm
      apply Finset.sum_eq_zero; intro u' _
      apply Finset.sum_eq_zero; intro v' _
      rw [if_neg (ho u'), zero_mul, zero_mul]
  rw [hT]
  have hf1 : ‖fmat f‖ ≤ 1 := isometry_norm_le' _ (fmat_isometry f hf)
  have hg1 : ‖(fmat g)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact isometry_norm_le' _ (fmat_isometry g hg)
  calc ‖fmat f * ((1 : Matrix X X ℂ) ⊗ₖ Y) * (fmat g)ᴴ‖
      ≤ ‖fmat f‖ * ‖(1 : Matrix X X ℂ) ⊗ₖ Y‖ * ‖(fmat g)ᴴ‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖Y‖ * 1 := by
        gcongr
        exact kron1_norm Y
    _ = ‖Y‖ := by ring

end BlockNorm

/-! ### Entries of `Δ` -/

section DeltaEntries

variable (oH : AH) (oB : AB) (δ αH αB : ℝ) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι))

lemma Delta_gt (o i : KIdx J m AH AB ι) (h : i.1 < o.1) :
    Delta J oH oB δ αH αB UH UB o i =
      if pcond i.1 i.2.1.1 o.2.1.1 then
        Mmat (kappa δ αH) (betaP δ αB) 0 0 ^ (o.1.val - 1 - i.1.val) *
          ∑ p', (∑ y, Gmat oH oB (kappa δ αH) (betaP δ αB) (.inr o.2.2) (.inl (0, y)) *
            Gmat oH oB (kappa δ αH) (betaP δ αB) (.inl (o.2.1.1 i.1, y)) (.inr p')) *
            omega UH UB p' i.2.2
      else 0 := by
  obtain ⟨j, wv, p⟩ := i
  simp only [Delta, Matrix.sub_apply, S11_eq, S11zero]
  rw [blk11_Sgen, blk11_Sgen]
  simp only at h ⊢
  simp_rw [PnJ_gt oH oB _ _ o j wv _ h, G0_C, zero_mul,
    Finset.sum_const_zero, mul_zero, ite_self, zero_mul, Finset.sum_const_zero, sub_zero]
  by_cases hc : pcond j wv.1 o.2.1.1
  · simp only [hc, if_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p' _
    ring
  · simp [hc]

lemma Delta_eq (o i : KIdx J m AH AB ι) (h : o.1 = i.1) :
    Delta J oH oB δ αH αB UH UB o i =
      if o.2.1.1 = i.2.1.1 then
        ∑ p', (Gmat oH oB (kappa δ αH) (betaP δ αB) (.inr o.2.2) (.inr p') -
          Gmat (ι := ι) (m := m) oH oB 0 0 (.inr o.2.2) (.inr p')) * omega UH UB p' i.2.2
      else 0 := by
  obtain ⟨j, wv, p⟩ := i
  simp only [Delta, Matrix.sub_apply, S11_eq, S11zero]
  rw [blk11_Sgen, blk11_Sgen]
  simp only at h ⊢
  simp_rw [PnJ_eq _ o j wv _ h]
  by_cases hw : o.2.1.1 = wv.1
  · simp only [hw, if_true, ← Finset.sum_sub_distrib, sub_mul]
  · simp [hw]

end DeltaEntries

/-! ### Index maps for the blocks -/

section IndexMaps

/-- Strings vanishing from position `j` on. -/
abbrev Rj (j : Fin J) (m : ℕ) := {w : Str J m // ∀ r : Fin J, j ≤ r → w r = 0}

instance (j : Fin J) : Nonempty (Rj j m) := ⟨⟨fun _ => 0, fun _ _ => rfl⟩⟩

/-- `K_j ≅ R_{<j} ⊗ H_priv`. -/
def fin (j : Fin J) : Rj j m × Priv AH AB ι m → KIdx J m AH AB ι := fun x => ⟨j, x.1, x.2⟩

lemma fin_inj (j : Fin J) : Function.Injective (fin (AH := AH) (AB := AB) (ι := ι) (m := m) j) := by
  rintro ⟨w, p⟩ ⟨w', p'⟩ h
  simp only [fin, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h
  rw [h.1, h.2]

lemma upd_van (j k : Fin J) (hjk : j < k) (w : Rj j m) (e : Lab m) :
    ∀ r : Fin J, k ≤ r → Function.update w.1 j e r = 0 := by
  intro r hr
  rw [Function.update_of_ne (ne_of_gt (lt_of_lt_of_le hjk hr))]
  exact w.2 r (le_of_lt (lt_of_lt_of_le hjk hr))

/-- The label-carrying embedding into `K_k`. -/
def fout1 (j k : Fin J) (hjk : j < k) :
    Rj j m × (Lab m × Priv AH AB ι m) → KIdx J m AH AB ι :=
  fun x => ⟨k, ⟨Function.update x.1.1 j x.2.1, upd_van j k hjk x.1 x.2.1⟩, x.2.2⟩

lemma fout1_inj (j k : Fin J) (hjk : j < k) :
    Function.Injective (fout1 (AH := AH) (AB := AB) (ι := ι) (m := m) j k hjk) := by
  rintro ⟨w, e, p⟩ ⟨w', e', p'⟩ h
  simp only [fout1, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and, Subtype.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have he : e = e' := by
    have := congrFun h1 j
    simpa using this
  have hw : w = w' := by
    apply Subtype.ext
    funext r
    by_cases hr : r = j
    · subst hr; rw [w.2 r le_rfl, w'.2 r le_rfl]
    · have := congrFun h1 r
      rwa [Function.update_of_ne hr, Function.update_of_ne hr] at this
  rw [hw, he, h2]

/-- The label-free embedding into `K_k`. -/
def fout0 (j k : Fin J) (hjk : j < k) : Rj j m × Priv AH AB ι m → KIdx J m AH AB ι :=
  fun x => ⟨k, ⟨x.1.1, fun r hr => x.1.2 r (le_of_lt (lt_of_lt_of_le hjk hr))⟩, x.2⟩

lemma fout0_inj (j k : Fin J) (hjk : j < k) :
    Function.Injective (fout0 (AH := AH) (AB := AB) (ι := ι) (m := m) j k hjk) := by
  rintro ⟨w, p⟩ ⟨w', p'⟩ h
  simp only [fout0, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and, Subtype.mk.injEq] at h
  rw [Subtype.ext h.1, h.2]

lemma pcond_upd (j : Fin J) (w w' : Rj j m) (e : Lab m) :
    pcond j w'.1 (Function.update w.1 j e) ↔ w = w' := by
  constructor
  · rintro ⟨h1, h2⟩
    apply Subtype.ext; funext r
    rcases lt_trichotomy r j with hr | hr | hr
    · have := h1 r hr; rwa [Function.update_of_ne (ne_of_lt hr)] at this
    · subst hr; rw [w.2 r le_rfl, w'.2 r le_rfl]
    · rw [w.2 r hr.le, w'.2 r hr.le]
  · rintro rfl
    refine ⟨fun r hr => by rw [Function.update_of_ne (ne_of_lt hr)], fun r hr => ?_⟩
    rw [Function.update_of_ne (ne_of_gt hr)]; exact w.2 r hr.le

lemma pcond_self (j : Fin J) (w w' : Rj j m) : pcond j w'.1 w.1 ↔ w = w' := by
  have := pcond_upd j w w' 0
  rwa [Function.update_eq_self_iff.mpr (w.2 j le_rfl).symm] at this

end IndexMaps

/-! ### Block factorizations -/

section Blocks

variable (oH : AH) (oB : AB) (δ αH αB : ℝ) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι))

/-- The middle factor of `(Δ_1)_{kj}`. -/
noncomputable def Y1 (κ β : ℝ) (n : ℕ) : Matrix (Lab m × Priv AH AB ι m) (Priv AH AB ι m) ℂ :=
  Matrix.of fun ep p => if ep.1 ≠ 0 then
    Mmat κ β 0 0 ^ n * ∑ p', (∑ y, Gmat oH oB κ β (.inr ep.2) (.inl (0, y)) *
      Gmat oH oB κ β (.inl (ep.1, y)) (.inr p')) * omega UH UB p' p else 0

/-- The middle factor of `(Δ_0)_{kj}`, `k > j`. -/
noncomputable def Y0 (κ β : ℝ) (n : ℕ) : Matrix (Priv AH AB ι m) (Priv AH AB ι m) ℂ :=
  Matrix.of fun p'' p =>
    Mmat κ β 0 0 ^ n * ∑ p', (∑ y, Gmat oH oB κ β (.inr p'') (.inl (0, y)) *
      Gmat oH oB κ β (.inl (0, y)) (.inr p')) * omega UH UB p' p

/-- The middle factor of `(Δ_0)_{jj}`. -/
noncomputable def Yd (κ β : ℝ) : Matrix (Priv AH AB ι m) (Priv AH AB ι m) ℂ :=
  Matrix.of fun p'' p => ∑ p', (Gmat oH oB κ β (.inr p'') (.inr p') -
    Gmat (ι := ι) (m := m) oH oB 0 0 (.inr p'') (.inr p')) * omega UH UB p' p

lemma blk_Delta1_le (j k : Fin J) (hjk : j < k) :
    ‖blkKJ (Delta1 J oH oB δ αH αB UH UB) k j‖ ≤
      ‖Y1 oH oB UH UB (kappa δ αH) (betaP δ αB) (k.val - 1 - j.val)‖ := by
  apply block_norm_le (fout1 j k hjk) (fin j) (fout1_inj j k hjk) (fin_inj j)
  · rintro w ⟨e, p''⟩ w' p
    simp only [blkKJ, Delta1, fout1, fin, Function.update_self, true_and, if_true, Y1,
      Matrix.of_apply]
    rw [Delta_gt oH oB δ αH αB UH UB _ _ hjk]
    simp only [Function.update_self, pcond_upd, hjk, true_and]
    try (by_cases hw : w = w' <;> by_cases he : e = 0 <;> simp [hw, he])
  · rintro ⟨k', wo, po⟩ ⟨j', wi, pi⟩ hor
    simp only [blkKJ]
    by_cases hkj : k' = k ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := hkj
      rw [if_pos ⟨rfl, rfl⟩]
      rcases hor with ho | hi
      · simp only [Delta1]
        by_cases hc : j' < k' ∧ wo.1 j' ≠ 0
        · rw [if_pos hc, Delta_gt oH oB δ αH αB UH UB _ _ hjk]
          rw [if_neg]
          intro hp
          apply ho (wi, (wo.1 j', po))
          simp only [fout1]
          congr 2
          refine Subtype.ext (funext fun r => ?_)
          show wo.1 r = Function.update wi.1 j' (wo.1 j') r
          rcases lt_trichotomy r j' with hr | hr | hr
          · rw [Function.update_of_ne (ne_of_lt hr)]; exact hp.1 r hr
          · subst hr; rw [Function.update_self]
          · rw [Function.update_of_ne (ne_of_gt hr), hp.2 r hr, wi.2 r hr.le]
        · rw [if_neg hc]
      · exact absurd rfl (hi (wi, pi))
    · rw [if_neg hkj]

lemma blk_Delta0_le (j k : Fin J) (hjk : j < k) :
    ‖blkKJ (Delta0 J oH oB δ αH αB UH UB) k j‖ ≤
      ‖Y0 oH oB UH UB (kappa δ αH) (betaP δ αB) (k.val - 1 - j.val)‖ := by
  apply block_norm_le (fout0 j k hjk) (fin j) (fout0_inj j k hjk) (fin_inj j)
  · rintro w p'' w' p
    have hw0 : w.1 j = 0 := w.2 j le_rfl
    simp only [blkKJ, Delta0, fout0, fin, true_and, if_true, Y0, Matrix.of_apply, hw0, hjk,
      and_true, true_or]
    rw [Delta_gt oH oB δ αH αB UH UB _ _ hjk]
    simp only [pcond_self, hw0]
    try (by_cases hw : w = w' <;> simp [hw])
  · rintro ⟨k', wo, po⟩ ⟨j', wi, pi⟩ hor
    simp only [blkKJ]
    by_cases hkj : k' = k ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := hkj
      rw [if_pos ⟨rfl, rfl⟩]
      rcases hor with ho | hi
      · simp only [Delta0]
        by_cases hc : (j' < k' ∧ wo.1 j' = 0) ∨ k' = j'
        · have hc' : wo.1 j' = 0 := by
            rcases hc with hc | hc
            · exact hc.2
            · exact absurd hc (ne_of_gt hjk)
          rw [if_pos hc, Delta_gt oH oB δ αH αB UH UB _ _ hjk]
          rw [if_neg]
          intro hp
          apply ho (wi, po)
          simp only [fout0]
          congr 2
          refine Subtype.ext (funext fun r => ?_)
          show wo.1 r = wi.1 r
          rcases lt_trichotomy r j' with hr | hr | hr
          · exact hp.1 r hr
          · subst hr; rw [hc', wi.2 r le_rfl]
          · rw [hp.2 r hr, wi.2 r hr.le]
        · rw [if_neg hc]
      · exact absurd rfl (hi (wi, pi))
    · rw [if_neg hkj]

lemma blk_Delta0_diag_le (j : Fin J) :
    ‖blkKJ (Delta0 J oH oB δ αH αB UH UB) j j‖ ≤
      ‖Yd oH oB UH UB (kappa δ αH) (betaP δ αB)‖ := by
  apply block_norm_le (fin j) (fin j) (fin_inj j) (fin_inj j)
  · rintro w p'' w' p
    simp only [blkKJ, Delta0, fin, true_and, if_true, or_true, Yd, Matrix.of_apply]
    rw [Delta_eq oH oB δ αH αB UH UB ⟨j, w, p''⟩ ⟨j, w', p⟩ rfl]
    by_cases hw : w = w'
    · subst hw; simp
    · have : ¬ (w.1 = w'.1) := fun h => hw (Subtype.ext h)
      simp [hw, this]
  · rintro ⟨k', wo, po⟩ ⟨j', wi, pi⟩ hor
    simp only [blkKJ]
    by_cases hkj : k' = j ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := hkj
      rcases hor with ho | hi
      · exact absurd rfl (ho (wo, po))
      · exact absurd rfl (hi (wi, pi))
    · rw [if_neg hkj]

end Blocks

/-! ### Explicit entries of `G` -/

section GEntries2

variable (oH : AH) (oB : AB) (κ β : ℝ)

/-- `|0⟩_{A_H} ⊗ I_S`. -/
def Eh : Matrix (Priv AH AB ι m) ι ℂ := fmat (fun y : ι => (.inl (oH, y) : Priv AH AB ι m))
/-- `|0⟩_{A_B}|0⟩_E ⊗ I_S` into the `z` register. -/
def Ez : Matrix (Priv AH AB ι m) ι ℂ :=
  fmat (fun y : ι => (.inr (.inl (oB, 0, y)) : Priv AH AB ι m))
/-- `|0⟩_{A_B}|0⟩_E ⊗ I_S` into the `b` register. -/
def Eb : Matrix (Priv AH AB ι m) ι ℂ :=
  fmat (fun y : ι => (.inr (.inr (oB, 0, y)) : Priv AH AB ι m))

lemma fmat_disj {Y T U : Type} [Fintype Y] [DecidableEq Y] [DecidableEq T] [DecidableEq U]
    (f : T → Y) (g : U → Y) (h : ∀ a b, f a ≠ g b) : (fmat f)ᴴ * fmat g = 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fmat, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro y _
  by_cases h1 : y = f a
  · subst h1; rw [if_neg (h a b)]; simp
  · simp [h1]

lemma Eh_iso : (Eh (AB := AB) (ι := ι) (m := m) oH)ᴴ * Eh (AB := AB) (ι := ι) (m := m) oH = 1 :=
  fmat_isometry _ (fun a b h => by simpa using h)
lemma Ez_iso : (Ez (AH := AH) (ι := ι) (m := m) oB)ᴴ * Ez (AH := AH) (ι := ι) (m := m) oB = 1 :=
  fmat_isometry _ (fun a b h => by simpa using h)
lemma Eb_iso : (Eb (AH := AH) (ι := ι) (m := m) oB)ᴴ * Eb (AH := AH) (ι := ι) (m := m) oB = 1 :=
  fmat_isometry _ (fun a b h => by simpa using h)
lemma Eh_Ez : (Eh (AB := AB) (ι := ι) (m := m) oH)ᴴ * Ez (AH := AH) (ι := ι) (m := m) oB = 0 :=
  fmat_disj _ _ (fun a b h => by simp at h)
lemma Ez_Eh : (Ez (AH := AH) (ι := ι) (m := m) oB)ᴴ * Eh (AB := AB) (ι := ι) (m := m) oH = 0 :=
  fmat_disj _ _ (fun a b h => by simp at h)
lemma Eh_Eb : (Eh (AB := AB) (ι := ι) (m := m) oH)ᴴ * Eb (AH := AH) (ι := ι) (m := m) oB = 0 :=
  fmat_disj _ _ (fun a b h => by simp at h)
lemma Eb_Eh : (Eb (AH := AH) (ι := ι) (m := m) oB)ᴴ * Eh (AB := AB) (ι := ι) (m := m) oH = 0 :=
  fmat_disj _ _ (fun a b h => by simp at h)

/-- `C = G|_{s → priv}`. -/
noncomputable def Cm : Matrix (Priv AH AB ι m) ι ℂ :=
  Matrix.of fun p y => Gmat oH oB κ β (.inr p) (.inl (0, y))

/-- `R_0 = G|_{priv → s}`. -/
noncomputable def R0m : Matrix ι (Priv AH AB ι m) ℂ :=
  Matrix.of fun y p => Gmat oH oB κ β (.inl (0, y)) (.inr p)

lemma Cm_eq : Cm (ι := ι) (m := m) oH oB κ β =
    Mmat κ β 1 0 • Eh oH + Mmat κ β 2 0 • Ez oB := by
  ext p y
  rcases p with ⟨a, x⟩ | ⟨b, f, x⟩ | ⟨b, f, x⟩
  all_goals simp [Cm, Gmat, Gvec, Pi.single_apply, Fin.sum_univ_three, Eh, Ez, fmat]
  all_goals (try (split_ifs <;> simp_all))
  all_goals aesop

lemma R0m_eq : R0m (ι := ι) (m := m) oH oB κ β =
    Mmat κ β 0 1 • (Eh oH)ᴴ + Mmat κ β 0 2 • (Eb oB)ᴴ := by
  ext y p
  rcases p with ⟨a, x⟩ | ⟨b, f, x⟩ | ⟨b, f, x⟩
  all_goals simp [R0m, Gmat, Gvec, Pi.single_apply, Fin.sum_univ_three, Eh, Eb, fmat,
    Matrix.conjTranspose_apply]
  all_goals (try (split_ifs <;> simp_all))
  all_goals aesop

end GEntries2

/-! ### Norm bounds for the middle factors -/

section YNorms

open scoped Kronecker

lemma two_iso_norm {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (E1 E2 : Matrix P Q ℂ) (h1 : E1ᴴ * E1 = 1) (h2 : E2ᴴ * E2 = 1) (h12 : E1ᴴ * E2 = 0)
    (h21 : E2ᴴ * E1 = 0) (a b : ℂ) :
    ‖a • E1 + b • E2‖ ≤ Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  apply psd_norm_le _ _ (by positivity)
  have hG : (a • E1 + b • E2)ᴴ * (a • E1 + b • E2) = ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) • 1 := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1, h2, h12, h21, smul_zero,
      add_zero, zero_add]
    rw [← add_smul]
    congr 1
    have ha : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, RCLike.mul_conj]; push_cast; rfl
    have hb : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, RCLike.mul_conj]; push_cast; rfl
    rw [ha, hb]; push_cast; ring
  rw [hG, sub_self]
  exact Matrix.PosSemidef.zero

variable (oH : AH) (oB : AB)

lemma omega_norm (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) (hUHh : UH.IsHermitian)
    (hUH2 : UH * UH = 1) (hUB : unitary UB) : ‖omega UH UB‖ ≤ 1 :=
  unitary_norm_le _ (omega_unitary UH UB hUHh hUH2 hUB)

lemma Cm_norm (κ β : ℝ) : ‖Cm (ι := ι) (m := m) oH oB κ β‖ ≤
    Real.sqrt (‖Mmat κ β 1 0‖ ^ 2 + ‖Mmat κ β 2 0‖ ^ 2) := by
  rw [Cm_eq]
  exact two_iso_norm _ _ (Eh_iso oH) (Ez_iso oB) (Eh_Ez oH oB) (Ez_Eh oH oB) _ _

lemma R0m_norm (κ β : ℝ) : ‖R0m (ι := ι) (m := m) oH oB κ β‖ ≤
    Real.sqrt (‖Mmat κ β 0 1‖ ^ 2 + ‖Mmat κ β 0 2‖ ^ 2) := by
  rw [← Matrix.l2_opNorm_conjTranspose, R0m_eq]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose]
  have := two_iso_norm _ _ (Eh_iso (AB := AB) (ι := ι) (m := m) oH) (Eb_iso (AH := AH) oB)
    (Eh_Eb oH oB) (Eb_Eh oH oB) (star (Mmat κ β 0 1)) (star (Mmat κ β 0 2))
  simpa using this

/-- `R_1 = (1 − |0⟩⟨0|_E) G|_{priv → E ⊗ S}`. -/
noncomputable def R1m (κ β : ℝ) : Matrix (Lab m × ι) (Priv AH AB ι m) ℂ :=
  Matrix.of fun ey p => if ey.1 ≠ 0 then Gmat oH oB κ β (.inl ey) (.inr p) else 0

lemma R1m_norm (κ β : ℝ) (hG : unitary (Gmat (ι := ι) (m := m) oH oB κ β)) :
    ‖R1m (ι := ι) (m := m) oH oB κ β‖ ≤ 1 := by
  set D : Matrix (Lab m × ι) (Lab m × ι) ℂ :=
    Matrix.diagonal (fun ey => if ey.1 ≠ 0 then 1 else 0) with hD
  set X : Matrix (Lab m × ι) (Priv AH AB ι m) ℂ :=
    Matrix.of fun ey p => Gmat oH oB κ β (.inl ey) (.inr p) with hXdef
  have hX := blk_eq (Gmat (ι := ι) (m := m) oH oB κ β)
    (Sum.inl : (Lab m × ι) → (Lab m × ι) ⊕ Priv AH AB ι m)
    (Sum.inr : Priv AH AB ι m → (Lab m × ι) ⊕ Priv AH AB ι m)
  have hXn : ‖X‖ ≤ 1 := by
    have h1 : ‖(fmat (Sum.inl : (Lab m × ι) → (Lab m × ι) ⊕ Priv AH AB ι m))ᴴ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact isometry_norm_le' _ (fmat_isometry _ Sum.inl_injective)
    have h2 : ‖fmat (Sum.inr : Priv AH AB ι m → (Lab m × ι) ⊕ Priv AH AB ι m)‖ ≤ 1 :=
      isometry_norm_le' _ (fmat_isometry _ Sum.inr_injective)
    have h3 := unitary_norm_le _ hG
    have hXe : X = fun a b => Gmat (ι := ι) (m := m) oH oB κ β (Sum.inl a) (Sum.inr b) := rfl
    rw [hXe, ← hX]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
    calc _ ≤ (1 : ℝ) * 1 * 1 := by gcongr
      _ = 1 := by ring
  have hDn : ‖D‖ ≤ 1 := by
    rw [hD, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    split_ifs <;> simp
  have hfac : R1m (ι := ι) (m := m) oH oB κ β = D * X := by
    ext ey p
    simp only [R1m, Matrix.of_apply, hD, hXdef, Matrix.diagonal_mul]
    split_ifs <;> simp
  rw [hfac]
  calc ‖D * X‖ ≤ ‖D‖ * ‖X‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * 1 := by gcongr
    _ = 1 := by ring

variable (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι))

/-- `I_E ⊗ C`. -/
noncomputable def K1 (κ β : ℝ) : Matrix (Lab m × Priv AH AB ι m) (Lab m × ι) ℂ :=
  (1 : Matrix (Lab m) (Lab m) ℂ) ⊗ₖ Cm (ι := ι) (m := m) oH oB κ β

noncomputable def P1 (κ β : ℝ) : Matrix (Lab m × Priv AH AB ι m) (Priv AH AB ι m) ℂ :=
  K1 (ι := ι) (m := m) oH oB κ β * R1m (ι := ι) (m := m) oH oB κ β

noncomputable def Q1 (κ β : ℝ) : Matrix (Lab m × Priv AH AB ι m) (Priv AH AB ι m) ℂ :=
  P1 (ι := ι) (m := m) oH oB κ β * omega UH UB

noncomputable def P0 (κ β : ℝ) : Matrix (Priv AH AB ι m) (Priv AH AB ι m) ℂ :=
  Cm (ι := ι) (m := m) oH oB κ β * R0m (ι := ι) (m := m) oH oB κ β

noncomputable def Q0 (κ β : ℝ) : Matrix (Priv AH AB ι m) (Priv AH AB ι m) ℂ :=
  P0 (ι := ι) (m := m) oH oB κ β * omega UH UB

lemma Y1_eq (κ β : ℝ) (n : ℕ) :
    Y1 oH oB UH UB κ β n = (Mmat κ β 0 0 ^ n) • Q1 oH oB UH UB κ β := by
  ext ⟨e, p''⟩ p
  have hin : ∀ p', P1 (ι := ι) (m := m) oH oB κ β (e, p'') p' = if e ≠ 0 then
      ∑ y, Gmat oH oB κ β (.inr p'') (.inl (0, y)) * Gmat oH oB κ β (.inl (e, y)) (.inr p')
      else 0 := by
    intro p'
    unfold P1
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single e]
    · simp only [K1, Cm, R1m, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
        if_true, one_mul]
      by_cases he : e = 0
      · simp [he]
      · simp [he]
    · intro e' _ he'
      apply Finset.sum_eq_zero; intro y _
      simp only [K1, Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [if_neg (Ne.symm he')]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [Y1, Q1, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp_rw [hin]
  by_cases he : e = 0
  · simp [he]
  · simp only [he, ne_eq, not_false_eq_true, if_true]

lemma Y0_eq (κ β : ℝ) (n : ℕ) :
    Y0 oH oB UH UB κ β n = (Mmat κ β 0 0 ^ n) • Q0 oH oB UH UB κ β := by
  ext p'' p
  simp only [Y0, Q0, P0, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Cm, R0m]

lemma Y1_norm (κ β : ℝ) (n : ℕ) (hG : unitary (Gmat (ι := ι) (m := m) oH oB κ β))
    (hUHh : UH.IsHermitian) (hUH2 : UH * UH = 1) (hUB : unitary UB) :
    ‖Y1 oH oB UH UB κ β n‖ ≤
      ‖Mmat κ β 0 0‖ ^ n * Real.sqrt (‖Mmat κ β 1 0‖ ^ 2 + ‖Mmat κ β 2 0‖ ^ 2) := by
  rw [Y1_eq, norm_smul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hK : ‖K1 (ι := ι) (m := m) oH oB κ β‖ ≤
      Real.sqrt (‖Mmat κ β 1 0‖ ^ 2 + ‖Mmat κ β 2 0‖ ^ 2) := by
    unfold K1; exact (kron1_norm _).trans (Cm_norm oH oB κ β)
  have hP : ‖P1 (ι := ι) (m := m) oH oB κ β‖ ≤
      ‖K1 (ι := ι) (m := m) oH oB κ β‖ * ‖R1m (ι := ι) (m := m) oH oB κ β‖ := by
    unfold P1; exact Matrix.l2_opNorm_mul _ _
  have hQ : ‖Q1 oH oB UH UB κ β‖ ≤ ‖P1 (ι := ι) (m := m) oH oB κ β‖ * ‖omega UH UB‖ := by
    unfold Q1; exact Matrix.l2_opNorm_mul _ _
  have hR := R1m_norm oH oB κ β hG
  have hO := omega_norm UH UB hUHh hUH2 hUB
  calc ‖Q1 oH oB UH UB κ β‖ ≤ ‖K1 (ι := ι) (m := m) oH oB κ β‖ *
        ‖R1m (ι := ι) (m := m) oH oB κ β‖ * ‖omega UH UB‖ :=
        hQ.trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
    _ ≤ Real.sqrt (‖Mmat κ β 1 0‖ ^ 2 + ‖Mmat κ β 2 0‖ ^ 2) * 1 * 1 := by gcongr
    _ = _ := by ring

lemma Y0_norm (κ β : ℝ) (n : ℕ) (hUHh : UH.IsHermitian) (hUH2 : UH * UH = 1)
    (hUB : unitary UB) :
    ‖Y0 oH oB UH UB κ β n‖ ≤
      ‖Mmat κ β 0 0‖ ^ n * (Real.sqrt (‖Mmat κ β 1 0‖ ^ 2 + ‖Mmat κ β 2 0‖ ^ 2) *
        Real.sqrt (‖Mmat κ β 0 1‖ ^ 2 + ‖Mmat κ β 0 2‖ ^ 2)) := by
  rw [Y0_eq, norm_smul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hP : ‖P0 (ι := ι) (m := m) oH oB κ β‖ ≤
      ‖Cm (ι := ι) (m := m) oH oB κ β‖ * ‖R0m (ι := ι) (m := m) oH oB κ β‖ := by
    unfold P0; exact Matrix.l2_opNorm_mul _ _
  have hQ : ‖Q0 oH oB UH UB κ β‖ ≤ ‖P0 (ι := ι) (m := m) oH oB κ β‖ * ‖omega UH UB‖ := by
    unfold Q0; exact Matrix.l2_opNorm_mul _ _
  have hC := Cm_norm (ι := ι) (m := m) oH oB κ β
  have hR := R0m_norm (ι := ι) (m := m) oH oB κ β
  have hO := omega_norm UH UB hUHh hUH2 hUB
  calc ‖Q0 oH oB UH UB κ β‖ ≤ ‖Cm (ι := ι) (m := m) oH oB κ β‖ *
        ‖R0m (ι := ι) (m := m) oH oB κ β‖ * ‖omega UH UB‖ :=
        hQ.trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
    _ ≤ Real.sqrt (‖Mmat κ β 1 0‖ ^ 2 + ‖Mmat κ β 2 0‖ ^ 2) *
          Real.sqrt (‖Mmat κ β 0 1‖ ^ 2 + ‖Mmat κ β 0 2‖ ^ 2) * 1 := by gcongr
    _ = _ := by ring

end YNorms

/-! ### Scalars -/

section Scalars

variable (κ β : ℝ)

lemma muP_nonneg : 0 ≤ muP κ β := by unfold muP; positivity

lemma M00_eq : Mmat κ β 0 0 = ((dP (muP κ β) : ℝ) : ℂ) := by
  have h : (1 + muP κ β) ≠ 0 := by have := muP_nonneg κ β; linarith
  simp [Mmat, dP]
  field_simp

lemma M10_eq : Mmat κ β 1 0 = ((2 * κ / (1 + muP κ β) : ℝ) : ℂ) := by
  have h : (1 + muP κ β) ≠ 0 := by have := muP_nonneg κ β; linarith
  simp [Mmat]
  field_simp

lemma M20_eq : Mmat κ β 2 0 = ((2 * β / (1 + muP κ β) : ℝ) : ℂ) := by
  have h : (1 + muP κ β) ≠ 0 := by have := muP_nonneg κ β; linarith
  simp [Mmat]
  field_simp

lemma M01_eq : Mmat κ β 0 1 = ((-2 * κ / (1 + muP κ β) : ℝ) : ℂ) * Complex.I := by
  have h : (1 + muP κ β) ≠ 0 := by have := muP_nonneg κ β; linarith
  simp [Mmat]
  field_simp
  try ring

lemma M02_eq : Mmat κ β 0 2 = ((2 * β / (1 + muP κ β) : ℝ) : ℂ) := by
  have h : (1 + muP κ β) ≠ 0 := by have := muP_nonneg κ β; linarith
  simp [Mmat]
  field_simp

lemma theta_eq : thetaP (muP κ β) = 4 * muP κ β / (1 + muP κ β) ^ 2 := by
  have h : (1 + muP κ β) ≠ 0 := by have := muP_nonneg κ β; linarith
  unfold thetaP dP
  field_simp
  ring

lemma sq10_20 : ‖Mmat κ β 1 0‖ ^ 2 + ‖Mmat κ β 2 0‖ ^ 2 = thetaP (muP κ β) := by
  have h : (1 + muP κ β) ≠ 0 := by have := muP_nonneg κ β; linarith
  rw [M10_eq, M20_eq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, theta_eq]
  unfold muP at *
  field_simp
  ring

lemma sq01_02 : ‖Mmat κ β 0 1‖ ^ 2 + ‖Mmat κ β 0 2‖ ^ 2 = thetaP (muP κ β) := by
  have h : (1 + muP κ β) ≠ 0 := by have := muP_nonneg κ β; linarith
  rw [M01_eq, M02_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, theta_eq]
  unfold muP at *
  field_simp
  ring

lemma theta_nonneg : 0 ≤ thetaP (muP κ β) := by
  rw [theta_eq]; have := muP_nonneg κ β; positivity

lemma dP_nonneg (h : muP κ β ≤ 1) : 0 ≤ dP (muP κ β) := by
  unfold dP; have := muP_nonneg κ β; apply div_nonneg <;> linarith

lemma one_sub_dP : 1 - dP (muP κ β) = 2 * muP κ β / (1 + muP κ β) := by
  have h : (1 + muP κ β) ≠ 0 := by have := muP_nonneg κ β; linarith
  unfold dP; field_simp; ring

lemma one_sub_dP_le (h : muP κ β ≤ 1) : 1 - dP (muP κ β) ≤ thetaP (muP κ β) := by
  rw [one_sub_dP, theta_eq]
  have h0 := muP_nonneg κ β
  have hp : 0 < 1 + muP κ β := by linarith
  rw [div_le_div_iff₀ hp (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg h0 hp.le) (sub_nonneg.mpr h)]

end Scalars

/-! ### The diagonal perturbation -/

section Diag

variable (oH : AH) (oB : AB) (κ β : ℝ)

lemma sum_and_eq {ι : Type} [Fintype ι] [DecidableEq ι] (P : Prop) [Decidable P] (x' : ι)
    (F : ι → ℂ) : (∑ x1, if P ∧ x' = x1 then F x1 else 0) = if P then F x' else 0 := by
  by_cases hP : P <;> simp [hP]

lemma sum_and_and_eq {ι : Type} [Fintype ι] [DecidableEq ι] (P Q : Prop) [Decidable P]
    [Decidable Q] (x' : ι) (F : ι → ℂ) :
    (∑ x1, if P ∧ Q ∧ x' = x1 then F x1 else 0) = if P ∧ Q then F x' else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- `κ|0⟩_{A_H} + β|0⟩|0⟩_z`. -/
noncomputable def Cv : Matrix (Priv AH AB ι m) ι ℂ :=
  (κ : ℂ) • Eh (AB := AB) (ι := ι) (m := m) oH + (β : ℂ) • Ez (AH := AH) (ι := ι) (m := m) oB

/-- `−iκ⟨0|_{A_H} + β⟨0|⟨0|_b`. -/
noncomputable def Rv : Matrix ι (Priv AH AB ι m) ℂ :=
  (-(Complex.I * κ)) • (Eh (AB := AB) (ι := ι) (m := m) oH)ᴴ +
    (β : ℂ) • (Eb (AH := AH) (ι := ι) (m := m) oB)ᴴ

lemma Dm_eq : G11 (Gmat (ι := ι) (m := m) oH oB κ β) - G11 (Gmat (ι := ι) (m := m) oH oB 0 0) =
    ((2 / (1 + muP κ β) : ℝ) : ℂ) • (Cv (ι := ι) (m := m) oH oB κ β * Rv (ι := ι) (m := m) oH oB κ β) := by
  have h : (1 + muP κ β) ≠ 0 := by have := muP_nonneg κ β; linarith
  have hC : (1 + ((muP κ β : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast h
  have hC' : (1 + (κ : ℂ) ^ 2 + (β : ℂ) ^ 2) ≠ 0 := by
    have : (1 + (κ : ℂ) ^ 2 + (β : ℂ) ^ 2) = ((1 + muP κ β : ℝ) : ℂ) := by simp [muP]; ring
    rw [this]; exact_mod_cast h
  have h00 : muP 0 0 = 0 := by simp [muP]
  have hm : ((muP κ β : ℝ) : ℂ) = (κ : ℂ) ^ 2 + (β : ℂ) ^ 2 := by simp [muP]
  have hc3 : (1 + ((κ : ℂ) ^ 2 + (β : ℂ) ^ 2))⁻¹ * (1 + ((κ : ℂ) ^ 2 + (β : ℂ) ^ 2)) = 1 := by
    rw [← hm]; exact inv_mul_cancel₀ hC
  ext p'' p'
  rcases p'' with ⟨a, x⟩ | ⟨b, f, x⟩ | ⟨b, f, x⟩ <;>
    rcases p' with ⟨a', x'⟩ | ⟨b', f', x'⟩ | ⟨b', f', x'⟩
  all_goals simp [G11, Gmat, Gvec, Pi.single_apply, Fin.sum_univ_three, Mmat, Eh, Ez, Eb, fmat,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, Cv, Rv]
  all_goals simp only [sum_and_eq, sum_and_and_eq]
  all_goals (by_cases hxx : x = x' <;> simp [hxx])
  all_goals simp only [@eq_comm _ oH, @eq_comm _ oB, @eq_comm _ (0 : Lab m), h00]
  all_goals (split_ifs <;> (first
     | rfl
     | (simp; done)
     | ring1
     | (simp only [Complex.ofReal_zero, add_zero, inv_one, mul_one]; rw [hm];
        linear_combination Complex.I * hc3)
     | (simp only [Complex.ofReal_zero, add_zero, inv_one, mul_one]; rw [hm];
        linear_combination (-1 : ℂ) * hc3)
     | (norm_num; rw [hm]; linear_combination Complex.I * hc3)
     | (norm_num; rw [hm]; linear_combination (-1 : ℂ) * hc3)))

lemma Cv_norm : ‖Cv (ι := ι) (m := m) oH oB κ β‖ ≤ Real.sqrt (muP κ β) := by
  unfold Cv
  have := two_iso_norm _ _ (Eh_iso (AB := AB) (ι := ι) (m := m) oH) (Ez_iso (AH := AH) oB)
    (Eh_Ez oH oB) (Ez_Eh oH oB) (κ : ℂ) (β : ℂ)
  have e : ‖(κ : ℂ)‖ ^ 2 + ‖(β : ℂ)‖ ^ 2 = muP κ β := by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    rfl
  rwa [e] at this

lemma Rv_norm : ‖Rv (ι := ι) (m := m) oH oB κ β‖ ≤ Real.sqrt (muP κ β) := by
  rw [← Matrix.l2_opNorm_conjTranspose]
  unfold Rv
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose]
  have := two_iso_norm _ _ (Eh_iso (AB := AB) (ι := ι) (m := m) oH) (Eb_iso (AH := AH) oB)
    (Eh_Eb oH oB) (Eb_Eh oH oB) (star (-(Complex.I * κ))) (star (β : ℂ))
  have e : ‖star (-(Complex.I * (κ : ℂ)))‖ ^ 2 + ‖star (β : ℂ)‖ ^ 2 = muP κ β := by
    rw [norm_star, norm_star, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    rfl
  rwa [e] at this

lemma Yd_norm (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) (hUHh : UH.IsHermitian)
    (hUH2 : UH * UH = 1) (hUB : unitary UB) :
    ‖Yd oH oB UH UB κ β‖ ≤ 1 - dP (muP κ β) := by
  have hY : Yd oH oB UH UB κ β = (G11 (Gmat (ι := ι) (m := m) oH oB κ β) -
      G11 (Gmat (ι := ι) (m := m) oH oB 0 0)) * omega UH UB := by
    ext p'' p
    simp [Yd, G11, Matrix.mul_apply, Matrix.sub_apply]
  rw [hY, Dm_eq, one_sub_dP]
  have hμ := muP_nonneg κ β
  have hO := omega_norm UH UB hUHh hUH2 hUB
  have hCv := Cv_norm (ι := ι) (m := m) oH oB κ β
  have hRv := Rv_norm (ι := ι) (m := m) oH oB κ β
  have hs : Real.sqrt (muP κ β) * Real.sqrt (muP κ β) = muP κ β := Real.mul_self_sqrt hμ
  calc ‖((2 / (1 + muP κ β) : ℝ) : ℂ) • (Cv (ι := ι) (m := m) oH oB κ β *
        Rv (ι := ι) (m := m) oH oB κ β) * omega UH UB‖
      ≤ ‖((2 / (1 + muP κ β) : ℝ) : ℂ) • (Cv (ι := ι) (m := m) oH oB κ β *
          Rv (ι := ι) (m := m) oH oB κ β)‖ * ‖omega UH UB‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (2 / (1 + muP κ β) * (Real.sqrt (muP κ β) * Real.sqrt (muP κ β))) * 1 := by
        gcongr
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        gcongr
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hCv hRv (norm_nonneg _) (Real.sqrt_nonneg _))
    _ = 2 * muP κ β / (1 + muP κ β) := by rw [hs]; ring

end Diag

/-! ## Proposition A.2 -/

section DirectSum

lemma norm_le_of_vec {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq m]
    (A : Matrix m n ℂ) (τ : ℝ) (hτ : 0 ≤ τ)
    (h : ∀ v : n → ℂ, ∑ o, ‖(A *ᵥ v) o‖ ^ 2 ≤ τ * ∑ i, ‖v i‖ ^ 2) : ‖A‖ ≤ Real.sqrt τ := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg τ)
  intro x
  have hx : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) x‖ ^ 2 ≤
      (Real.sqrt τ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hτ, EuclideanSpace.norm_sq_eq]
    have := h (WithLp.ofLp x)
    simpa using this
  have h0 : 0 ≤ Real.sqrt τ * ‖x‖ := mul_nonneg (Real.sqrt_nonneg τ) (norm_nonneg x)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).mp hx

lemma mulVec_sq_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (v : n → ℂ) :
    ∑ o, ‖(A *ᵥ v) o‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

/-- A matrix whose rows each meet at most one input block has norm at most the
maximal norm of its block columns. -/
lemma direct_sum_norm {K B : Type} [Fintype K] [DecidableEq K] [Fintype B] [DecidableEq B]
    (blk : K → B) (S : Matrix K K ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hS : ∀ o i i', S o i ≠ 0 → S o i' ≠ 0 → blk i = blk i')
    (hb : ∀ b, ‖S * Matrix.diagonal (fun i => if blk i = b then (1 : ℂ) else 0)‖ ≤ M) :
    ‖S‖ ≤ M := by
  set P : B → Matrix K K ℂ := fun b => Matrix.diagonal (fun i => if blk i = b then (1 : ℂ) else 0)
    with hP
  have hM2 : Real.sqrt (M ^ 2) = M := Real.sqrt_sq hM
  rw [← hM2]
  apply norm_le_of_vec _ _ (by positivity)
  intro v
  -- each output coordinate comes from a single block
  have hrow : ∀ o, ‖(S *ᵥ v) o‖ ^ 2 ≤ ∑ b, ‖((S * P b) *ᵥ v) o‖ ^ 2 := by
    intro o
    by_cases hz : ∃ i, S o i ≠ 0
    · obtain ⟨i0, hi0⟩ := hz
      have heq : (S *ᵥ v) o = ((S * P (blk i0)) *ᵥ v) o := by
        simp only [Matrix.mulVec, dotProduct, hP, Matrix.mul_diagonal]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : S o i = 0
        · simp [hi]
        · have := hS o i0 i hi0 hi
          simp [this]
      rw [heq]
      exact Finset.single_le_sum (f := fun b => ‖((S * P b) *ᵥ v) o‖ ^ 2)
        (fun b _ => by positivity) (Finset.mem_univ _)
    · push Not at hz
      have : (S *ᵥ v) o = 0 := by simp [Matrix.mulVec, dotProduct, hz]
      rw [this, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  have hblock : ∀ b, ∑ o, ‖((S * P b) *ᵥ v) o‖ ^ 2 ≤ M ^ 2 * ∑ i, ‖(P b *ᵥ v) i‖ ^ 2 := by
    intro b
    have e : (S * P b) *ᵥ v = (S * P b) *ᵥ (P b *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      congr 2
      simp only [hP, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; split_ifs <;> simp
    rw [e]
    refine (mulVec_sq_le _ _).trans ?_
    gcongr
    exact hb b
  have hsplit : ∑ b, ∑ i, ‖(P b *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hP, Matrix.mulVec_diagonal]
    rw [Finset.sum_eq_single (blk i)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc ∑ o, ‖(S *ᵥ v) o‖ ^ 2 ≤ ∑ o, ∑ b, ‖((S * P b) *ᵥ v) o‖ ^ 2 := Finset.sum_le_sum fun o _ => hrow o
    _ = ∑ b, ∑ o, ‖((S * P b) *ᵥ v) o‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ b, M ^ 2 * ∑ i, ‖(P b *ᵥ v) i‖ ^ 2 := Finset.sum_le_sum fun b _ => hblock b
    _ = M ^ 2 * ∑ i, ‖v i‖ ^ 2 := by rw [← Finset.mul_sum, hsplit]

end DirectSum

section Shift

/-- The part of `X` mapping `K_j` to `K_{j+s}`. -/
def shiftPart (X : Op (KIdx J m AH AB ι)) (s : ℕ) : Op (KIdx J m AH AB ι) :=
  fun o i => if o.1.val = i.1.val + s then X o i else 0

lemma sum_shiftPart (X : Op (KIdx J m AH AB ι)) (hX : ∀ o i, o.1 < i.1 → X o i = 0) :
    ∑ s : Fin J, shiftPart X s.val = X := by
  ext o i
  rw [Matrix.sum_apply]
  simp only [shiftPart]
  by_cases h : o.1 < i.1
  · rw [hX o i h]; simp
  · have hle : i.1.val ≤ o.1.val := Fin.le_iff_val_le_val.mp (not_lt.mp h)
    rw [Finset.sum_eq_single ⟨o.1.val - i.1.val, by have := o.1.isLt; omega⟩]
    · simp only [if_pos (show o.1.val = i.1.val + (o.1.val - i.1.val) by omega)]
    · intro b _ hb
      rw [if_neg]
      intro e; apply hb; ext; simp only; omega
    · intro hh; exact absurd (Finset.mem_univ _) hh

lemma blkKJ_eq_proj (X : Op (KIdx J m AH AB ι)) (k j : Fin J) :
    blkKJ X k j = Matrix.diagonal (fun o : KIdx J m AH AB ι => if o.1 = k then (1 : ℂ) else 0) * X *
      Matrix.diagonal (fun i : KIdx J m AH AB ι => if i.1 = j then (1 : ℂ) else 0) := by
  ext o i
  simp only [blkKJ, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h1 : o.1 = k <;> by_cases h2 : i.1 = j <;>
    simp only [h1, h2, and_true, true_and, and_false, false_and, if_true, if_false, mul_one,
      one_mul, mul_zero, zero_mul, eq_self_iff_true]

lemma diag01_norm {n : Type} [Fintype n] [DecidableEq n] (P : n → Prop) [DecidablePred P] :
    ‖Matrix.diagonal (fun i => if P i then (1 : ℂ) else 0)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  split_ifs <;> simp

lemma blkKJ_norm_le (X : Op (KIdx J m AH AB ι)) (k j : Fin J) : ‖blkKJ X k j‖ ≤ ‖X‖ := by
  rw [blkKJ_eq_proj]
  calc _ ≤ ‖Matrix.diagonal (fun o : KIdx J m AH AB ι => if o.1 = k then (1 : ℂ) else 0)‖ * ‖X‖ *
        ‖Matrix.diagonal (fun i : KIdx J m AH AB ι => if i.1 = j then (1 : ℂ) else 0)‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖X‖ * 1 := by gcongr <;> exact diag01_norm _
    _ = ‖X‖ := by ring

lemma shiftPart_norm (X : Op (KIdx J m AH AB ι)) (s : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ j k : Fin J, k.val = j.val + s → ‖blkKJ X k j‖ ≤ M) : ‖shiftPart X s‖ ≤ M := by
  apply direct_sum_norm (fun o : KIdx J m AH AB ι => o.1) _ M hM
  · intro o i i' h1 h2
    simp only [shiftPart] at h1 h2
    split_ifs at h1 h2 with e1 e2 <;>
      first | (ext; omega) | exact absurd rfl h1 | exact absurd rfl h2
  · intro j
    by_cases hj : j.val + s < J
    · have heq : shiftPart X s * Matrix.diagonal (fun i : KIdx J m AH AB ι =>
          if i.1 = j then (1 : ℂ) else 0) = blkKJ X ⟨j.val + s, hj⟩ j := by
        ext o i
        simp only [shiftPart, blkKJ, Matrix.mul_diagonal]
        by_cases h2 : i.1 = j
        · subst h2
          by_cases h1 : o.1.val = i.1.val + s
          · have : o.1 = ⟨i.1.val + s, hj⟩ := Fin.ext h1
            simp [h1, this]
          · have : o.1 ≠ ⟨i.1.val + s, hj⟩ := fun e => h1 (by rw [e])
            simp [h1, this]
        · simp [h2]
      rw [heq]
      exact hb j _ rfl
    · have heq : shiftPart X s * Matrix.diagonal (fun i : KIdx J m AH AB ι =>
          if i.1 = j then (1 : ℂ) else 0) = 0 := by
        ext o i
        simp only [shiftPart, Matrix.mul_diagonal, Matrix.zero_apply]
        by_cases h2 : i.1 = j
        · subst h2
          rw [if_neg]; · simp
          intro e; have := o.1.isLt; omega
        · simp [h2]
      rw [heq, norm_zero]; exact hM

end Shift

section Letters

variable (oH : AH) (oB : AB) (δ αH αB : ℝ) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι))

lemma S11zero_ne (o i : KIdx J m AH AB ι) (h : S11zero J oH oB UH UB o i ≠ 0) :
    o.1 = i.1 ∧ o.2.1.1 = i.2.1.1 := by
  rw [S11zero_eq] at h
  simp only [BD] at h
  by_contra hc
  exact h (if_neg hc)

lemma Delta0_ne (o i : KIdx J m AH AB ι) (h : Delta0 J oH oB δ αH αB UH UB o i ≠ 0) :
    i.1 ≤ o.1 ∧ o.2.1.1 = i.2.1.1 := by
  simp only [Delta0] at h
  by_cases hc : (i.1 < o.1 ∧ o.2.1.1 i.1 = 0) ∨ o.1 = i.1
  · rw [if_pos hc] at h
    rcases hc with ⟨hlt, h0⟩ | heq
    · rw [Delta_gt oH oB δ αH αB UH UB o i hlt] at h
      by_cases hp : pcond i.1 i.2.1.1 o.2.1.1
      · refine ⟨hlt.le, funext fun r => ?_⟩
        rcases lt_trichotomy r i.1 with hr | hr | hr
        · exact hp.1 r hr
        · subst hr; rw [h0, i.2.1.2 _ le_rfl]
        · rw [hp.2 r hr, i.2.1.2 r hr.le]
      · exact absurd (if_neg hp) h
    · rw [Delta_eq oH oB δ αH αB UH UB o i heq] at h
      by_cases hw : o.2.1.1 = i.2.1.1
      · exact ⟨heq.symm.le, hw⟩
      · exact absurd (if_neg hw) h
  · exact absurd (if_neg hc) h

lemma Delta1_ne (o i : KIdx J m AH AB ι) (h : Delta1 J oH oB δ αH αB UH UB o i ≠ 0) :
    i.1 < o.1 ∧ o.2.1.1 i.1 ≠ 0 ∧ o.2.1.1 = Function.update i.2.1.1 i.1 (o.2.1.1 i.1) := by
  simp only [Delta1] at h
  by_cases hc : i.1 < o.1 ∧ o.2.1.1 i.1 ≠ 0
  · rw [if_pos hc] at h
    rw [Delta_gt oH oB δ αH αB UH UB o i hc.1] at h
    by_cases hp : pcond i.1 i.2.1.1 o.2.1.1
    · refine ⟨hc.1, hc.2, funext fun r => ?_⟩
      rcases lt_trichotomy r i.1 with hr | hr | hr
      · rw [Function.update_of_ne (ne_of_lt hr)]; exact hp.1 r hr
      · subst hr; rw [Function.update_self]
      · rw [Function.update_of_ne (ne_of_gt hr), hp.2 r hr, i.2.1.2 r hr.le]
    · exact absurd (if_neg hp) h
  · exact absurd (if_neg hc) h

/-- The three letters. -/
lemma letterOp_eq (c : Fin 3) :
    letterOp J oH oB δ αH αB UH UB c =
      if c = 0 then S11zero J oH oB UH UB else if c = 1 then Delta1 J oH oB δ αH αB UH UB
      else Delta0 J oH oB δ αH αB UH UB := rfl

lemma letter_lt (c : Fin 3) (o i : KIdx J m AH AB ι) (h : o.1 < i.1) :
    letterOp J oH oB δ αH αB UH UB c o i = 0 := by
  rw [letterOp_eq]
  split_ifs
  · by_contra hc; exact absurd (S11zero_ne oH oB UH UB o i hc).1 (ne_of_lt h)
  · by_contra hc; exact absurd (Delta1_ne oH oB δ αH αB UH UB o i hc).1 (lt_asymm h)
  · by_contra hc; exact absurd (Delta0_ne oH oB δ αH αB UH UB o i hc).1 (not_le.mpr h)

/-- Support of a shifted letter. -/
lemma letter_supp (c : Fin 3) (s : ℕ) (o i : KIdx J m AH AB ι)
    (h : shiftPart (letterOp J oH oB δ αH αB UH UB c) s o i ≠ 0) :
    o.1.val = i.1.val + s ∧ (c = 0 → s = 0) ∧ (c ≠ 1 → o.2.1.1 = i.2.1.1) ∧
      (c = 1 → 0 < s ∧ o.2.1.1 i.1 ≠ 0 ∧
        o.2.1.1 = Function.update i.2.1.1 i.1 (o.2.1.1 i.1)) := by
  simp only [shiftPart] at h
  by_cases hs : o.1.val = i.1.val + s
  · rw [if_pos hs] at h
    refine ⟨hs, ?_, ?_, ?_⟩
    · intro hc; subst hc
      rw [letterOp_eq, if_pos rfl] at h
      have := (S11zero_ne oH oB UH UB o i h).1
      rw [this] at hs; omega
    · intro hc
      rw [letterOp_eq] at h
      by_cases h0 : c = 0
      · rw [if_pos h0] at h; exact (S11zero_ne oH oB UH UB o i h).2
      · rw [if_neg h0, if_neg hc] at h; exact (Delta0_ne oH oB δ αH αB UH UB o i h).2
    · intro hc; subst hc
      rw [letterOp_eq, if_neg (by decide), if_pos rfl] at h
      obtain ⟨h1, h2, h3⟩ := Delta1_ne oH oB δ αH αB UH UB o i h
      refine ⟨?_, h2, h3⟩
      have : i.1.val < o.1.val := h1
      omega
  · exact absurd (if_neg hs) h

end Letters

section Words

variable {K : Type} [Fintype K] [DecidableEq K]

/-- Ordered product `X_{n-1} ⋯ X_0`. -/
def Tw {n : ℕ} (X : Fin n → Matrix K K ℂ) : Matrix K K ℂ := (List.ofFn X).reverse.prod

lemma Tw_succ {n : ℕ} (X : Fin (n + 1) → Matrix K K ℂ) :
    Tw X = Tw (fun t => X t.succ) * X 0 := by
  simp [Tw, List.ofFn_succ, List.reverse_cons, List.prod_append]

lemma Tw_succ' {n : ℕ} (X : Fin (n + 1) → Matrix K K ℂ) :
    Tw X = X (Fin.last n) * Tw (fun t => X t.castSucc) := by
  simp only [Tw]
  rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  simp

lemma Tw_expand {n J' : ℕ} (X : Fin n → Matrix K K ℂ) (Z : Fin n → Fin J' → Matrix K K ℂ)
    (hZ : ∀ t, ∑ s, Z t s = X t) :
    Tw X = ∑ σ : Fin n → Fin J', Tw (fun t => Z t (σ t)) := by
  induction n with
  | zero => simp [Tw]
  | succ n ih =>
    rw [Tw_succ, ih (fun t => X t.succ) (fun t => Z t.succ) (fun t => hZ t.succ), ← hZ 0,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin J')).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro σ _
    rw [Tw_succ]
    simp [Fin.consEquiv]

lemma mul_ne_zero_exists {A B : Matrix K K ℂ} {o i : K} (h : (A * B) o i ≠ 0) :
    ∃ z, A o z ≠ 0 ∧ B z i ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨z, left_ne_zero_of_mul hz, right_ne_zero_of_mul hz⟩

lemma Tw_eq_zero {n : ℕ} (X : Fin n → Matrix K K ℂ) (t : Fin n) (h : X t = 0) : Tw X = 0 := by
  apply List.prod_eq_zero
  rw [List.mem_reverse, List.mem_ofFn]
  exact ⟨t, h⟩

lemma Tw_norm_le {n : ℕ} (X : Fin n → Matrix K K ℂ) (b : Fin n → ℝ) (hb : ∀ t, ‖X t‖ ≤ b t)
    [Nonempty K] : ‖Tw X‖ ≤ ∏ t, b t := by
  induction n with
  | zero =>
    simp only [Tw, List.ofFn_zero, List.reverse_nil, List.prod_nil, Finset.univ_eq_empty,
      Finset.prod_empty]
    exact le_of_eq (CStarRing.norm_one)
  | succ n ih =>
    rw [Tw_succ, Fin.prod_univ_succ]
    have h1 := ih (fun t => X t.succ) (fun t => b t.succ) (fun t => hb t.succ)
    have hb0 : 0 ≤ b 0 := le_trans (norm_nonneg _) (hb 0)
    calc ‖Tw (fun t => X t.succ) * X 0‖ ≤ ‖Tw (fun t => X t.succ)‖ * ‖X 0‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (∏ t : Fin n, b t.succ) * b 0 := by
          apply mul_le_mul h1 (hb 0) (norm_nonneg _)
          exact le_trans (norm_nonneg _) h1
      _ = b 0 * ∏ t : Fin n, b t.succ := by ring

lemma pyth {ι' : Type} [DecidableEq ι'] (A : Finset ι') (T : ι' → Matrix K K ℂ) (M : ℝ)
    (hM0 : 0 ≤ M) (hM : ∀ a ∈ A, ‖T a‖ ≤ M)
    (horth : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (T a)ᴴ * T b = 0) :
    ‖∑ a ∈ A, T a‖ ≤ Real.sqrt A.card * M := by
  have hG : (∑ a ∈ A, T a)ᴴ * (∑ a ∈ A, T a) = ∑ a ∈ A, (T a)ᴴ * T a := by
    rw [Matrix.conjTranspose_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum, Finset.sum_eq_single a]
    · intro b hb hba; exact horth a ha b hb (Ne.symm hba)
    · intro h; exact absurd ha h
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (∑ a ∈ A, T a)
  rw [hG] at h1
  have h2 : ‖∑ a ∈ A, (T a)ᴴ * T a‖ ≤ A.card * M ^ 2 := by
    calc ‖∑ a ∈ A, (T a)ᴴ * T a‖ ≤ ∑ a ∈ A, ‖(T a)ᴴ * T a‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ A, M ^ 2 := by
          apply Finset.sum_le_sum
          intro a ha
          rw [Matrix.l2_opNorm_conjTranspose_mul_self]
          have := hM a ha
          nlinarith [norm_nonneg (T a)]
      _ = A.card * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : ‖∑ a ∈ A, T a‖ ^ 2 ≤ (Real.sqrt A.card * M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3

end Words

section Orth

variable (oH : AH) (oB : AB) (δ αH αB : ℝ) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι))

/-- The term of the expansion with prescribed block increments `σ`. -/
noncomputable def Tsig {n : ℕ} (w : Fin n → Fin 3) (σ : Fin n → Fin J) : Op (KIdx J m AH AB ι) :=
  Tw (fun t => shiftPart (letterOp J oH oB δ αH αB UH UB (w t)) (σ t).val)

lemma Tsig_succ' {n : ℕ} (w : Fin (n + 1) → Fin 3) (σ : Fin (n + 1) → Fin J) :
    Tsig oH oB δ αH αB UH UB w σ =
      shiftPart (letterOp J oH oB δ αH αB UH UB (w (Fin.last n))) (σ (Fin.last n)).val *
        Tsig oH oB δ αH αB UH UB (fun t => w t.castSucc) (fun t => σ t.castSucc) := by
  unfold Tsig; rw [Tw_succ']

lemma Tsig_supp : ∀ (n : ℕ) (w : Fin n → Fin 3) (σ : Fin n → Fin J) (o i : KIdx J m AH AB ι),
    Tsig oH oB δ αH αB UH UB w σ o i ≠ 0 → o.1.val = i.1.val + ∑ t, (σ t).val := by
  intro n
  induction n with
  | zero =>
    intro w σ o i h
    simp only [Tsig, Tw, List.ofFn_zero, List.reverse_nil, List.prod_nil, Matrix.one_apply] at h
    split_ifs at h with hoi
    · subst hoi; simp
    · exact absurd rfl h
  | succ n ih =>
    intro w σ o i h
    rw [Tsig_succ'] at h
    obtain ⟨z, hz1, hz2⟩ := mul_ne_zero_exists h
    have e1 := (letter_supp oH oB δ αH αB UH UB _ _ o z hz1).1
    have e2 := ih _ _ z i hz2
    rw [Fin.sum_univ_castSucc]
    omega

lemma Tsig_orth : ∀ (n : ℕ) (w : Fin n → Fin 3) (σ σ' : Fin n → Fin J),
    (∀ t, w t ≠ 1 → σ t = σ' t) → ∀ (o i o' i' : KIdx J m AH AB ι),
    Tsig oH oB δ αH αB UH UB w σ o i ≠ 0 → Tsig oH oB δ αH αB UH UB w σ' o' i' ≠ 0 →
    o.1 = o'.1 → o.2.1.1 = o'.2.1.1 → σ = σ' := by
  intro n
  induction n with
  | zero => intro w σ σ' _ _ _ _ _ _ _ _ _; funext t; exact Fin.elim0 t
  | succ n ih =>
    intro w σ σ' hw o i o' i' h h' ho hw'
    rw [Tsig_succ'] at h h'
    obtain ⟨z, hz1, hz2⟩ := mul_ne_zero_exists h
    obtain ⟨z', hz1', hz2'⟩ := mul_ne_zero_exists h'
    obtain ⟨a1, -, a3, a4⟩ := letter_supp oH oB δ αH αB UH UB _ _ o z hz1
    obtain ⟨b1, -, b3, b4⟩ := letter_supp oH oB δ αH αB UH UB _ _ o' z' hz1'
    have hov : o.1.val = o'.1.val := by rw [ho]
    -- the last increments agree and the intermediate states agree
    have key : σ (Fin.last n) = σ' (Fin.last n) ∧ z.1 = z'.1 ∧ z.2.1.1 = z'.2.1.1 := by
      by_cases hc : w (Fin.last n) = 1
      · obtain ⟨-, c2, c3⟩ := a4 hc
        obtain ⟨-, d2, d3⟩ := b4 hc
        have hzz : z.1 = z'.1 := by
          rcases lt_trichotomy z.1 z'.1 with hlt | heq | hgt
          · exfalso
            apply d2
            rw [← hw', c3, Function.update_of_ne (ne_of_gt hlt)]
            exact z.2.1.2 _ hlt.le
          · exact heq
          · exfalso
            apply c2
            rw [hw', d3, Function.update_of_ne (ne_of_gt hgt)]
            exact z'.2.1.2 _ hgt.le
        refine ⟨Fin.ext (by have : z.1.val = z'.1.val := by rw [hzz]
                            omega), hzz, funext fun r => ?_⟩
        by_cases hr : r = z.1
        · rw [hr, z.2.1.2 _ le_rfl, hzz, z'.2.1.2 _ le_rfl]
        · have e1 := congrFun c3 r
          have e2 := congrFun d3 r
          rw [Function.update_of_ne hr] at e1
          rw [Function.update_of_ne (by rw [← hzz]; exact hr)] at e2
          rw [← e1, ← e2, hw']
      · have hs := hw _ hc
        have hzz : z.1 = z'.1 := Fin.ext (by rw [hs] at a1; omega)
        exact ⟨hs, hzz, by rw [← a3 hc, ← b3 hc, hw']⟩
    obtain ⟨k1, k2, k3⟩ := key
    have hinit := ih (fun t => w t.castSucc) (fun t => σ t.castSucc) (fun t => σ' t.castSucc)
      (fun t ht => hw _ ht) z i z' i' hz2 hz2' k2 k3
    funext t
    induction t using Fin.lastCases with
    | last => exact k1
    | cast t => exact congrFun hinit t

end Orth

section Counting

lemma hockey (n k : ℕ) : ∑ m ∈ Finset.range (n + 1), (m + k).choose k = (n + k + 1).choose (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show n + 1 + k + 1 = (n + k + 1) + 1 by ring, Nat.choose_succ_succ (n + k + 1) k]
    rw [show n + 1 + k = n + k + 1 by ring]
    ring

lemma count_le {len J : ℕ} (P : Finset (Fin len)) :
    ∀ (τ : Fin len → Fin J) (n : ℕ),
    (Finset.univ.filter (fun σ : Fin len → Fin J =>
      (∀ t ∉ P, σ t = τ t) ∧ ∑ t ∈ P, (σ t).val ≤ n)).card ≤ (n + P.card).choose P.card := by
  induction P using Finset.induction_on with
  | empty =>
    intro τ n
    simp only [Finset.notMem_empty, not_false_eq_true, forall_const, Finset.sum_empty,
      zero_le, and_true, Finset.card_empty, Nat.choose_zero_right]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    funext t; rw [ha t, hb t]
  | insert a P ha ih =>
    intro τ n
    rw [Finset.card_eq_sum_card_fiberwise (f := fun σ => σ a) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have hv : ∀ v : Fin J, (Finset.univ.filter (fun σ : Fin len → Fin J =>
        (∀ t ∉ insert a P, σ t = τ t) ∧ ∑ t ∈ insert a P, (σ t).val ≤ n) |>.filter
          (fun σ => σ a = v)).card ≤
        if v.val ≤ n then (n - v.val + P.card).choose P.card else 0 := by
      intro v
      split_ifs with hvn
      · refine le_trans (Finset.card_le_card ?_) (ih (Function.update τ a v) (n - v.val))
        intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        obtain ⟨⟨h1, h2⟩, h3⟩ := hσ
        refine ⟨fun t ht => ?_, ?_⟩
        · by_cases hta : t = a
          · subst hta; rw [h3, Function.update_self]
          · rw [Function.update_of_ne hta]
            exact h1 t (by simp [hta, ht])
        · rw [Finset.sum_insert ha, h3] at h2
          omega
      · rw [Nat.le_zero, Finset.card_eq_zero]
        apply Finset.eq_empty_of_forall_notMem
        intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        obtain ⟨⟨-, h2⟩, h3⟩ := hσ
        rw [Finset.sum_insert ha, h3] at h2
        omega
    calc _ ≤ ∑ v : Fin J, (if v.val ≤ n then (n - v.val + P.card).choose P.card else 0) :=
          Finset.sum_le_sum fun v _ => hv v
      _ ≤ ∑ m ∈ Finset.range (n + 1), (n - m + P.card).choose P.card := by
          rw [← Finset.sum_filter]
          rw [← Finset.sum_image (f := fun m => (n - m + P.card).choose P.card)
            (g := fun v : Fin J => v.val) (fun x _ y _ h => Fin.ext h)]
          apply Finset.sum_le_sum_of_subset
          intro m hm
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          obtain ⟨v, hv, rfl⟩ := hm
          simp only [Finset.mem_range]; omega
      _ = ∑ m ∈ Finset.range (n + 1), (m + P.card).choose P.card := by
          rw [← Finset.sum_range_reflect]
          apply Finset.sum_congr rfl
          intro m hm
          simp only [Finset.mem_range] at hm
          congr 2; omega
      _ = (n + (insert a P).card).choose (insert a P).card := by
          rw [hockey, Finset.card_insert_of_notMem ha]
          congr 1

end Counting

section ShiftBounds

variable (oH : AH) (oB : AB) (δ αH αB : ℝ) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι))

lemma A1_blocks (hδ : 0 ≤ δ) (hαH : 0 < αH) (hαB : 0 < αB)
    (hαδ : alphaTot αH αB * δ ≤ 1 / 2) (hUHh : UH.IsHermitian) (hUH2 : UH * UH = 1)
    (hUBu : unitary UB) :
    (∀ j k : Fin J, j < k →
      ‖blkKJ (Delta1 J oH oB δ αH αB UH UB) k j‖ ≤
        Real.sqrt (thetaP (muP (kappa δ αH) (betaP δ αB))) ∧
      ‖blkKJ (Delta0 J oH oB δ αH αB UH UB) k j‖ ≤ thetaP (muP (kappa δ αH) (betaP δ αB))) ∧
    (∀ j : Fin J, ‖blkKJ (Delta0 J oH oB δ αH αB UH UB) j j‖ ≤
      thetaP (muP (kappa δ αH) (betaP δ αB))) ∧
    0 ≤ thetaP (muP (kappa δ αH) (betaP δ αB)) ∧ ‖S11zero J oH oB UH UB‖ ≤ 1 := by
  have hG : unitary (Gmat (ι := ι) (m := m) oH oB (kappa δ αH) (betaP δ αB)) :=
    (OptLindbladSim.lemma_3_1 (ι := ι) (m := m) oH oB δ αH αB hδ hαH hαB).1
  have hκ2 : kappa δ αH ^ 2 = δ * αH / 2 := by
    unfold kappa; rw [Real.sq_sqrt (by positivity)]
  have hβ2 : betaP δ αB ^ 2 = δ * αB ^ 2 / 4 := by
    unfold betaP; rw [div_pow, mul_pow, Real.sq_sqrt hδ]; ring
  have hμ1 : muP (kappa δ αH) (betaP δ αB) ≤ 1 := by
    unfold muP; rw [hκ2, hβ2]
    unfold alphaTot at hαδ
    nlinarith [sq_nonneg αB, mul_nonneg hδ (sq_nonneg αB)]
  have hd0 := dP_nonneg (kappa δ αH) (betaP δ αB) hμ1
  have hd1 : dP (muP (kappa δ αH) (betaP δ αB)) ≤ 1 := by
    unfold dP; have := muP_nonneg (kappa δ αH) (betaP δ αB)
    rw [div_le_one (by linarith)]; linarith
  have hθ0 := theta_nonneg (kappa δ αH) (betaP δ αB)
  have hM00 : ‖Mmat (kappa δ αH) (betaP δ αB) 0 0‖ = dP (muP (kappa δ αH) (betaP δ αB)) := by
    rw [M00_eq, Complex.norm_real, Real.norm_of_nonneg hd0]
  refine ⟨fun j k hjk => ⟨?_, ?_⟩, fun j => ?_, hθ0, ?_⟩
  · refine (blk_Delta1_le oH oB δ αH αB UH UB j k hjk).trans ?_
    refine (Y1_norm oH oB UH UB _ _ _ hG hUHh hUH2 hUBu).trans ?_
    rw [hM00, sq10_20]
    calc dP (muP (kappa δ αH) (betaP δ αB)) ^ (k.val - 1 - j.val) *
          Real.sqrt (thetaP (muP (kappa δ αH) (betaP δ αB)))
        ≤ 1 * Real.sqrt (thetaP (muP (kappa δ αH) (betaP δ αB))) := by
          gcongr; exact pow_le_one₀ hd0 hd1
      _ = _ := one_mul _
  · refine (blk_Delta0_le oH oB δ αH αB UH UB j k hjk).trans ?_
    refine (Y0_norm oH oB UH UB _ _ _ hUHh hUH2 hUBu).trans ?_
    rw [hM00, sq10_20, sq01_02, Real.mul_self_sqrt hθ0]
    calc dP (muP (kappa δ αH) (betaP δ αB)) ^ (k.val - 1 - j.val) *
          thetaP (muP (kappa δ αH) (betaP δ αB))
        ≤ 1 * thetaP (muP (kappa δ αH) (betaP δ αB)) := by
          gcongr; exact pow_le_one₀ hd0 hd1
      _ = _ := one_mul _
  · exact ((blk_Delta0_diag_le oH oB δ αH αB UH UB j).trans
      (Yd_norm oH oB _ _ UH UB hUHh hUH2 hUBu)).trans (one_sub_dP_le _ _ hμ1)
  · have := S11zero_norm (J := J) oH oB UH UB hUHh hUH2 hUBu αH αB hαH hαB
    rwa [spectral_eq'] at this

/-- The letter bounds `1, √θ, θ`. -/
noncomputable def lb (θ : ℝ) (c : Fin 3) : ℝ := if c = 0 then 1 else if c = 1 then Real.sqrt θ else θ

lemma shift_bound (hδ : 0 ≤ δ) (hαH : 0 < αH) (hαB : 0 < αB)
    (hαδ : alphaTot αH αB * δ ≤ 1 / 2) (hUHh : UH.IsHermitian) (hUH2 : UH * UH = 1)
    (hUBu : unitary UB) (c : Fin 3) (s : ℕ) :
    ‖shiftPart (letterOp J oH oB δ αH αB UH UB c) s‖ ≤
      lb (thetaP (muP (kappa δ αH) (betaP δ αB))) c := by
  obtain ⟨hoff, hdiag, hθ0, hS0⟩ := A1_blocks (J := J) oH oB δ αH αB UH UB hδ hαH hαB hαδ hUHh hUH2 hUBu
  have hlb0 : 0 ≤ lb (thetaP (muP (kappa δ αH) (betaP δ αB))) c := by
    unfold lb; split_ifs
    · norm_num
    · exact Real.sqrt_nonneg _
    · exact hθ0
  apply shiftPart_norm _ s _ hlb0
  intro j k hk
  rw [letterOp_eq]
  unfold lb
  by_cases h0 : c = 0
  · rw [if_pos h0, if_pos h0]
    exact (blkKJ_norm_le _ _ _).trans hS0
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : c = 1
    · rw [if_pos h1, if_pos h1]
      by_cases hs : s = 0
      · have : blkKJ (Delta1 J oH oB δ αH αB UH UB) k j = 0 := by
          ext o i
          simp only [blkKJ, Delta1, Matrix.zero_apply]
          split_ifs with hh1 hh2
          · exfalso
            obtain ⟨hok, hij⟩ := hh1
            have h3 : i.1.val < o.1.val := hh2.1
            have h4 : o.1.val = k.val := by rw [hok]
            have h5 : i.1.val = j.val := by rw [hij]
            omega
          · rfl
          · rfl
        rw [this, norm_zero]; exact Real.sqrt_nonneg _
      · exact (hoff j k (by rw [Fin.lt_def, hk]; omega)).1
    · rw [if_neg h1, if_neg h1]
      by_cases hs : s = 0
      · have : k = j := Fin.ext (by rw [hk, hs]; rfl)
        rw [this]; exact hdiag j
      · exact (hoff j k (by rw [Fin.lt_def, hk]; omega)).2

end ShiftBounds

section ProdLb

lemma prod_lb {len : ℕ} (θ : ℝ) (hθ : 0 ≤ θ) (w : Fin len → Fin 3) :
    ∏ t, lb θ (w t) = θ ^ (((Finset.univ.filter fun i => w i = 1).card : ℝ) / 2 +
      ((Finset.univ.filter fun i => w i = 2).card : ℝ)) := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := w) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ c : Fin 3, ∏ t ∈ Finset.univ.filter (fun t => w t = c), lb θ (w t) =
      lb θ c ^ (Finset.univ.filter (fun t => w t = c)).card := by
    intro c
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [ht]
  simp only [hfib, Fin.prod_univ_three]
  simp only [lb, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, if_true, if_false, one_pow, one_mul]
  set r := (Finset.univ.filter fun i => w i = 1).card
  set u := (Finset.univ.filter fun i => w i = 2).card
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hθ, ← Real.rpow_natCast θ u]
  by_cases hz : (1 / 2 : ℝ) * r + u = 0
  · have hr : (r : ℝ) = 0 := by
      have h1 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have h2 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
      linarith
    have hu : (u : ℝ) = 0 := by
      have h1 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have h2 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
      linarith
    rw [hr, hu]; simp
  · rw [← Real.rpow_add' hθ hz]
    congr 1; ring

end ProdLb


/-! ## Time-dependent transducer -/

section TDdefs

variable (oH : AH) (oB : AB) (δ αH αB : ℝ) (UHf : Fin J → Op (AH × ι)) (UBf : Fin J → Op (AB × Lab m × ι))

noncomputable def S11ztd : Op (KIdx J m AH AB ι) :=
  blk11 (Sgen (Gmat oH oB 0 0) (fun j => omega (UHf j) (UBf j)))

noncomputable def S11td : Op (KIdx J m AH AB ι) := blk11 (Stranstd oH oB δ αH αB UHf UBf)

noncomputable def Dtd : Op (KIdx J m AH AB ι) :=
  S11td oH oB δ αH αB UHf UBf - S11ztd oH oB UHf UBf

noncomputable def D1td : Op (KIdx J m AH AB ι) :=
  fun o i => if i.1 < o.1 ∧ o.2.1.1 i.1 ≠ 0 then Dtd oH oB δ αH αB UHf UBf o i else 0

noncomputable def D0td : Op (KIdx J m AH AB ι) :=
  fun o i => if (i.1 < o.1 ∧ o.2.1.1 i.1 = 0) ∨ o.1 = i.1 then Dtd oH oB δ αH αB UHf UBf o i
    else 0

noncomputable def letTd (c : Fin 3) : Op (KIdx J m AH AB ι) :=
  if c = 0 then S11ztd oH oB UHf UBf else if c = 1 then D1td oH oB δ αH αB UHf UBf
  else D0td oH oB δ αH αB UHf UBf

/-- Block-diagonal operators with block-dependent entries. -/
def BDf (X : Fin J → Op (Priv AH AB ι m)) : Op (KIdx J m AH AB ι) :=
  fun o i => if o.1 = i.1 ∧ o.2.1.1 = i.2.1.1 then X o.1 o.2.2 i.2.2 else 0

lemma BDf_mul (X Y : Fin J → Op (Priv AH AB ι m)) :
    BDf X * BDf Y = BDf (fun j => X j * Y j) := by
  ext ⟨k, w, p⟩ ⟨k', w', p'⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single k]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
    · simp only [BDf, true_and, Matrix.mul_apply]
      by_cases h : k = k' ∧ w.1 = w'.1
      · obtain ⟨rfl, h2⟩ := h
        simp [h2]
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro q _
        rw [if_neg h, mul_zero]
    · intro w'' _ hw
      apply Finset.sum_eq_zero
      intro q _
      simp only [BDf]
      rw [if_neg, zero_mul]
      rintro ⟨-, h⟩
      exact hw (Subtype.ext h.symm)
    · simp
  · intro k'' _ hk
    apply Finset.sum_eq_zero
    intro z _
    simp only [BDf]
    rw [if_neg, zero_mul]
    rintro ⟨h, -⟩
    exact hk h.symm
  · simp

lemma BDf_one : BDf (J := J) (fun _ => (1 : Op (Priv AH AB ι m))) = 1 := by
  ext ⟨k, w, p⟩ ⟨k', w', p'⟩
  simp only [BDf, Matrix.one_apply]
  by_cases h : k = k' ∧ w.1 = w'.1
  · obtain ⟨rfl, h2⟩ := h
    have : w = w' := Subtype.ext h2
    subst this
    simp
  · rw [if_neg h, if_neg]
    intro e
    simp only [Sigma.mk.injEq] at e
    obtain ⟨h1, h2⟩ := e
    subst h1
    simp only [heq_eq_eq, Prod.mk.injEq] at h2
    exact h ⟨rfl, congrArg Subtype.val h2.1⟩

lemma BDf_add (X Y : Fin J → Op (Priv AH AB ι m)) : BDf (fun j => X j + Y j) = BDf X + BDf Y := by
  ext o i; simp only [BDf, Matrix.add_apply]; split_ifs <;> simp

lemma BDf_zero : BDf (J := J) (fun _ => (0 : Op (Priv AH AB ι m))) = 0 := by
  ext o i; simp [BDf]

lemma S11ztd_eq : S11ztd oH oB UHf UBf = BDf (fun j => A0 oH oB (UHf j) (UBf j)) := by
  ext o ⟨j, wv, p⟩
  unfold S11ztd
  rw [blk11_Sgen]
  simp only
  rcases lt_trichotomy o.1 j with h | h | h
  · simp_rw [PnJ_lt _ o j wv _ h, zero_mul, Finset.sum_const_zero]
    simp only [BDf]; rw [if_neg (fun hh => (ne_of_lt h) hh.1)]
  · simp_rw [PnJ_eq _ o j wv _ h]
    simp only [BDf, A0, G11, Matrix.mul_apply, Matrix.of_apply, h, true_and]
    by_cases hw : o.2.1.1 = wv.1
    · simp [hw]
    · simp [hw]
  · simp_rw [PnJ_gt oH oB 0 0 o j wv _ h, G0_C, zero_mul, Finset.sum_const_zero, mul_zero]
    simp only [ite_self, zero_mul, Finset.sum_const_zero]
    simp only [BDf]; rw [if_neg (fun hh => (ne_of_gt h) hh.1)]

lemma S11ztd_poly (hUH2 : ∀ j, UHf j * UHf j = 1) (hUB : ∀ j, unitary (UBf j)) :
    S11ztd oH oB UHf UBf ^ 2 * (1 + S11ztd oH oB UHf UBf ^ 2) = 0 := by
  rw [S11ztd_eq, sq, BDf_mul, ← BDf_one, ← BDf_add, BDf_mul]
  have hfun : (fun j => A0 oH oB (UHf j) (UBf j) * A0 oH oB (UHf j) (UBf j) *
      (1 + A0 oH oB (UHf j) (UBf j) * A0 oH oB (UHf j) (UBf j))) = fun _ => 0 := by
    funext j
    have := A0_poly oH oB (UHf j) (UBf j) (hUH2 j) (hUB j)
    rwa [sq] at this
  rw [hfun, BDf_zero]

lemma Sgen_unitary_td (G : Op (Loc AH AB ι m)) (hG : unitary G)
    (hUHh : ∀ j, (UHf j).IsHermitian) (hUH2 : ∀ j, UHf j * UHf j = 1)
    (hUB : ∀ j, unitary (UBf j)) :
    unitary (Sgen (J := J) G (fun j => omega (UHf j) (UBf j))) := by
  rw [Sgen_eq]
  have h1 := Pn_unitary (J := J) G hG J
  have h2 := Qmat_unitary (J := J) (AH := AH) (AB := AB) (ι := ι) (m := m)
    (fun j => omega (UHf j) (UBf j)) (fun j => omega_unitary (UHf j) (UBf j) (hUHh j) (hUH2 j) (hUB j))
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Pn G J)ᴴ, h1.1,
      Matrix.one_mul, h2.1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Qmat _), h2.2,
      Matrix.one_mul, h1.2]

lemma S11ztd_norm (hUHh : ∀ j, (UHf j).IsHermitian) (hUH2 : ∀ j, UHf j * UHf j = 1)
    (hUB : ∀ j, unitary (UBf j)) (hαH : 0 < αH) (hαB : 0 < αB) :
    ‖S11ztd oH oB UHf UBf‖ ≤ 1 :=
  blk11_norm_le _ (Sgen_unitary_td UHf UBf _ (G0_unitary oH oB αH αB hαH hαB) hUHh hUH2 hUB)

lemma blk11_lt_td (κ β : ℝ) (o i : KIdx J m AH AB ι) (h : o.1 < i.1) :
    blk11 (Sgen (Gmat oH oB κ β) (fun j => omega (UHf j) (UBf j))) o i = 0 := by
  obtain ⟨j, wv, p⟩ := i
  rw [blk11_Sgen]
  simp only
  simp_rw [PnJ_lt _ o j wv _ h, zero_mul, Finset.sum_const_zero]

lemma Dtd_split :
    Dtd oH oB δ αH αB UHf UBf = D1td oH oB δ αH αB UHf UBf + D0td oH oB δ αH αB UHf UBf := by
  ext o i
  simp only [D1td, D0td, Matrix.add_apply]
  rcases lt_trichotomy i.1 o.1 with h | h | h
  · by_cases hl : o.2.1.1 i.1 = 0
    · rw [if_neg (fun hh => hh.2 hl), if_pos (Or.inl ⟨h, hl⟩), zero_add]
    · rw [if_pos ⟨h, hl⟩, if_neg, add_zero]
      rintro (⟨-, hh⟩ | hh)
      · exact hl hh
      · rw [hh] at h; exact lt_irrefl _ h
  · rw [if_neg (fun hh => by rw [h] at hh; exact lt_irrefl _ hh.1), if_pos (Or.inr h.symm),
      zero_add]
  · rw [if_neg (fun hh => lt_asymm h hh.1), if_neg, add_zero]
    · simp only [Dtd, Matrix.sub_apply, S11td, S11ztd, Stranstd]
      rw [blk11_lt_td oH oB UHf UBf _ _ o i h, blk11_lt_td oH oB UHf UBf _ _ o i h, sub_zero]
    · rintro (⟨hh, -⟩ | hh)
      · exact lt_asymm h hh
      · rw [hh] at h; exact lt_irrefl _ h

end TDdefs

section DeltaEntriesTD

variable (oH : AH) (oB : AB) (δ αH αB : ℝ) (UHf : Fin J → Op (AH × ι)) (UBf : Fin J → Op (AB × Lab m × ι))

lemma Delta_gt_td (o i : KIdx J m AH AB ι) (h : i.1 < o.1) :
    Dtd oH oB δ αH αB UHf UBf o i =
      if pcond i.1 i.2.1.1 o.2.1.1 then
        Mmat (kappa δ αH) (betaP δ αB) 0 0 ^ (o.1.val - 1 - i.1.val) *
          ∑ p', (∑ y, Gmat oH oB (kappa δ αH) (betaP δ αB) (.inr o.2.2) (.inl (0, y)) *
            Gmat oH oB (kappa δ αH) (betaP δ αB) (.inl (o.2.1.1 i.1, y)) (.inr p')) *
            omega (UHf i.1) (UBf i.1) p' i.2.2
      else 0 := by
  obtain ⟨j, wv, p⟩ := i
  simp only [Dtd, Matrix.sub_apply, S11td, S11ztd, Stranstd]
  rw [blk11_Sgen, blk11_Sgen]
  simp only at h ⊢
  simp_rw [PnJ_gt oH oB _ _ o j wv _ h, G0_C, zero_mul,
    Finset.sum_const_zero, mul_zero, ite_self, zero_mul, Finset.sum_const_zero, sub_zero]
  by_cases hc : pcond j wv.1 o.2.1.1
  · simp only [hc, if_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p' _
    ring
  · simp [hc]

lemma Delta_eq_td (o i : KIdx J m AH AB ι) (h : o.1 = i.1) :
    Dtd oH oB δ αH αB UHf UBf o i =
      if o.2.1.1 = i.2.1.1 then
        ∑ p', (Gmat oH oB (kappa δ αH) (betaP δ αB) (.inr o.2.2) (.inr p') -
          Gmat (ι := ι) (m := m) oH oB 0 0 (.inr o.2.2) (.inr p')) * omega (UHf i.1) (UBf i.1) p' i.2.2
      else 0 := by
  obtain ⟨j, wv, p⟩ := i
  simp only [Dtd, Matrix.sub_apply, S11td, S11ztd, Stranstd]
  rw [blk11_Sgen, blk11_Sgen]
  simp only at h ⊢
  simp_rw [PnJ_eq _ o j wv _ h]
  by_cases hw : o.2.1.1 = wv.1
  · simp only [hw, if_true, ← Finset.sum_sub_distrib, sub_mul]
  · simp [hw]

end DeltaEntriesTD


section BlocksTD

variable (oH : AH) (oB : AB) (δ αH αB : ℝ) (UHf : Fin J → Op (AH × ι)) (UBf : Fin J → Op (AB × Lab m × ι))

lemma blk_D1td_le (j k : Fin J) (hjk : j < k) :
    ‖blkKJ (D1td oH oB δ αH αB UHf UBf) k j‖ ≤
      ‖Y1 oH oB (UHf j) (UBf j) (kappa δ αH) (betaP δ αB) (k.val - 1 - j.val)‖ := by
  apply block_norm_le (fout1 j k hjk) (fin j) (fout1_inj j k hjk) (fin_inj j)
  · rintro w ⟨e, p''⟩ w' p
    simp only [blkKJ, D1td, fout1, fin, Function.update_self, true_and, if_true, Y1,
      Matrix.of_apply]
    rw [Delta_gt_td oH oB δ αH αB UHf UBf _ _ hjk]
    simp only [Function.update_self, pcond_upd, hjk, true_and]
    try (by_cases hw : w = w' <;> by_cases he : e = 0 <;> simp [hw, he])
  · rintro ⟨k', wo, po⟩ ⟨j', wi, pi⟩ hor
    simp only [blkKJ]
    by_cases hkj : k' = k ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := hkj
      rw [if_pos ⟨rfl, rfl⟩]
      rcases hor with ho | hi
      · simp only [D1td]
        by_cases hc : j' < k' ∧ wo.1 j' ≠ 0
        · rw [if_pos hc, Delta_gt_td oH oB δ αH αB UHf UBf _ _ hjk]
          rw [if_neg]
          intro hp
          apply ho (wi, (wo.1 j', po))
          simp only [fout1]
          congr 2
          refine Subtype.ext (funext fun r => ?_)
          show wo.1 r = Function.update wi.1 j' (wo.1 j') r
          rcases lt_trichotomy r j' with hr | hr | hr
          · rw [Function.update_of_ne (ne_of_lt hr)]; exact hp.1 r hr
          · subst hr; rw [Function.update_self]
          · rw [Function.update_of_ne (ne_of_gt hr), hp.2 r hr, wi.2 r hr.le]
        · rw [if_neg hc]
      · exact absurd rfl (hi (wi, pi))
    · rw [if_neg hkj]

lemma blk_D0td_le (j k : Fin J) (hjk : j < k) :
    ‖blkKJ (D0td oH oB δ αH αB UHf UBf) k j‖ ≤
      ‖Y0 oH oB (UHf j) (UBf j) (kappa δ αH) (betaP δ αB) (k.val - 1 - j.val)‖ := by
  apply block_norm_le (fout0 j k hjk) (fin j) (fout0_inj j k hjk) (fin_inj j)
  · rintro w p'' w' p
    have hw0 : w.1 j = 0 := w.2 j le_rfl
    simp only [blkKJ, D0td, fout0, fin, true_and, if_true, Y0, Matrix.of_apply, hw0, hjk,
      and_true, true_or]
    rw [Delta_gt_td oH oB δ αH αB UHf UBf _ _ hjk]
    simp only [pcond_self, hw0]
    try (by_cases hw : w = w' <;> simp [hw])
  · rintro ⟨k', wo, po⟩ ⟨j', wi, pi⟩ hor
    simp only [blkKJ]
    by_cases hkj : k' = k ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := hkj
      rw [if_pos ⟨rfl, rfl⟩]
      rcases hor with ho | hi
      · simp only [D0td]
        by_cases hc : (j' < k' ∧ wo.1 j' = 0) ∨ k' = j'
        · have hc' : wo.1 j' = 0 := by
            rcases hc with hc | hc
            · exact hc.2
            · exact absurd hc (ne_of_gt hjk)
          rw [if_pos hc, Delta_gt_td oH oB δ αH αB UHf UBf _ _ hjk]
          rw [if_neg]
          intro hp
          apply ho (wi, po)
          simp only [fout0]
          congr 2
          refine Subtype.ext (funext fun r => ?_)
          show wo.1 r = wi.1 r
          rcases lt_trichotomy r j' with hr | hr | hr
          · exact hp.1 r hr
          · subst hr; rw [hc', wi.2 r le_rfl]
          · rw [hp.2 r hr, wi.2 r hr.le]
        · rw [if_neg hc]
      · exact absurd rfl (hi (wi, pi))
    · rw [if_neg hkj]

lemma blk_D0td_diag_le (j : Fin J) :
    ‖blkKJ (D0td oH oB δ αH αB UHf UBf) j j‖ ≤
      ‖Yd oH oB (UHf j) (UBf j) (kappa δ αH) (betaP δ αB)‖ := by
  apply block_norm_le (fin j) (fin j) (fin_inj j) (fin_inj j)
  · rintro w p'' w' p
    simp only [blkKJ, D0td, fin, true_and, if_true, or_true, Yd, Matrix.of_apply]
    rw [Delta_eq_td oH oB δ αH αB UHf UBf ⟨j, w, p''⟩ ⟨j, w', p⟩ rfl]
    by_cases hw : w = w'
    · subst hw; simp
    · have : ¬ (w.1 = w'.1) := fun h => hw (Subtype.ext h)
      simp [hw, this]
  · rintro ⟨k', wo, po⟩ ⟨j', wi, pi⟩ hor
    simp only [blkKJ]
    by_cases hkj : k' = j ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := hkj
      rcases hor with ho | hi
      · exact absurd rfl (ho (wo, po))
      · exact absurd rfl (hi (wi, pi))
    · rw [if_neg hkj]


end BlocksTD

section LettersTD

variable (oH : AH) (oB : AB) (δ αH αB : ℝ) (UHf : Fin J → Op (AH × ι)) (UBf : Fin J → Op (AB × Lab m × ι))

lemma S11ztd_ne (o i : KIdx J m AH AB ι) (h : S11ztd oH oB UHf UBf o i ≠ 0) :
    o.1 = i.1 ∧ o.2.1.1 = i.2.1.1 := by
  rw [S11ztd_eq] at h
  simp only [BDf] at h
  by_contra hc
  exact h (if_neg hc)

lemma D0td_ne (o i : KIdx J m AH AB ι) (h : D0td oH oB δ αH αB UHf UBf o i ≠ 0) :
    i.1 ≤ o.1 ∧ o.2.1.1 = i.2.1.1 := by
  simp only [D0td] at h
  by_cases hc : (i.1 < o.1 ∧ o.2.1.1 i.1 = 0) ∨ o.1 = i.1
  · rw [if_pos hc] at h
    rcases hc with ⟨hlt, h0⟩ | heq
    · rw [Delta_gt_td oH oB δ αH αB UHf UBf o i hlt] at h
      by_cases hp : pcond i.1 i.2.1.1 o.2.1.1
      · refine ⟨hlt.le, funext fun r => ?_⟩
        rcases lt_trichotomy r i.1 with hr | hr | hr
        · exact hp.1 r hr
        · subst hr; rw [h0, i.2.1.2 _ le_rfl]
        · rw [hp.2 r hr, i.2.1.2 r hr.le]
      · exact absurd (if_neg hp) h
    · rw [Delta_eq_td oH oB δ αH αB UHf UBf o i heq] at h
      by_cases hw : o.2.1.1 = i.2.1.1
      · exact ⟨heq.symm.le, hw⟩
      · exact absurd (if_neg hw) h
  · exact absurd (if_neg hc) h

lemma D1td_ne (o i : KIdx J m AH AB ι) (h : D1td oH oB δ αH αB UHf UBf o i ≠ 0) :
    i.1 < o.1 ∧ o.2.1.1 i.1 ≠ 0 ∧ o.2.1.1 = Function.update i.2.1.1 i.1 (o.2.1.1 i.1) := by
  simp only [D1td] at h
  by_cases hc : i.1 < o.1 ∧ o.2.1.1 i.1 ≠ 0
  · rw [if_pos hc] at h
    rw [Delta_gt_td oH oB δ αH αB UHf UBf o i hc.1] at h
    by_cases hp : pcond i.1 i.2.1.1 o.2.1.1
    · refine ⟨hc.1, hc.2, funext fun r => ?_⟩
      rcases lt_trichotomy r i.1 with hr | hr | hr
      · rw [Function.update_of_ne (ne_of_lt hr)]; exact hp.1 r hr
      · subst hr; rw [Function.update_self]
      · rw [Function.update_of_ne (ne_of_gt hr), hp.2 r hr, i.2.1.2 r hr.le]
    · exact absurd (if_neg hp) h
  · exact absurd (if_neg hc) h

/-- The three letters. -/
lemma letTd_eq (c : Fin 3) :
    letTd oH oB δ αH αB UHf UBf c =
      if c = 0 then S11ztd oH oB UHf UBf else if c = 1 then D1td oH oB δ αH αB UHf UBf
      else D0td oH oB δ αH αB UHf UBf := rfl

lemma letTd_lt (c : Fin 3) (o i : KIdx J m AH AB ι) (h : o.1 < i.1) :
    letTd oH oB δ αH αB UHf UBf c o i = 0 := by
  rw [letTd_eq]
  split_ifs
  · by_contra hc; exact absurd (S11ztd_ne oH oB UHf UBf o i hc).1 (ne_of_lt h)
  · by_contra hc; exact absurd (D1td_ne oH oB δ αH αB UHf UBf o i hc).1 (lt_asymm h)
  · by_contra hc; exact absurd (D0td_ne oH oB δ αH αB UHf UBf o i hc).1 (not_le.mpr h)

/-- Support of a shifted letter. -/
lemma letTd_supp (c : Fin 3) (s : ℕ) (o i : KIdx J m AH AB ι)
    (h : shiftPart (letTd oH oB δ αH αB UHf UBf c) s o i ≠ 0) :
    o.1.val = i.1.val + s ∧ (c = 0 → s = 0) ∧ (c ≠ 1 → o.2.1.1 = i.2.1.1) ∧
      (c = 1 → 0 < s ∧ o.2.1.1 i.1 ≠ 0 ∧
        o.2.1.1 = Function.update i.2.1.1 i.1 (o.2.1.1 i.1)) := by
  simp only [shiftPart] at h
  by_cases hs : o.1.val = i.1.val + s
  · rw [if_pos hs] at h
    refine ⟨hs, ?_, ?_, ?_⟩
    · intro hc; subst hc
      rw [letTd_eq, if_pos rfl] at h
      have := (S11ztd_ne oH oB UHf UBf o i h).1
      rw [this] at hs; omega
    · intro hc
      rw [letTd_eq] at h
      by_cases h0 : c = 0
      · rw [if_pos h0] at h; exact (S11ztd_ne oH oB UHf UBf o i h).2
      · rw [if_neg h0, if_neg hc] at h; exact (D0td_ne oH oB δ αH αB UHf UBf o i h).2
    · intro hc; subst hc
      rw [letTd_eq, if_neg (by decide), if_pos rfl] at h
      obtain ⟨h1, h2, h3⟩ := D1td_ne oH oB δ αH αB UHf UBf o i h
      refine ⟨?_, h2, h3⟩
      have : i.1.val < o.1.val := h1
      omega
  · exact absurd (if_neg hs) h

end LettersTD


section OrthTD

variable (oH : AH) (oB : AB) (δ αH αB : ℝ) (UHf : Fin J → Op (AH × ι)) (UBf : Fin J → Op (AB × Lab m × ι))

/-- The term of the expansion with prescribed block increments `σ`. -/
noncomputable def Tsigtd {n : ℕ} (w : Fin n → Fin 3) (σ : Fin n → Fin J) : Op (KIdx J m AH AB ι) :=
  Tw (fun t => shiftPart (letTd oH oB δ αH αB UHf UBf (w t)) (σ t).val)

lemma Tsigtd_succ' {n : ℕ} (w : Fin (n + 1) → Fin 3) (σ : Fin (n + 1) → Fin J) :
    Tsigtd oH oB δ αH αB UHf UBf w σ =
      shiftPart (letTd oH oB δ αH αB UHf UBf (w (Fin.last n))) (σ (Fin.last n)).val *
        Tsigtd oH oB δ αH αB UHf UBf (fun t => w t.castSucc) (fun t => σ t.castSucc) := by
  unfold Tsigtd; rw [Tw_succ']

lemma Tsigtd_supp : ∀ (n : ℕ) (w : Fin n → Fin 3) (σ : Fin n → Fin J) (o i : KIdx J m AH AB ι),
    Tsigtd oH oB δ αH αB UHf UBf w σ o i ≠ 0 → o.1.val = i.1.val + ∑ t, (σ t).val := by
  intro n
  induction n with
  | zero =>
    intro w σ o i h
    simp only [Tsigtd, Tw, List.ofFn_zero, List.reverse_nil, List.prod_nil, Matrix.one_apply] at h
    split_ifs at h with hoi
    · subst hoi; simp
    · exact absurd rfl h
  | succ n ih =>
    intro w σ o i h
    rw [Tsigtd_succ'] at h
    obtain ⟨z, hz1, hz2⟩ := mul_ne_zero_exists h
    have e1 := (letTd_supp oH oB δ αH αB UHf UBf _ _ o z hz1).1
    have e2 := ih _ _ z i hz2
    rw [Fin.sum_univ_castSucc]
    omega

lemma Tsigtd_orth : ∀ (n : ℕ) (w : Fin n → Fin 3) (σ σ' : Fin n → Fin J),
    (∀ t, w t ≠ 1 → σ t = σ' t) → ∀ (o i o' i' : KIdx J m AH AB ι),
    Tsigtd oH oB δ αH αB UHf UBf w σ o i ≠ 0 → Tsigtd oH oB δ αH αB UHf UBf w σ' o' i' ≠ 0 →
    o.1 = o'.1 → o.2.1.1 = o'.2.1.1 → σ = σ' := by
  intro n
  induction n with
  | zero => intro w σ σ' _ _ _ _ _ _ _ _ _; funext t; exact Fin.elim0 t
  | succ n ih =>
    intro w σ σ' hw o i o' i' h h' ho hw'
    rw [Tsigtd_succ'] at h h'
    obtain ⟨z, hz1, hz2⟩ := mul_ne_zero_exists h
    obtain ⟨z', hz1', hz2'⟩ := mul_ne_zero_exists h'
    obtain ⟨a1, -, a3, a4⟩ := letTd_supp oH oB δ αH αB UHf UBf _ _ o z hz1
    obtain ⟨b1, -, b3, b4⟩ := letTd_supp oH oB δ αH αB UHf UBf _ _ o' z' hz1'
    have hov : o.1.val = o'.1.val := by rw [ho]
    -- the last increments agree and the intermediate states agree
    have key : σ (Fin.last n) = σ' (Fin.last n) ∧ z.1 = z'.1 ∧ z.2.1.1 = z'.2.1.1 := by
      by_cases hc : w (Fin.last n) = 1
      · obtain ⟨-, c2, c3⟩ := a4 hc
        obtain ⟨-, d2, d3⟩ := b4 hc
        have hzz : z.1 = z'.1 := by
          rcases lt_trichotomy z.1 z'.1 with hlt | heq | hgt
          · exfalso
            apply d2
            rw [← hw', c3, Function.update_of_ne (ne_of_gt hlt)]
            exact z.2.1.2 _ hlt.le
          · exact heq
          · exfalso
            apply c2
            rw [hw', d3, Function.update_of_ne (ne_of_gt hgt)]
            exact z'.2.1.2 _ hgt.le
        refine ⟨Fin.ext (by have : z.1.val = z'.1.val := by rw [hzz]
                            omega), hzz, funext fun r => ?_⟩
        by_cases hr : r = z.1
        · rw [hr, z.2.1.2 _ le_rfl, hzz, z'.2.1.2 _ le_rfl]
        · have e1 := congrFun c3 r
          have e2 := congrFun d3 r
          rw [Function.update_of_ne hr] at e1
          rw [Function.update_of_ne (by rw [← hzz]; exact hr)] at e2
          rw [← e1, ← e2, hw']
      · have hs := hw _ hc
        have hzz : z.1 = z'.1 := Fin.ext (by rw [hs] at a1; omega)
        exact ⟨hs, hzz, by rw [← a3 hc, ← b3 hc, hw']⟩
    obtain ⟨k1, k2, k3⟩ := key
    have hinit := ih (fun t => w t.castSucc) (fun t => σ t.castSucc) (fun t => σ' t.castSucc)
      (fun t ht => hw _ ht) z i z' i' hz2 hz2' k2 k3
    funext t
    induction t using Fin.lastCases with
    | last => exact k1
    | cast t => exact congrFun hinit t

end OrthTD


section ShiftBoundsTD

variable (oH : AH) (oB : AB) (δ αH αB : ℝ) (UHf : Fin J → Op (AH × ι)) (UBf : Fin J → Op (AB × Lab m × ι))

lemma A1_blocks_td (hδ : 0 ≤ δ) (hαH : 0 < αH) (hαB : 0 < αB)
    (hαδ : alphaTot αH αB * δ ≤ 1 / 2) (hUHh : ∀ j, (UHf j).IsHermitian) (hUH2 : ∀ j, UHf j * UHf j = 1)
    (hUBu : ∀ j, unitary (UBf j)) :
    (∀ j k : Fin J, j < k →
      ‖blkKJ (D1td oH oB δ αH αB UHf UBf) k j‖ ≤
        Real.sqrt (thetaP (muP (kappa δ αH) (betaP δ αB))) ∧
      ‖blkKJ (D0td oH oB δ αH αB UHf UBf) k j‖ ≤ thetaP (muP (kappa δ αH) (betaP δ αB))) ∧
    (∀ j : Fin J, ‖blkKJ (D0td oH oB δ αH αB UHf UBf) j j‖ ≤
      thetaP (muP (kappa δ αH) (betaP δ αB))) ∧
    0 ≤ thetaP (muP (kappa δ αH) (betaP δ αB)) ∧ ‖S11ztd oH oB UHf UBf‖ ≤ 1 := by
  have hG : unitary (Gmat (ι := ι) (m := m) oH oB (kappa δ αH) (betaP δ αB)) :=
    (OptLindbladSim.lemma_3_1 (ι := ι) (m := m) oH oB δ αH αB hδ hαH hαB).1
  have hκ2 : kappa δ αH ^ 2 = δ * αH / 2 := by
    unfold kappa; rw [Real.sq_sqrt (by positivity)]
  have hβ2 : betaP δ αB ^ 2 = δ * αB ^ 2 / 4 := by
    unfold betaP; rw [div_pow, mul_pow, Real.sq_sqrt hδ]; ring
  have hμ1 : muP (kappa δ αH) (betaP δ αB) ≤ 1 := by
    unfold muP; rw [hκ2, hβ2]
    unfold alphaTot at hαδ
    nlinarith [sq_nonneg αB, mul_nonneg hδ (sq_nonneg αB)]
  have hd0 := dP_nonneg (kappa δ αH) (betaP δ αB) hμ1
  have hd1 : dP (muP (kappa δ αH) (betaP δ αB)) ≤ 1 := by
    unfold dP; have := muP_nonneg (kappa δ αH) (betaP δ αB)
    rw [div_le_one (by linarith)]; linarith
  have hθ0 := theta_nonneg (kappa δ αH) (betaP δ αB)
  have hM00 : ‖Mmat (kappa δ αH) (betaP δ αB) 0 0‖ = dP (muP (kappa δ αH) (betaP δ αB)) := by
    rw [M00_eq, Complex.norm_real, Real.norm_of_nonneg hd0]
  refine ⟨fun j k hjk => ⟨?_, ?_⟩, fun j => ?_, hθ0, ?_⟩
  · refine (blk_D1td_le oH oB δ αH αB UHf UBf j k hjk).trans ?_
    refine (Y1_norm oH oB (UHf j) (UBf j) _ _ _ hG (hUHh j) (hUH2 j) (hUBu j)).trans ?_
    rw [hM00, sq10_20]
    calc dP (muP (kappa δ αH) (betaP δ αB)) ^ (k.val - 1 - j.val) *
          Real.sqrt (thetaP (muP (kappa δ αH) (betaP δ αB)))
        ≤ 1 * Real.sqrt (thetaP (muP (kappa δ αH) (betaP δ αB))) := by
          gcongr; exact pow_le_one₀ hd0 hd1
      _ = _ := one_mul _
  · refine (blk_D0td_le oH oB δ αH αB UHf UBf j k hjk).trans ?_
    refine (Y0_norm oH oB (UHf j) (UBf j) _ _ _ (hUHh j) (hUH2 j) (hUBu j)).trans ?_
    rw [hM00, sq10_20, sq01_02, Real.mul_self_sqrt hθ0]
    calc dP (muP (kappa δ αH) (betaP δ αB)) ^ (k.val - 1 - j.val) *
          thetaP (muP (kappa δ αH) (betaP δ αB))
        ≤ 1 * thetaP (muP (kappa δ αH) (betaP δ αB)) := by
          gcongr; exact pow_le_one₀ hd0 hd1
      _ = _ := one_mul _
  · exact ((blk_D0td_diag_le oH oB δ αH αB UHf UBf j).trans
      (Yd_norm oH oB _ _ (UHf j) (UBf j) (hUHh j) (hUH2 j) (hUBu j))).trans (one_sub_dP_le _ _ hμ1)
  · exact S11ztd_norm oH oB αH αB UHf UBf hUHh hUH2 hUBu hαH hαB

lemma shift_bound_td (hδ : 0 ≤ δ) (hαH : 0 < αH) (hαB : 0 < αB)
    (hαδ : alphaTot αH αB * δ ≤ 1 / 2) (hUHh : ∀ j, (UHf j).IsHermitian) (hUH2 : ∀ j, UHf j * UHf j = 1)
    (hUBu : ∀ j, unitary (UBf j)) (c : Fin 3) (s : ℕ) :
    ‖shiftPart (letTd oH oB δ αH αB UHf UBf c) s‖ ≤
      lb (thetaP (muP (kappa δ αH) (betaP δ αB))) c := by
  obtain ⟨hoff, hdiag, hθ0, hS0⟩ := A1_blocks_td oH oB δ αH αB UHf UBf hδ hαH hαB hαδ hUHh hUH2 hUBu
  have hlb0 : 0 ≤ lb (thetaP (muP (kappa δ αH) (betaP δ αB))) c := by
    unfold lb; split_ifs
    · norm_num
    · exact Real.sqrt_nonneg _
    · exact hθ0
  apply shiftPart_norm _ s _ hlb0
  intro j k hk
  rw [letTd_eq]
  unfold lb
  by_cases h0 : c = 0
  · rw [if_pos h0, if_pos h0]
    exact (blkKJ_norm_le _ _ _).trans hS0
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : c = 1
    · rw [if_pos h1, if_pos h1]
      by_cases hs : s = 0
      · have : blkKJ (D1td oH oB δ αH αB UHf UBf) k j = 0 := by
          ext o i
          simp only [blkKJ, D1td, Matrix.zero_apply]
          split_ifs with hh1 hh2
          · exfalso
            obtain ⟨hok, hij⟩ := hh1
            have h3 : i.1.val < o.1.val := hh2.1
            have h4 : o.1.val = k.val := by rw [hok]
            have h5 : i.1.val = j.val := by rw [hij]
            omega
          · rfl
          · rfl
        rw [this, norm_zero]; exact Real.sqrt_nonneg _
      · exact (hoff j k (by rw [Fin.lt_def, hk]; omega)).1
    · rw [if_neg h1, if_neg h1]
      by_cases hs : s = 0
      · have : k = j := Fin.ext (by rw [hk, hs]; rfl)
        rw [this]; exact hdiag j
      · exact (hoff j k (by rw [Fin.lt_def, hk]; omega)).2

end ShiftBoundsTD



section WordTD

variable (oH : AH) (oB : AB) (δ αH αB : ℝ) (UHf : Fin J → Op (AH × ι)) (UBf : Fin J → Op (AB × Lab m × ι))

lemma word_bound_td (hJ : 1 ≤ J) (hδ : 0 ≤ δ) (hαH : 0 < αH) (hαB : 0 < αB)
    (hαδ : alphaTot αH αB * δ ≤ 1 / 2) (hUHh : ∀ j, (UHf j).IsHermitian)
    (hUH2 : ∀ j, UHf j * UHf j = 1) (hUBu : ∀ j, unitary (UBf j))
    {len : ℕ} (w : Fin len → Fin 3) :
    ‖Tw (fun t => letTd oH oB δ αH αB UHf UBf (w t))‖ ≤
      thetaP (muP (kappa δ αH) (betaP δ αB)) ^
          (((Finset.univ.filter fun i => w i = 1).card : ℝ) / 2 +
            ((Finset.univ.filter fun i => w i = 2).card : ℝ)) *
        Real.sqrt (((J + (Finset.univ.filter fun i => w i = 1).card).choose
          (Finset.univ.filter fun i => w i = 1).card : ℕ) : ℝ) *
        (((J + (Finset.univ.filter fun i => w i = 2).card).choose
          (Finset.univ.filter fun i => w i = 2).card : ℕ) : ℝ) := by
  set θ := thetaP (muP (kappa δ αH) (betaP δ αB)) with hθdef
  have hθ0 : 0 ≤ θ := A1Aux.theta_nonneg _ _
  set r := (Finset.univ.filter fun i => w i = 1).card with hr
  set u := (Finset.univ.filter fun i => w i = 2).card with hu
  set B := θ ^ ((r : ℝ) / 2 + (u : ℝ)) with hB
  have hB0 : 0 ≤ B := Real.rpow_nonneg hθ0 _
  have hRHS0 : 0 ≤ B * Real.sqrt (((J + r).choose r : ℕ) : ℝ) * (((J + u).choose u : ℕ) : ℝ) := by
    positivity
  rcases isEmpty_or_nonempty (KIdx J m AH AB ι) with hK | hK
  · have : Tw (fun t => letTd oH oB δ αH αB UHf UBf (w t)) = 0 := by
      ext o; exact (IsEmpty.false o).elim
    rw [this, norm_zero]; exact hRHS0
  have hexp : Tw (fun t => letTd oH oB δ αH αB UHf UBf (w t)) =
      ∑ σ : Fin len → Fin J, Tsigtd oH oB δ αH αB UHf UBf w σ :=
    A1Aux.Tw_expand (fun t => letTd oH oB δ αH αB UHf UBf (w t))
      (fun t s => A1Aux.shiftPart (letTd oH oB δ αH αB UHf UBf (w t)) s.val)
      (fun t => A1Aux.sum_shiftPart _
        (fun o i h => letTd_lt oH oB δ αH αB UHf UBf (w t) o i h))
  have hTb : ∀ σ : Fin len → Fin J, ‖Tsigtd oH oB δ αH αB UHf UBf w σ‖ ≤ B := by
    intro σ
    have := A1Aux.Tw_norm_le
      (fun t => A1Aux.shiftPart (letTd oH oB δ αH αB UHf UBf (w t)) (σ t).val)
      (fun t => A1Aux.lb θ (w t))
      (fun t => shift_bound_td oH oB δ αH αB UHf UBf hδ hαH hαB hαδ hUHh hUH2 hUBu (w t) _)
    rw [A1Aux.prod_lb θ hθ0 w] at this
    exact this
  set NZ : Finset (Fin len → Fin J) := Finset.univ.filter (fun σ =>
    (∀ t, w t = 0 → (σ t).val = 0) ∧ (∀ t, w t = 1 → 0 < (σ t).val) ∧
      ∑ t, (σ t).val ≤ J - 1) with hNZ
  have hzero : ∀ σ : Fin len → Fin J, σ ∉ NZ → Tsigtd oH oB δ αH αB UHf UBf w σ = 0 := by
    intro σ hσ
    simp only [hNZ, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    by_cases h0 : ∀ t, w t = 0 → (σ t).val = 0
    · by_cases h1 : ∀ t, w t = 1 → 0 < (σ t).val
      · have hs : ¬ (∑ t, (σ t).val ≤ J - 1) := fun hh => hσ ⟨h0, h1, hh⟩
        ext o i
        by_contra hne
        have := Tsigtd_supp oH oB δ αH αB UHf UBf len w σ o i hne
        have := o.1.isLt
        omega
      · push Not at h1
        obtain ⟨t, ht, hs⟩ := h1
        apply A1Aux.Tw_eq_zero _ t
        ext o i
        by_contra hne
        have := ((letTd_supp oH oB δ αH αB UHf UBf (w t) _ o i hne).2.2.2 ht).1
        omega
    · push Not at h0
      obtain ⟨t, ht, hs⟩ := h0
      apply A1Aux.Tw_eq_zero _ t
      ext o i
      by_contra hne
      exact hs ((letTd_supp oH oB δ αH αB UHf UBf (w t) _ o i hne).2.1 ht)
  have hsum1 : ∑ σ : Fin len → Fin J, Tsigtd oH oB δ αH αB UHf UBf w σ =
      ∑ σ ∈ NZ, Tsigtd oH oB δ αH αB UHf UBf w σ :=
    (Finset.sum_subset (Finset.subset_univ _) (fun σ _ h => hzero σ h)).symm
  set z0 : Fin J := ⟨0, by omega⟩ with hz0
  set βf : (Fin len → Fin J) → (Fin len → Fin J) := fun σ t => if w t = 1 then z0 else σ t
    with hβf
  have hgroup : ∑ σ ∈ NZ, Tsigtd oH oB δ αH αB UHf UBf w σ =
      ∑ β ∈ NZ.image βf, ∑ σ ∈ NZ.filter (fun σ => βf σ = β),
        Tsigtd oH oB δ αH αB UHf UBf w σ :=
    (Finset.sum_fiberwise_of_maps_to (fun σ hσ => Finset.mem_image_of_mem βf hσ) _).symm
  have hfibcard : ∀ β : Fin len → Fin J, ((NZ.filter (fun σ => βf σ = β)).card : ℝ) ≤ ((J + r).choose r : ℕ) := by
    intro β
    have hc := A1Aux.count_le (Finset.univ.filter fun i => w i = 1) β J
    rw [← hr] at hc
    refine le_trans ?_ (Nat.cast_le.mpr hc)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hNZ] at hσ ⊢
    obtain ⟨⟨-, -, hs⟩, hb⟩ := hσ
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [← hb]; simp only [hβf]; rw [if_neg ht]
    · calc ∑ t ∈ Finset.univ.filter (fun i => w i = 1), (σ t).val ≤ ∑ t, (σ t).val :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        _ ≤ J := le_trans hs (Nat.sub_le _ _)
  have himcard : ((NZ.image βf).card : ℝ) ≤ ((J + u).choose u : ℕ) := by
    have hc := A1Aux.count_le (Finset.univ.filter fun i => w i = 2) (fun _ => z0) J
    rw [← hu] at hc
    refine le_trans ?_ (Nat.cast_le.mpr hc)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro β hβ
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hNZ] at hσ ⊢
    obtain ⟨h0, -, hs⟩ := hσ
    refine ⟨fun t ht => ?_, ?_⟩
    · simp only [hβf]
      by_cases h1 : w t = 1
      · rw [if_pos h1]
      · rw [if_neg h1]
        have hw0 : w t = 0 := by
          have := (w t).isLt
          rcases Fin.exists_fin_succ.mp ⟨w t, rfl⟩ with h | h <;> omega
        exact Fin.ext (by rw [h0 t hw0])
    · calc ∑ t ∈ Finset.univ.filter (fun i => w i = 2), (βf σ t).val
          = ∑ t ∈ Finset.univ.filter (fun i => w i = 2), (σ t).val := by
            apply Finset.sum_congr rfl
            intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            simp only [hβf, ht, show (2 : Fin 3) ≠ 1 by decide, if_false]
        _ ≤ ∑ t, (σ t).val :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        _ ≤ J := le_trans hs (Nat.sub_le _ _)
  have hfiber : ∀ β : Fin len → Fin J, ‖∑ σ ∈ NZ.filter (fun σ => βf σ = β),
      Tsigtd oH oB δ αH αB UHf UBf w σ‖ ≤
      Real.sqrt (((J + r).choose r : ℕ) : ℝ) * B := by
    intro β
    refine (A1Aux.pyth _ _ B hB0 (fun σ _ => hTb σ) ?_).trans ?_
    · intro σ hσ σ' hσ' hne
      ext i i'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro o _
      by_contra hc
      have h1 : Tsigtd oH oB δ αH αB UHf UBf w σ o i ≠ 0 := fun h => hc (by rw [h, star_zero, zero_mul])
      have h2 : Tsigtd oH oB δ αH αB UHf UBf w σ' o i' ≠ 0 := fun h => hc (by rw [h, mul_zero])
      apply hne
      refine Tsigtd_orth oH oB δ αH αB UHf UBf len w σ σ' ?_ o i o i' h1 h2 rfl rfl
      intro t ht
      have e1 := (Finset.mem_filter.mp hσ).2
      have e2 := (Finset.mem_filter.mp hσ').2
      have := congrFun (e1.trans e2.symm) t
      simp only [hβf, if_neg ht] at this
      exact this
    · gcongr
      exact_mod_cast hfibcard β
  calc ‖Tw (fun t => letTd oH oB δ αH αB UHf UBf (w t))‖
      = ‖∑ β ∈ NZ.image βf, ∑ σ ∈ NZ.filter (fun σ => βf σ = β),
          Tsigtd oH oB δ αH αB UHf UBf w σ‖ := by rw [hexp, hsum1, hgroup]
    _ ≤ ∑ β ∈ NZ.image βf, ‖∑ σ ∈ NZ.filter (fun σ => βf σ = β),
          Tsigtd oH oB δ αH αB UHf UBf w σ‖ := norm_sum_le _ _
    _ ≤ ∑ β ∈ NZ.image βf, Real.sqrt (((J + r).choose r : ℕ) : ℝ) * B :=
        Finset.sum_le_sum fun β _ => hfiber β
    _ = ((NZ.image βf).card : ℝ) * (Real.sqrt (((J + r).choose r : ℕ) : ℝ) * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((J + u).choose u : ℕ) : ℝ) * (Real.sqrt (((J + r).choose r : ℕ) : ℝ) * B) := by
        gcongr
    _ = B * Real.sqrt (((J + r).choose r : ℕ) : ℝ) * (((J + u).choose u : ℕ) : ℝ) := by ring

end WordTD

end A1Aux

namespace W62

section Words

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The ordered product `X_L ⋯ X_1` of a word given as a list (first letter applied first). -/
def wlp (a : Fin 3 → Matrix n n ℂ) (l : List (Fin 3)) : Matrix n n ℂ := (l.map a).reverse.prod

lemma lp_nil (a : Fin 3 → Matrix n n ℂ) : wlp a [] = 1 := by simp [wlp]

lemma lp_append (a : Fin 3 → Matrix n n ℂ) (l₁ l₂ : List (Fin 3)) :
    wlp a (l₁ ++ l₂) = wlp a l₂ * wlp a l₁ := by
  simp [wlp, List.map_append, List.reverse_append, List.prod_append]

lemma lp_cons (a : Fin 3 → Matrix n n ℂ) (c : Fin 3) (l : List (Fin 3)) :
    wlp a (c :: l) = wlp a l * a c := by
  have : c :: l = [c] ++ l := rfl
  rw [this, lp_append]
  simp [wlp]

lemma lp_replicate (a : Fin 3 → Matrix n n ℂ) (k : ℕ) (c : Fin 3) :
    wlp a (List.replicate k c) = a c ^ k := by
  simp [wlp, List.map_replicate, List.reverse_replicate, List.prod_replicate]

/-- Number of nonzero letters. -/
def nz (l : List (Fin 3)) : ℕ := l.countP (fun c => c ≠ 0)

lemma nz_append (l₁ l₂ : List (Fin 3)) : nz (l₁ ++ l₂) = nz l₁ + nz l₂ := by
  simp [nz, List.countP_append]

lemma pow_sum_words (a : Fin 3 → Matrix n n ℂ) (k : ℕ) :
    (∑ c, a c) ^ k = ∑ w : Fin k → Fin 3, wlp a (List.ofFn w) := by
  induction k with
  | zero => simp [lp_nil]
  | succ k ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin 3)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro w _
    simp [Fin.consEquiv, List.ofFn_succ, lp_cons]

/-- A decomposition of `Y` as a sum of at most `90^k` word products, each word having at least
`k` nonzero letters and length at most `4k`. -/
def Dec (a : Fin 3 → Matrix n n ℂ) (k : ℕ) (Y : Matrix n n ℂ) : Prop :=
  ∃ (N : ℕ) (L : Fin N → List (Fin 3)), N ≤ 90 ^ k ∧
    (∀ i, k ≤ nz (L i) ∧ (L i).length ≤ 4 * k) ∧ Y = ∑ i, wlp a (L i)

lemma Dec_zero (a : Fin 3 → Matrix n n ℂ) : Dec a 0 1 :=
  ⟨1, fun _ => [], by simp, fun _ => by simp [nz], by simp [lp_nil]⟩

lemma Dec_mul (a : Fin 3 → Matrix n n ℂ) (k : ℕ) (Y Z : Matrix n n ℂ) (hY : Dec a k Y)
    (hZ : Dec a 1 Z) : Dec a (k + 1) (Z * Y) := by
  obtain ⟨N, L, hN, hL, rfl⟩ := hY
  obtain ⟨N', L', hN', hL', rfl⟩ := hZ
  refine ⟨N' * N, fun i => L ((finProdFinEquiv.symm i).2) ++ L' ((finProdFinEquiv.symm i).1),
    ?_, ?_, ?_⟩
  · calc N' * N ≤ 90 ^ 1 * 90 ^ k := Nat.mul_le_mul hN' hN
      _ = 90 ^ (k + 1) := by ring
  · intro i
    have h1 := hL ((finProdFinEquiv.symm i).2)
    have h2 := hL' ((finProdFinEquiv.symm i).1)
    rw [nz_append, List.length_append]
    constructor <;> omega
  · rw [Finset.sum_mul_sum, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    simp [lp_append]

lemma Dec_pow (a : Fin 3 → Matrix n n ℂ) (Z : Matrix n n ℂ) (hZ : Dec a 1 Z) (k : ℕ) :
    Dec a k (Z ^ k) := by
  induction k with
  | zero => simpa using Dec_zero a
  | succ k ih =>
    rw [pow_succ']
    exact Dec_mul a k _ _ ih hZ

lemma sum_erase_zero (a : Fin 3 → Matrix n n ℂ) (k : ℕ) :
    ∑ w : Fin k → Fin 3, wlp a (List.ofFn w) =
      a 0 ^ k + ∑ w ∈ (Finset.univ : Finset (Fin k → Fin 3)).erase 0, wlp a (List.ofFn w) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin k → Fin 3))]
  congr 1
  have : List.ofFn (0 : Fin k → Fin 3) = List.replicate k 0 := List.ofFn_const k 0
  rw [this, lp_replicate]

lemma nz_ofFn_pos (k : ℕ) (w : Fin k → Fin 3) (hw : w ≠ 0) : 1 ≤ nz (List.ofFn w) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  unfold nz
  have : 0 < List.countP (fun c : Fin 3 => decide (c ≠ 0)) (List.ofFn w) := by
    rw [List.countP_pos_iff]
    exact ⟨w i, List.mem_ofFn.mpr ⟨i, rfl⟩, by simpa using hi⟩
  omega

/-- Enumerating a finset sum by `Fin`. -/
lemma sum_fin_enum {α : Type} [DecidableEq α] (s : Finset α) (f : α → Matrix n n ℂ) :
    ∑ x ∈ s, f x = ∑ i : Fin s.card, f (s.equivFin.symm i) := by
  rw [← Finset.sum_coe_sort s f]
  exact (Equiv.sum_comp s.equivFin.symm (fun x => f x)).symm

lemma Dec_p (a : Fin 3 → Matrix n n ℂ) (h0 : a 0 ^ 2 + a 0 ^ 4 = 0) :
    Dec a 1 ((∑ c, a c) ^ 2 + (∑ c, a c) ^ 4) := by
  set s2 := (Finset.univ : Finset (Fin 2 → Fin 3)).erase 0
  set s4 := (Finset.univ : Finset (Fin 4 → Fin 3)).erase 0
  have hc2 : s2.card ≤ 9 := by
    calc s2.card ≤ (Finset.univ : Finset (Fin 2 → Fin 3)).card := Finset.card_erase_le
      _ = 9 := by simp [Finset.card_univ]
  have hc4 : s4.card ≤ 81 := by
    calc s4.card ≤ (Finset.univ : Finset (Fin 4 → Fin 3)).card := Finset.card_erase_le
      _ = 81 := by simp [Finset.card_univ]
  refine ⟨s2.card + s4.card, Fin.append (fun i => List.ofFn (s2.equivFin.symm i).1)
    (fun j => List.ofFn (s4.equivFin.symm j).1), by omega, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      have hm := (s2.equivFin.symm i).2
      have hne : (s2.equivFin.symm i).1 ≠ 0 := (Finset.mem_erase.mp hm).1
      exact ⟨nz_ofFn_pos 2 _ hne, by simp⟩
    · rw [Fin.append_right]
      have hm := (s4.equivFin.symm j).2
      have hne : (s4.equivFin.symm j).1 ≠ 0 := (Finset.mem_erase.mp hm).1
      exact ⟨nz_ofFn_pos 4 _ hne, by simp⟩
  · rw [pow_sum_words, pow_sum_words, sum_erase_zero, sum_erase_zero, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [sum_fin_enum s2, sum_fin_enum s4]
    have : a 0 ^ 2 + ∑ i : Fin s2.card, wlp a (List.ofFn (s2.equivFin.symm i).1) +
        (a 0 ^ 4 + ∑ i : Fin s4.card, wlp a (List.ofFn (s4.equivFin.symm i).1)) =
        (a 0 ^ 2 + a 0 ^ 4) + (∑ i : Fin s2.card, wlp a (List.ofFn (s2.equivFin.symm i).1) +
          ∑ i : Fin s4.card, wlp a (List.ofFn (s4.equivFin.symm i).1)) := by abel
    rw [this, h0, zero_add]

end Words

section Analytic

lemma choose_bound (J r : ℕ) (hr : r ≤ J) :
    (((J + r).choose r : ℕ) : ℝ) ≤ (2 * Real.exp 1 * J / r) ^ r := by
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0; simp
  have hrR : (0 : ℝ) < r := by exact_mod_cast hpos
  have h1 : (((J + r).choose r : ℕ) : ℝ) ≤ ((J + r : ℕ) : ℝ) ^ r / (r.factorial : ℝ) :=
    Nat.choose_le_pow_div r (J + r)
  have hfact : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have h2 : ((J + r : ℕ) : ℝ) ^ r ≤ (2 * (J : ℝ)) ^ r := by
    apply pow_le_pow_left₀ (by positivity)
    have : ((J + r : ℕ) : ℝ) = (J : ℝ) + r := by push_cast; ring
    rw [this]
    have : (r : ℝ) ≤ J := by exact_mod_cast hr
    linarith
  have h3 : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp r := Real.pow_div_factorial_le_exp _ hrR.le r
  have h3' : (1 : ℝ) / (r.factorial : ℝ) ≤ Real.exp r / (r : ℝ) ^ r := by
    have hrr : (0 : ℝ) < (r : ℝ) ^ r := pow_pos hrR r
    rw [div_le_div_iff₀ hfact hrr]
    rw [div_le_iff₀ hfact] at h3
    linarith
  have hexp : Real.exp (r : ℝ) = Real.exp 1 ^ r := by
    rw [← Real.exp_nat_mul]; ring_nf
  calc (((J + r).choose r : ℕ) : ℝ) ≤ ((J + r : ℕ) : ℝ) ^ r / (r.factorial : ℝ) := h1
    _ ≤ (2 * (J : ℝ)) ^ r / (r.factorial : ℝ) := by gcongr
    _ = (2 * (J : ℝ)) ^ r * (1 / (r.factorial : ℝ)) := by ring
    _ ≤ (2 * (J : ℝ)) ^ r * (Real.exp r / (r : ℝ) ^ r) := by gcongr
    _ = (2 * Real.exp 1 * J / r) ^ r := by
        rw [hexp, div_pow, mul_pow, mul_pow]; ring

lemma pow_eq_exp_log (x : ℝ) (hx : 0 < x) (k : ℕ) : x ^ k = Real.exp (k * Real.log x) := by
  rw [← Real.log_pow, Real.exp_log (pow_pos hx k)]

lemma jensen_bound (r u : ℕ) :
    (((r + 2 * u : ℕ) : ℝ) / 4) ^ (r + 2 * u) ≤ ((r : ℝ) / 2) ^ r * (u : ℝ) ^ (2 * u) := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    simp only [zero_add, pow_zero, one_mul, Nat.cast_mul, Nat.cast_ofNat]
    apply pow_le_pow_left₀ (by positivity)
    have : (0 : ℝ) ≤ u := Nat.cast_nonneg u
    linarith
  rcases Nat.eq_zero_or_pos u with hu | hu
  · subst hu
    simp only [mul_zero, add_zero, pow_zero, mul_one]
    apply pow_le_pow_left₀ (by positivity)
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  have ha : (0 : ℝ) < (r : ℝ) / 2 := by
    have : (0 : ℝ) < r := by exact_mod_cast hr
    linarith
  have hb : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr ha.le) (Set.mem_Ici.mpr hb.le)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hm : (((r + 2 * u : ℕ) : ℝ) / 4) = 1 / 2 * ((r : ℝ) / 2) + 1 / 2 * (u : ℝ) := by
    push_cast; ring
  have hpos : (0 : ℝ) < ((r + 2 * u : ℕ) : ℝ) / 4 := by rw [hm]; positivity
  rw [pow_eq_exp_log _ hpos, pow_eq_exp_log _ ha, pow_eq_exp_log _ hb, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [hm]
  have hcast : ((r + 2 * u : ℕ) : ℝ) = 4 * (1 / 2 * ((r : ℝ) / 2) + 1 / 2 * (u : ℝ)) := by
    push_cast; ring
  rw [hcast]
  push_cast
  nlinarith [hconv]

lemma key_bound (θ τ : ℝ) (J q r u : ℕ) (hθ0 : 0 ≤ θ) (hτ : 0 ≤ τ)
    (hθ : (J : ℝ) * θ ≤ 2 * τ) (hr : r ≤ J) (hu : u ≤ J) (hru : 2 * q ≤ r + u)
    (hτq : 8 * Real.exp 1 * τ ≤ q) (hq : 1 ≤ q) :
    θ ^ ((r : ℝ) / 2 + (u : ℝ)) * Real.sqrt (((J + r).choose r : ℕ) : ℝ) *
      (((J + u).choose u : ℕ) : ℝ) ≤ (8 * Real.exp 1 * τ / q) ^ q := by
  set C1 : ℝ := (((J + r).choose r : ℕ) : ℝ) with hC1
  set C2 : ℝ := (((J + u).choose u : ℕ) : ℝ) with hC2
  set e := Real.exp 1 with he
  have he0 : 0 < e := Real.exp_pos 1
  have hC1n : 0 ≤ C1 := Nat.cast_nonneg _
  have hC2n : 0 ≤ C2 := Nat.cast_nonneg _
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set m := r + 2 * u with hmdef
  have hm2q : 2 * q ≤ m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have : (2 : ℝ) * q ≤ m := by exact_mod_cast hm2q
    linarith
  -- squares
  have hB0 : 0 ≤ θ ^ ((r : ℝ) / 2 + (u : ℝ)) * Real.sqrt C1 * C2 := by positivity
  have hsq : (θ ^ ((r : ℝ) / 2 + (u : ℝ)) * Real.sqrt C1 * C2) ^ 2 = θ ^ m * C1 * C2 ^ 2 := by
    have h1 : (θ ^ ((r : ℝ) / 2 + (u : ℝ))) ^ 2 = θ ^ m := by
      rw [← Real.rpow_natCast (θ ^ ((r : ℝ) / 2 + (u : ℝ))) 2, ← Real.rpow_mul hθ0,
        ← Real.rpow_natCast θ m]
      congr 1
      rw [hmdef]; push_cast; ring
    rw [mul_pow, mul_pow, h1, Real.sq_sqrt hC1n]
  have hch1 := choose_bound J r hr
  have hch2 := choose_bound J u hu
  have step1 : θ ^ m * C1 * C2 ^ 2 ≤
      (2 * e * J * θ / r) ^ r * (2 * e * J * θ / u) ^ (2 * u) := by
    have hθm : θ ^ m = θ ^ r * (θ ^ u) ^ 2 := by
      rw [hmdef, pow_add, ← pow_mul]; ring_nf
    rw [hθm]
    have e1 : (2 * e * J * θ / r) ^ r = θ ^ r * (2 * e * J / r) ^ r := by
      rw [← mul_pow]; congr 1; ring
    have e2 : (2 * e * J * θ / u) ^ (2 * u) = (θ ^ u) ^ 2 * ((2 * e * J / u) ^ u) ^ 2 := by
      rw [mul_comm 2 u, pow_mul, ← mul_pow, ← mul_pow]; congr 2; ring
    rw [e1, e2]
    have hθr : 0 ≤ θ ^ r := pow_nonneg hθ0 r
    have hθu : 0 ≤ (θ ^ u) ^ 2 := by positivity
    calc θ ^ r * (θ ^ u) ^ 2 * C1 * C2 ^ 2 = (θ ^ r * C1) * ((θ ^ u) ^ 2 * C2 ^ 2) := by ring
      _ ≤ (θ ^ r * (2 * e * J / r) ^ r) * ((θ ^ u) ^ 2 * ((2 * e * J / u) ^ u) ^ 2) := by
          gcongr
      _ = θ ^ r * (2 * e * J / r) ^ r * ((θ ^ u) ^ 2 * ((2 * e * J / u) ^ u) ^ 2) := by ring
  have step2 : (2 * e * J * θ / r) ^ r * (2 * e * J * θ / u) ^ (2 * u) ≤
      (4 * e * τ / r) ^ r * (4 * e * τ / u) ^ (2 * u) := by
    have hb : 2 * e * J * θ ≤ 4 * e * τ := by nlinarith
    have hb0 : 0 ≤ 2 * e * J * θ := by positivity
    gcongr
  have step3 : (4 * e * τ / r) ^ r * (4 * e * τ / u) ^ (2 * u) =
      (4 * e * τ) ^ m / ((r : ℝ) ^ r * (u : ℝ) ^ (2 * u)) := by
    rw [div_pow, div_pow, hmdef, pow_add]; field_simp
  have hjen := jensen_bound r u
  have hden : (((m : ℕ) : ℝ) / 4) ^ m ≤ (r : ℝ) ^ r * (u : ℝ) ^ (2 * u) := by
    calc (((m : ℕ) : ℝ) / 4) ^ m ≤ ((r : ℝ) / 2) ^ r * (u : ℝ) ^ (2 * u) := hjen
      _ ≤ (r : ℝ) ^ r * (u : ℝ) ^ (2 * u) := by
          gcongr
          have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          linarith
  have hdenpos : (0 : ℝ) < (((m : ℕ) : ℝ) / 4) ^ m := by positivity
  have step4 : (4 * e * τ) ^ m / ((r : ℝ) ^ r * (u : ℝ) ^ (2 * u)) ≤
      (16 * e * τ / m) ^ m := by
    calc (4 * e * τ) ^ m / ((r : ℝ) ^ r * (u : ℝ) ^ (2 * u))
        ≤ (4 * e * τ) ^ m / ((((m : ℕ) : ℝ) / 4) ^ m) := by
          apply div_le_div_of_nonneg_left (by positivity) hdenpos hden
      _ = (16 * e * τ / m) ^ m := by
          rw [← div_pow]; congr 1; field_simp; ring
  have step5 : (16 * e * τ / m) ^ m ≤ (8 * e * τ / q) ^ (2 * q) := by
    have hb1 : 16 * e * τ / m ≤ 8 * e * τ / q := by
      rw [div_le_div_iff₀ hmpos (by linarith)]
      have : (2 : ℝ) * q ≤ m := by exact_mod_cast hm2q
      nlinarith [mul_nonneg he0.le hτ]
    have hb2 : 8 * e * τ / q ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hb3 : 0 ≤ 16 * e * τ / m := by positivity
    calc (16 * e * τ / m) ^ m ≤ (8 * e * τ / q) ^ m := by gcongr
      _ ≤ (8 * e * τ / q) ^ (2 * q) := pow_le_pow_of_le_one (by positivity) hb2 hm2q
  have hfinal : (θ ^ ((r : ℝ) / 2 + (u : ℝ)) * Real.sqrt C1 * C2) ^ 2 ≤
      ((8 * e * τ / q) ^ q) ^ 2 := by
    rw [hsq, ← pow_mul, mul_comm q 2]
    calc θ ^ m * C1 * C2 ^ 2 ≤ (2 * e * J * θ / r) ^ r * (2 * e * J * θ / u) ^ (2 * u) := step1
      _ ≤ (4 * e * τ / r) ^ r * (4 * e * τ / u) ^ (2 * u) := step2
      _ = (4 * e * τ) ^ m / ((r : ℝ) ^ r * (u : ℝ) ^ (2 * u)) := step3
      _ ≤ (16 * e * τ / m) ^ m := step4
      _ ≤ (8 * e * τ / q) ^ (2 * q) := step5
  have hR0 : 0 ≤ (8 * e * τ / q) ^ q := by positivity
  exact (pow_le_pow_iff_left₀ hB0 hR0 two_ne_zero).mp hfinal

end Analytic

section Conv

lemma card_filter_get (l : List (Fin 3)) (c : Fin 3) :
    (Finset.univ.filter fun i : Fin l.length => l.get i = c).card = l.count c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [Finset.card_filter]
    erw [Fin.sum_univ_succ]
    rw [List.count_cons]
    rw [Finset.card_filter] at ih
    simp only [List.length_cons, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ] at ih ⊢
    rw [ih]
    by_cases h : x = c
    · simp [h]; ring
    · simp [h]

lemma nz_eq_count (l : List (Fin 3)) : nz l = l.count 1 + l.count 2 := by
  induction l with
  | nil => simp [nz]
  | cons x xs ih =>
    unfold nz at ih ⊢
    rw [List.countP_cons, ih, List.count_cons, List.count_cons]
    fin_cases x <;> simp <;> omega

lemma ofFn_letter_eq {n : Type} (a : Fin 3 → Matrix n n ℂ) (l : List (Fin 3)) :
    (List.ofFn fun i : Fin l.length => a (l.get i)) = l.map a := by
  have : (fun i : Fin l.length => a (l.get i)) = a ∘ l.get := rfl
  rw [this, ← List.map_ofFn, List.ofFn_get]

end Conv

lemma spectral_eq'' {a b : Type} [Fintype a] [Fintype b] [DecidableEq b] (A : Matrix a b ℂ) :
    spectral A = ‖A‖ := by
  unfold spectral
  congr

lemma theta_bounds (δ αH αB : ℝ) (hδ : 0 ≤ δ) (hαH : 0 < αH) :
    0 ≤ thetaP (muP (kappa δ αH) (betaP δ αB)) ∧
      thetaP (muP (kappa δ αH) (betaP δ αB)) ≤ 2 * (alphaTot αH αB * δ) := by
  have hκ : kappa δ αH ^ 2 = δ * αH / 2 := by
    unfold kappa; rw [Real.sq_sqrt (by positivity)]
  have hβ : betaP δ αB ^ 2 = δ * αB ^ 2 / 4 := by
    unfold betaP; rw [div_pow, mul_pow, Real.sq_sqrt hδ]; ring
  have hμ : muP (kappa δ αH) (betaP δ αB) = δ * αH / 2 + δ * αB ^ 2 / 4 := by
    unfold muP; rw [hκ, hβ]
  set μ := muP (kappa δ αH) (betaP δ αB) with hμdef
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hθ : thetaP μ = 4 * μ / (1 + μ) ^ 2 := by
    unfold thetaP dP
    field_simp
    ring
  rw [hθ]
  constructor
  · positivity
  · have h1 : 4 * μ / (1 + μ) ^ 2 ≤ 4 * μ := by
      apply div_le_self (by positivity)
      nlinarith
    have h2 : 4 * μ ≤ 2 * (alphaTot αH αB * δ) := by
      rw [hμ]; unfold alphaTot; nlinarith [sq_nonneg αB]
    linarith

end W62

open W62 in

open W62 in
theorem solution {AH AB ι : Type} [Fintype AH] [Fintype AB] [Fintype ι]
    [DecidableEq AH] [DecidableEq AB] [DecidableEq ι] {m : ℕ} (J : ℕ) (oH : AH) (oB : AB)
    (T αH αB : ℝ) (hT : 0 ≤ T) (hαH : 0 < αH) (hαB : 0 < αB) (q : ℕ) (hq : 1 ≤ q)
    (hαδ : alphaTot αH αB * (T / J) ≤ 1 / 2) (hJq : 8 * q ≤ J)
    (hqτ : C0 * (alphaTot αH αB * T) ≤ q)
    (Hf : Fin J → Op ι) (Lf : Fin J → Fin m → Op ι) (UHf : Fin J → Op (AH × ι))
    (UBf : Fin J → Op (AB × Lab m × ι))
    (hU : ∀ j : Fin J, IsHermBlockEnc oH αH (UHf j) (Hf j) ∧ IsJumpEnc oB αB (UBf j) (Lf j)) :
    spectral (Polynomial.aeval (blk11 (Stranstd oH oB (T / J) αH αB UHf UBf)) (FPoly q)) ≤
      (C0 * (alphaTot αH αB * T) / q) ^ q := by
  have hJ : 1 ≤ J := by omega
  have hUHh : ∀ j, (UHf j).IsHermitian := fun j => (hU j).1.1
  have hUH2 : ∀ j, UHf j * UHf j = 1 := fun j => (hU j).1.2.1
  have hUBu : ∀ j, unitary (UBf j) := fun j => (hU j).2.1
  have hJR : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  set δ := T / (J : ℝ) with hδdef
  have hδ : 0 ≤ δ := div_nonneg hT hJR.le
  set a : Fin 3 → Matrix (KIdx J m AH AB ι) (KIdx J m AH AB ι) ℂ :=
    fun c => A1Aux.letTd oH oB δ αH αB UHf UBf c with ha
  have ha0 : a 0 = A1Aux.S11ztd oH oB UHf UBf := by simp [ha, A1Aux.letTd]
  have ha1 : a 1 = A1Aux.D1td oH oB δ αH αB UHf UBf := by simp [ha, A1Aux.letTd]
  have ha2 : a 2 = A1Aux.D0td oH oB δ αH αB UHf UBf := by simp [ha, A1Aux.letTd]
  have hX : blk11 (Stranstd oH oB δ αH αB UHf UBf) = ∑ c, a c := by
    rw [Fin.sum_univ_three, ha0, ha1, ha2, add_assoc, ← A1Aux.Dtd_split]
    unfold A1Aux.Dtd A1Aux.S11td
    abel
  have h0 : a 0 ^ 2 + a 0 ^ 4 = 0 := by
    rw [ha0]
    have hp := A1Aux.S11ztd_poly oH oB UHf UBf hUH2 hUBu
    calc A1Aux.S11ztd oH oB UHf UBf ^ 2 + A1Aux.S11ztd oH oB UHf UBf ^ 4 =
        A1Aux.S11ztd oH oB UHf UBf ^ 2 * (1 + A1Aux.S11ztd oH oB UHf UBf ^ 2) := by
          rw [mul_add, mul_one, ← pow_add]
      _ = 0 := hp
  set X := ∑ c, a c with hXdef
  have hF : Polynomial.aeval X (FPoly q) = ((1 / 2 : ℝ) ^ (2 * q)) • (X ^ 2 + X ^ 4) ^ (2 * q) := by
    simp only [FPoly, pPoly, map_pow, map_mul, map_add, map_one, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one]
    rw [smul_mul_assoc, one_mul, smul_pow, mul_add, mul_one, ← pow_add]
  obtain ⟨N, Ls, hN, hLs, hsum⟩ := Dec_pow a _ (Dec_p a h0) (2 * q)
  set τ := alphaTot αH αB * T with hτdef
  have hτ0 : 0 ≤ τ := by rw [hτdef]; unfold alphaTot; positivity
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hC0 : C0 = 20736 * (8 * Real.exp 1) := by unfold C0; ring
  have hτq : 8 * Real.exp 1 * τ ≤ q := by
    have : 8 * Real.exp 1 * τ ≤ C0 * τ := by
      rw [hC0]; nlinarith [mul_nonneg he0.le hτ0]
    linarith
  obtain ⟨hθ0, hθ1⟩ := theta_bounds δ αH αB hδ hαH
  set θ := thetaP (muP (kappa δ αH) (betaP δ αB)) with hθdef
  have hJθ : (J : ℝ) * θ ≤ 2 * τ := by
    have h1 : (J : ℝ) * θ ≤ J * (2 * (alphaTot αH αB * δ)) := by gcongr
    have h2 : (J : ℝ) * (2 * (alphaTot αH αB * δ)) = 2 * τ := by
      rw [hτdef, hδdef]; field_simp
    linarith
  have hword : ∀ i, ‖wlp a (Ls i)‖ ≤ (8 * Real.exp 1 * τ / q) ^ q := by
    intro i
    obtain ⟨hnz, hlen⟩ := hLs i
    have hA2 := A1Aux.word_bound_td oH oB δ αH αB UHf UBf hJ hδ hαH hαB hαδ hUHh hUH2 hUBu
      (fun j : Fin (Ls i).length => (Ls i).get j)
    rw [card_filter_get, card_filter_get] at hA2
    have hwp : A1Aux.Tw (fun t => A1Aux.letTd oH oB δ αH αB UHf UBf ((Ls i).get t)) =
        wlp a (Ls i) := by
      unfold A1Aux.Tw wlp
      rw [ofFn_letter_eq (fun c => A1Aux.letTd oH oB δ αH αB UHf UBf c) (Ls i)]
    rw [hwp] at hA2
    refine hA2.trans ?_
    have hc1 : (Ls i).count 1 ≤ (Ls i).length := List.count_le_length
    have hc2 : (Ls i).count 2 ≤ (Ls i).length := List.count_le_length
    have hnz' := nz_eq_count (Ls i)
    exact key_bound θ τ J q _ _ hθ0 hτ0 hJθ (by omega) (by omega) (by omega) hτq hq
  rw [spectral_eq'', hX, hF, hsum]
  have hsmul : ∀ (r : ℝ) (M : Matrix (KIdx J m AH AB ι) (KIdx J m AH AB ι) ℂ),
      r • M = (r : ℂ) • M := by
    intro r M; ext i j; simp
  rw [hsmul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsumle : ‖∑ i, wlp a (Ls i)‖ ≤ (N : ℝ) * (8 * Real.exp 1 * τ / q) ^ q := by
    calc ‖∑ i, wlp a (Ls i)‖ ≤ ∑ i, ‖wlp a (Ls i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, (8 * Real.exp 1 * τ / q) ^ q := Finset.sum_le_sum (fun i _ => hword i)
      _ = (N : ℝ) * (8 * Real.exp 1 * τ / q) ^ q := by simp
  have hNR : (N : ℝ) ≤ 90 ^ (2 * q) := by exact_mod_cast hN
  have hb0 : 0 ≤ (8 * Real.exp 1 * τ / q) ^ q := by positivity
  calc (1 / 2 : ℝ) ^ (2 * q) * ‖∑ i, wlp a (Ls i)‖
      ≤ (1 / 2 : ℝ) ^ (2 * q) * ((N : ℝ) * (8 * Real.exp 1 * τ / q) ^ q) := by gcongr
    _ ≤ (1 / 2 : ℝ) ^ (2 * q) * (90 ^ (2 * q) * (8 * Real.exp 1 * τ / q) ^ q) := by gcongr
    _ = 2025 ^ q * (8 * Real.exp 1 * τ / q) ^ q := by
        have h2025 : (1 / 2 : ℝ) ^ (2 * q) * 90 ^ (2 * q) = 2025 ^ q := by
          rw [pow_mul, pow_mul, ← mul_pow]; norm_num
        rw [← h2025]; ring
    _ ≤ 20736 ^ q * (8 * Real.exp 1 * τ / q) ^ q := by
        gcongr; norm_num
    _ = (C0 * τ / q) ^ q := by
        rw [← mul_pow, hC0]; congr 1; ring
