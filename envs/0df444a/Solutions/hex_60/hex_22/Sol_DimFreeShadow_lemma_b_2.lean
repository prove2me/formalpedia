-- Prove2me | solution 1 for DimFreeShadow.lemma_b_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:27:35.714407+00:00
-- url     : https://prove2.me/submissions/e5064f6d-61a6-404b-86d2-1980daf0694d

import Mathlib
import Definitions.hex_db.hex_93.Def_DimFreeShadow_labelEntropy
import Theorems.hex_84.hex_6b.Thm_QAlgorithms_Papers_Independent_Claimed50_P12_backgroundSSA
import Theorems.hex_a0.hex_4a.Thm_OAI_GAD_entropy_blockDiagonal
import Theorems.hex_bd.hex_f6.Thm_OAI_GAD_entropy_reindex
import Theorems.hex_16.hex_5f.Thm_OAI_GAD_entropy_diagonal

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped ComplexOrder Matrix
open QAlgorithms.Papers.Independent.Information100.P56 (entropy)

namespace W46B

/-! ### Entropy toolkit -/

theorem entropy_eq_gad {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    entropy ρ = OAI.GAD.entropy ρ := by
  unfold entropy OAI.GAD.entropy
  have e : (Real.negMulLog) = fun x => -(x * Real.log x) := by
    funext x; simp [Real.negMulLog]
  rw [e, cfc_neg, Matrix.trace_neg, Complex.neg_re]

theorem entropy_inst {ι : Type} [Fintype ι] (i1 i2 : DecidableEq ι) (ρ : Matrix ι ι ℂ) :
    @entropy ι _ i1 ρ = @entropy ι _ i2 ρ := by
  rw [Subsingleton.elim i1 i2]

theorem vn_eq {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    QAlgorithms.vnEntropy ρ = entropy ρ / Real.log 2 := by
  unfold QAlgorithms.vnEntropy entropy
  have e : (fun x : ℝ => x * Real.logb 2 x) = fun x => (Real.log 2)⁻¹ * (x * Real.log x) := by
    funext x; rw [Real.logb]; ring
  rw [e, cfc_const_mul _ _ _ (Real.continuous_mul_log.continuousOn), Matrix.trace_smul,
    Complex.smul_re, smul_eq_mul]
  ring

theorem entropy_reindex {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) :
    entropy (Matrix.reindex e e ρ) = entropy ρ := by
  rw [entropy_eq_gad, entropy_eq_gad]
  exact OAI.GAD.entropy_reindex e hρ

theorem entropy_blockDiagonal {ι μ : Type} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (A : μ → Matrix ι ι ℂ) (hA : ∀ m, (A m).IsHermitian) :
    entropy (Matrix.blockDiagonal A) = ∑ m, entropy (A m) := by
  rw [entropy_eq_gad]
  simp_rw [entropy_eq_gad]
  exact OAI.GAD.entropy_blockDiagonal A hA

theorem entropy_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    entropy (Matrix.diagonal (fun i => (p i : ℂ))) = ∑ i, Real.negMulLog (p i) := by
  rw [entropy_eq_gad]
  exact OAI.GAD.entropy_diagonal p

theorem entropy_zero {ι : Type} [Fintype ι] [DecidableEq ι] :
    entropy (0 : Matrix ι ι ℂ) = 0 := by
  have := entropy_diagonal (ι := ι) (fun _ => 0)
  simp only [Complex.ofReal_zero, Matrix.diagonal_zero, Real.negMulLog_zero,
    Finset.sum_const_zero] at this
  exact this

/-- Strong subadditivity, natural logarithm. -/
theorem ssa {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [Nonempty A] [Nonempty B] [Nonempty C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    entropy (QAlgorithms.traceRight (QAlgorithms.traceLeft ρ)) + entropy ρ ≤
      entropy (QAlgorithms.Papers.Independent.Dependency50.P21.marginalAB ρ) +
        entropy (QAlgorithms.traceLeft ρ) := by
  have h := QAlgorithms.Papers.Independent.Claimed50.P12.backgroundSSA ρ ⟨hρ, htr⟩
  unfold QAlgorithms.Papers.Independent.Claimed50.P12.cmi at h
  simp only [vn_eq] at h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : 0 ≤ (entropy (QAlgorithms.Papers.Independent.Dependency50.P21.marginalAB ρ) +
      entropy (QAlgorithms.traceLeft ρ) -
      entropy (QAlgorithms.traceRight (QAlgorithms.traceLeft ρ)) - entropy ρ) / Real.log 2 := by
    convert h using 1
    rw [sub_div, sub_div, add_div]
  have := (div_nonneg_iff.mp h2)
  rcases this with ⟨h3, _⟩ | ⟨_, h4⟩
  · linarith
  · linarith

end W46B

namespace W46B

/-! ### The classical label -/

section label

variable {A Z : Type} [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq Z]

theorem nonempty_of_trace {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) (h : ρ.trace = 1) :
    Nonempty ι := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have : ρ.trace = 0 := by simp [Matrix.trace]
  rw [this] at h
  exact zero_ne_one h

/-- The diagonal blocks of a block-diagonal matrix. -/
def blk (ω : Matrix (A × Z) (A × Z) ℂ) (a : A) : Matrix Z Z ℂ := fun z z' => ω (a, z) (a, z')

theorem blk_herm (ω : Matrix (A × Z) (A × Z) ℂ) (h : ω.IsHermitian) (a : A) :
    (blk ω a).IsHermitian := by
  ext z z'
  have := congrFun (congrFun h (a, z)) (a, z')
  simpa [blk, Matrix.conjTranspose_apply] using this

theorem entropy_of_classical (ω : Matrix (A × Z) (A × Z) ℂ) (h : ω.IsHermitian)
    (hcl : ∀ a a' : A, a ≠ a' → ∀ z z' : Z, ω (a, z) (a', z') = 0) :
    entropy ω = ∑ a, entropy (blk ω a) := by
  have e : ω = Matrix.reindex (Equiv.prodComm Z A) (Equiv.prodComm Z A)
      (Matrix.blockDiagonal (blk ω)) := by
    ext ⟨a, z⟩ ⟨a', z'⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply', blk]
    by_cases haa : a = a'
    · subst haa; simp
    · rw [if_neg haa, hcl a a' haa z z']
  have hbd : (Matrix.blockDiagonal (blk ω)).IsHermitian :=
    Matrix.isHermitian_blockDiagonal_iff.mpr (blk_herm ω h)
  have h1 := congrArg entropy e
  rw [h1, entropy_reindex _ _ hbd, entropy_blockDiagonal _ (blk_herm ω h)]

/-- The label doubled: `Σ_a |a⟩⟨a| ⊗ ω_a ⊗ |a⟩⟨a|`. -/
def dbl (ω : Matrix (A × Z) (A × Z) ℂ) : Matrix (A × (Z × A)) (A × (Z × A)) ℂ :=
  fun p q => if p.1 = p.2.2 ∧ q.1 = q.2.2 then ω (p.1, p.2.1) (q.1, q.2.1) else 0

theorem dbl_psd (ω : Matrix (A × Z) (A × Z) ℂ) (h : ω.PosSemidef) : (dbl ω).PosSemidef := by
  set d : A × (Z × A) → ℂ := fun p => if p.1 = p.2.2 then 1 else 0 with hd
  have e : dbl ω = (Matrix.diagonal d)ᴴ *
      (ω.submatrix (fun p : A × (Z × A) => (p.1, p.2.1)) (fun p => (p.1, p.2.1))) *
      Matrix.diagonal d := by
    ext p q
    simp only [dbl, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.submatrix_apply, hd, Pi.star_apply]
    by_cases h1 : p.1 = p.2.2 <;> by_cases h2 : q.1 = q.2.2 <;> simp [h1, h2]
  rw [e]
  exact (h.submatrix _).conjTranspose_mul_mul_same _

theorem dbl_trace (ω : Matrix (A × Z) (A × Z) ℂ) : (dbl ω).trace = ω.trace := by
  simp only [Matrix.trace, Matrix.diag, dbl]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem dbl_marginalAB (ω : Matrix (A × Z) (A × Z) ℂ)
    (hcl : ∀ a a' : A, a ≠ a' → ∀ z z' : Z, ω (a, z) (a', z') = 0) :
    QAlgorithms.Papers.Independent.Dependency50.P21.marginalAB (dbl ω) = ω := by
  ext ⟨a, z⟩ ⟨a', z'⟩
  simp only [QAlgorithms.Papers.Independent.Dependency50.P21.marginalAB, dbl]
  by_cases haa : a = a'
  · subst haa
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · rw [hcl a a' haa z z']
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : a = b
    · subst hb; simp [haa]
    · simp [hb]

theorem dbl_traceLeft (ω : Matrix (A × Z) (A × Z) ℂ)
    (hcl : ∀ a a' : A, a ≠ a' → ∀ z z' : Z, ω (a, z) (a', z') = 0) :
    QAlgorithms.traceLeft (dbl ω) =
      Matrix.reindex (Equiv.prodComm A Z) (Equiv.prodComm A Z) ω := by
  ext ⟨z, c⟩ ⟨z', c'⟩
  simp only [QAlgorithms.traceLeft, dbl, Matrix.of_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [Finset.sum_eq_single c]
  · by_cases hcc : c = c'
    · subst hcc; simp
    · simp [hcc, hcl c c' hcc z z']
  · intro b _ hb; simp [hb]
  · simp

theorem dbl_traceRight_traceLeft (ω : Matrix (A × Z) (A × Z) ℂ)
    (hcl : ∀ a a' : A, a ≠ a' → ∀ z z' : Z, ω (a, z) (a', z') = 0) :
    QAlgorithms.traceRight (QAlgorithms.traceLeft (dbl ω)) = QAlgorithms.traceLeft ω := by
  rw [dbl_traceLeft ω hcl]
  ext z z'
  simp [QAlgorithms.traceRight, QAlgorithms.traceLeft, Matrix.reindex_apply]

theorem dbl_entropy (ω : Matrix (A × Z) (A × Z) ℂ) (h : ω.IsHermitian)
    (hcl : ∀ a a' : A, a ≠ a' → ∀ z z' : Z, ω (a, z) (a', z') = 0) :
    entropy (dbl ω) = entropy ω := by
  set D : A → Matrix (A × Z) (A × Z) ℂ :=
    fun b x y => if x.1 = b ∧ y.1 = b then ω x y else 0 with hD
  have hDh : ∀ b, (D b).IsHermitian := by
    intro b
    ext x y
    rw [Matrix.conjTranspose_apply]
    have := congrFun (congrFun h x) y
    rw [Matrix.conjTranspose_apply] at this
    simp only [hD]
    by_cases h1 : x.1 = b <;> by_cases h2 : y.1 = b <;> simp [h1, h2, this]
  have e : dbl ω = Matrix.reindex (Equiv.prodAssoc A Z A) (Equiv.prodAssoc A Z A)
      (Matrix.blockDiagonal D) := by
    ext ⟨a, z, b⟩ ⟨a', z', b'⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply]
    rw [Matrix.blockDiagonal_apply]
    simp only [dbl, hD]
    by_cases hb : b = b'
    · subst hb
      by_cases h1 : a = b <;> by_cases h2 : a' = b <;> simp [h1, h2]
    · by_cases h1 : a = b
      · by_cases h2 : a' = b'
        · subst h1; subst h2; simp [hcl a a' hb z z']
        · simp [h2, hb]
      · simp [h1, hb]
  have hbd : (Matrix.blockDiagonal D).IsHermitian :=
    Matrix.isHermitian_blockDiagonal_iff.mpr hDh
  have h1 := congrArg entropy e
  rw [h1, entropy_reindex _ _ hbd, entropy_blockDiagonal _ hDh, entropy_of_classical ω h hcl]
  apply Finset.sum_congr rfl
  intro b _
  have hDcl : ∀ a a' : A, a ≠ a' → ∀ z z' : Z, D b (a, z) (a', z') = 0 := by
    intro a a' haa z z'
    simp only [hD]
    split_ifs with hab
    · exact hcl a a' haa z z'
    · rfl
  rw [entropy_of_classical (D b) (hDh b) hDcl]
  have hblk : ∀ a, blk (D b) a = if a = b then blk ω b else 0 := by
    intro a
    ext z z'
    by_cases hab : a = b
    · subst hab; simp [blk, hD]
    · simp [blk, hD, hab]
  simp_rw [hblk]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ hab; simp [hab, entropy_zero]
  · simp

/-- Conditional entropy of a classical label is nonnegative: `S(Q) ≤ S(JQ)`. -/
theorem entropy_traceLeft_le (ω : Matrix (A × Z) (A × Z) ℂ) (h : ω.PosSemidef)
    (htr : ω.trace = 1)
    (hcl : ∀ a a' : A, a ≠ a' → ∀ z z' : Z, ω (a, z) (a', z') = 0) :
    entropy (QAlgorithms.traceLeft ω) ≤ entropy ω := by
  haveI hne : Nonempty (A × Z) := nonempty_of_trace ω htr
  haveI : Nonempty A := ⟨hne.some.1⟩
  haveI : Nonempty Z := ⟨hne.some.2⟩
  have hs := ssa (dbl ω) (dbl_psd ω h) (by rw [dbl_trace, htr])
  rw [dbl_traceRight_traceLeft ω hcl, dbl_marginalAB ω hcl, dbl_traceLeft ω hcl,
    entropy_reindex _ _ h.1, dbl_entropy ω h.1 hcl] at hs
  linarith

theorem traceRight_classical (ω : Matrix (A × Z) (A × Z) ℂ) (h : ω.IsHermitian)
    (hcl : ∀ a a' : A, a ≠ a' → ∀ z z' : Z, ω (a, z) (a', z') = 0) :
    QAlgorithms.traceRight ω =
      Matrix.diagonal (fun a => (((∑ z, ω (a, z) (a, z)).re : ℝ) : ℂ)) := by
  ext a a'
  simp only [QAlgorithms.traceRight, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases haa : a = a'
  · subst haa
    rw [if_pos rfl]
    rw [Complex.re_sum, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro z _
    exact (h.coe_re_apply_self (a, z)).symm
  · rw [if_neg haa]
    apply Finset.sum_eq_zero
    intro z _
    exact hcl a a' haa z z

end label

end W46B

namespace W46B

/-! ### Partial traces -/

section ptrace

theorem marginalAB_psd {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W] [DecidableEq X]
    [DecidableEq Y] [DecidableEq W]
    (ρ : Matrix (X × (Y × W)) (X × (Y × W)) ℂ) (h : ρ.PosSemidef) :
    (QAlgorithms.Papers.Independent.Dependency50.P21.marginalAB ρ).PosSemidef := by
  have e : QAlgorithms.Papers.Independent.Dependency50.P21.marginalAB ρ =
      ∑ c : W, (Matrix.of (fun (p : X × (Y × W)) (q : X × Y) =>
          if p = (q.1, (q.2, c)) then (1 : ℂ) else 0))ᴴ * ρ *
        Matrix.of (fun (p : X × (Y × W)) (q : X × Y) => if p = (q.1, (q.2, c)) then (1 : ℂ) else 0) := by
    ext p q
    simp only [QAlgorithms.Papers.Independent.Dependency50.P21.marginalAB, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro c _
    rw [Matrix.mul_apply]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, ite_mul, mul_ite,
      Finset.sum_ite_eq', Finset.sum_ite_eq]
  rw [e]
  exact Matrix.posSemidef_sum _ (fun c _ => h.conjTranspose_mul_mul_same _)

theorem marginalAB_trace {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W]
    (ρ : Matrix (X × (Y × W)) (X × (Y × W)) ℂ) :
    (QAlgorithms.Papers.Independent.Dependency50.P21.marginalAB ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, QAlgorithms.Papers.Independent.Dependency50.P21.marginalAB]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]

end ptrace

end W46B

namespace W46B

/-! ### Prefix marginals -/

section pref

variable {A : Type} [Fintype A] [DecidableEq A] {N : ℕ} {Q : Fin N → Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]

/-- Splitting off the register `t` of a `(t+1)`-prefix. -/
def eT (t : ℕ) (h : t + 1 ≤ N) :
    ((i : Fin t) → Q (Fin.castLE (Nat.le_of_succ_le h) i)) × Q (Fin.castLE h (Fin.last t)) ≃
      ((i : Fin (t + 1)) → Q (Fin.castLE h i)) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun i => Q (Fin.castLE h i)))

theorem snoc_iff (t : ℕ) (h : t + 1 ≤ N) (z : (i : Fin N) → Q i)
    (x : (i : Fin t) → Q (Fin.castLE (Nat.le_of_succ_le h) i))
    (c : Q (Fin.castLE h (Fin.last t))) :
    (∀ i : Fin (t + 1), z (Fin.castLE h i) = eT t h (x, c) i) ↔
      (∀ i : Fin t, z (Fin.castLE (Nat.le_of_succ_le h) i) = x i) ∧
        z (Fin.castLE h (Fin.last t)) = c := by
  rw [Fin.forall_fin_succ']
  simp only [eT, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last]
  rfl

theorem tail_iff (t : ℕ) (h : t + 1 ≤ N) (z z' : (i : Fin N) → Q i) :
    ((∀ i : Fin N, t + 1 ≤ (i : ℕ) → z i = z' i) ∧
        z (Fin.castLE h (Fin.last t)) = z' (Fin.castLE h (Fin.last t))) ↔
      (∀ i : Fin N, t ≤ (i : ℕ) → z i = z' i) := by
  constructor
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.eq_or_lt_of_le hi with hit | hit
    · have : i = Fin.castLE h (Fin.last t) := Fin.ext (by simp [hit])
      rw [this]; exact h2
    · exact h1 i hit
  · intro h1
    exact ⟨fun i hi => h1 i (by omega), h1 _ (by simp)⟩

theorem sum_snoc (t : ℕ) (h : t + 1 ≤ N) (z z' : (i : Fin N) → Q i)
    (x x' : (i : Fin t) → Q (Fin.castLE (Nat.le_of_succ_le h) i)) (w : ℂ) :
    ∑ c : Q (Fin.castLE h (Fin.last t)),
      (if (∀ i : Fin (t + 1), z (Fin.castLE h i) = eT t h (x, c) i) ∧
          (∀ i : Fin (t + 1), z' (Fin.castLE h i) = eT t h (x', c) i) ∧
          (∀ i : Fin N, t + 1 ≤ (i : ℕ) → z i = z' i) then w else 0) =
      if (∀ i : Fin t, z (Fin.castLE (Nat.le_of_succ_le h) i) = x i) ∧
          (∀ i : Fin t, z' (Fin.castLE (Nat.le_of_succ_le h) i) = x' i) ∧
          (∀ i : Fin N, t ≤ (i : ℕ) → z i = z' i) then w else 0 := by
  rw [Finset.sum_eq_single (z (Fin.castLE h (Fin.last t)))]
  · apply if_congr _ rfl rfl
    rw [snoc_iff, snoc_iff, ← tail_iff t h z z']
    constructor
    · rintro ⟨⟨h1, -⟩, ⟨h2, h3⟩, h4⟩; exact ⟨h1, h2, h4, h3.symm⟩
    · rintro ⟨h1, h2, h4, h3⟩; exact ⟨⟨h1, rfl⟩, ⟨h2, h3.symm⟩, h4⟩
  · intro c _ hc
    rw [if_neg]
    rintro ⟨h1, -, -⟩
    rw [snoc_iff] at h1
    exact hc h1.2.symm
  · intro hn; exact absurd (Finset.mem_univ _) hn

end pref

end W46B

namespace W46B

section pref2

variable {A : Type} [Fintype A] [DecidableEq A] {N : ℕ} {Q : Fin N → Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]

open DimFreeShadow

theorem traceLeft_herm {X Y : Type} [Fintype X] (M : Matrix (X × Y) (X × Y) ℂ)
    (h : M.IsHermitian) : (QAlgorithms.traceLeft M).IsHermitian := by
  ext y y'
  simp only [Matrix.conjTranspose_apply, QAlgorithms.traceLeft, Matrix.of_apply, star_sum]
  apply Finset.sum_congr rfl
  intro a _
  have := congrFun (congrFun h (a, y)) (a, y')
  rw [Matrix.conjTranspose_apply] at this
  exact this

theorem trace_submatrix_equiv {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix Y Y ℂ)
    (e : X ≃ Y) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact e.sum_comp (fun y => M y y)

/-- The `(t+1)`-prefix marginal with the last register split off. -/
noncomputable def Rt (ω : Matrix (A × ((i : Fin N) → Q i)) (A × ((i : Fin N) → Q i)) ℂ) (t : ℕ)
    (h : t + 1 ≤ N) :
    Matrix (A × (((i : Fin t) → Q (Fin.castLE (Nat.le_of_succ_le h) i)) ×
        Q (Fin.castLE h (Fin.last t))))
      (A × (((i : Fin t) → Q (Fin.castLE (Nat.le_of_succ_le h) i)) ×
        Q (Fin.castLE h (Fin.last t)))) ℂ :=
  (prefixMarginal ω (t + 1) h).submatrix (fun p => (p.1, eT t h p.2)) (fun p => (p.1, eT t h p.2))

theorem marginalAB_Rt (ω : Matrix (A × ((i : Fin N) → Q i)) (A × ((i : Fin N) → Q i)) ℂ)
    (t : ℕ) (h : t + 1 ≤ N) :
    QAlgorithms.Papers.Independent.Dependency50.P21.marginalAB (Rt ω t h) =
      prefixMarginal ω t (Nat.le_of_succ_le h) := by
  ext ⟨a, x⟩ ⟨a', x'⟩
  simp only [QAlgorithms.Papers.Independent.Dependency50.P21.marginalAB, Rt,
    Matrix.submatrix_apply, prefixMarginal, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z' _
  exact sum_snoc t h z z' x x' _

theorem trtl_Rt (ω : Matrix (A × ((i : Fin N) → Q i)) (A × ((i : Fin N) → Q i)) ℂ)
    (t : ℕ) (h : t + 1 ≤ N) :
    QAlgorithms.traceRight (QAlgorithms.traceLeft (Rt ω t h)) =
      QAlgorithms.traceLeft (prefixMarginal ω t (Nat.le_of_succ_le h)) := by
  rw [← marginalAB_Rt ω t h]
  ext x x'
  simp only [QAlgorithms.traceRight, QAlgorithms.traceLeft, Matrix.of_apply,
    QAlgorithms.Papers.Independent.Dependency50.P21.marginalAB]
  exact Finset.sum_comm

theorem tl_Rt (ω : Matrix (A × ((i : Fin N) → Q i)) (A × ((i : Fin N) → Q i)) ℂ)
    (t : ℕ) (h : t + 1 ≤ N) :
    QAlgorithms.traceLeft (Rt ω t h) = Matrix.reindex (eT t h).symm (eT t h).symm
      (QAlgorithms.traceLeft (prefixMarginal ω (t + 1) h)) := by
  ext x x'
  simp [QAlgorithms.traceLeft, Rt, Matrix.reindex_apply]

theorem Rt_eq (ω : Matrix (A × ((i : Fin N) → Q i)) (A × ((i : Fin N) → Q i)) ℂ)
    (t : ℕ) (h : t + 1 ≤ N) :
    Rt ω t h = Matrix.reindex (Equiv.prodCongr (Equiv.refl A) (eT t h)).symm
      (Equiv.prodCongr (Equiv.refl A) (eT t h)).symm (prefixMarginal ω (t + 1) h) := by
  ext p q
  rfl

theorem pm_top_apply (ω : Matrix (A × ((i : Fin N) → Q i)) (A × ((i : Fin N) → Q i)) ℂ)
    (p q : A × ((i : Fin N) → Q i)) : prefixMarginal ω N le_rfl p q = ω p q := by
  obtain ⟨a, y⟩ := p
  obtain ⟨a', y'⟩ := q
  simp only [prefixMarginal, Matrix.of_apply]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single y']
    · rw [if_pos]
      exact ⟨fun i => rfl, fun i => rfl, fun i hi => absurd i.isLt (by omega)⟩
    · intro z' _ hz'
      rw [if_neg]
      rintro ⟨-, h2, -⟩
      exact hz' (funext fun i => h2 i)
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · intro z _ hz
    apply Finset.sum_eq_zero
    intro z' _
    rw [if_neg]
    rintro ⟨h1, -, -⟩
    exact hz (funext fun i => h1 i)
  · intro hn; exact absurd (Finset.mem_univ _) hn

theorem pm_top (ω : Matrix (A × ((i : Fin N) → Q i)) (A × ((i : Fin N) → Q i)) ℂ) :
    prefixMarginal ω N le_rfl = ω :=
  funext fun p => funext fun q => pm_top_apply ω p q

end pref2

end W46B

namespace W46B

section pref3

variable {A : Type} [Fintype A] [DecidableEq A] {N : ℕ} {Q : Fin N → Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]

open DimFreeShadow

theorem traceRight_herm {X Y : Type} [Fintype Y] (M : Matrix (X × Y) (X × Y) ℂ)
    (h : M.IsHermitian) : (QAlgorithms.traceRight M).IsHermitian := by
  ext x x'
  simp only [Matrix.conjTranspose_apply, QAlgorithms.traceRight, Matrix.of_apply, star_sum]
  apply Finset.sum_congr rfl
  intro b _
  have := congrFun (congrFun h (x, b)) (x', b)
  rw [Matrix.conjTranspose_apply] at this
  exact this

theorem entropy_one {ι : Type} [Fintype ι] [DecidableEq ι] : entropy (1 : Matrix ι ι ℂ) = 0 := by
  have := entropy_diagonal (ι := ι) (fun _ => 1)
  simp only [Complex.ofReal_one, Matrix.diagonal_one, Real.negMulLog_one,
    Finset.sum_const_zero] at this
  exact this

theorem pm_density (ω : Matrix (A × ((i : Fin N) → Q i)) (A × ((i : Fin N) → Q i)) ℂ)
    (hpsd : ω.PosSemidef) (htr : ω.trace = 1) :
    ∀ m t (h : t + m = N), (prefixMarginal ω t (by omega)).PosSemidef ∧
      (prefixMarginal ω t (by omega)).trace = 1 := by
  intro m
  induction m with
  | zero =>
    intro t h
    obtain rfl : t = N := by omega
    rw [pm_top]
    exact ⟨hpsd, htr⟩
  | succ m ih =>
    intro t h
    have h1 : t + 1 ≤ N := by omega
    obtain ⟨hp, ht⟩ := ih (t + 1) (by omega)
    rw [← marginalAB_Rt ω t h1]
    refine ⟨marginalAB_psd _ ?_, ?_⟩
    · unfold Rt; exact hp.submatrix _
    · rw [marginalAB_trace, Rt_eq, Matrix.reindex_apply, trace_submatrix_equiv]
      exact ht

theorem pm_zero_apply (ω : Matrix (A × ((i : Fin N) → Q i)) (A × ((i : Fin N) → Q i)) ℂ)
    (h : 0 ≤ N) (a a' : A) (u u' : (i : Fin 0) → Q (Fin.castLE h i)) :
    prefixMarginal ω 0 h (a, u) (a', u') = QAlgorithms.traceRight ω a a' := by
  simp only [prefixMarginal, Matrix.of_apply, QAlgorithms.traceRight]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single z]
  · rw [if_pos]
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i _ => rfl⟩
  · intro z' _ hz'
    rw [if_neg]
    rintro ⟨-, -, h3⟩
    exact hz' (funext fun i => (h3 i (Nat.zero_le _)).symm)
  · intro hn; exact absurd (Finset.mem_univ _) hn

theorem entropy_pm_zero (ω : Matrix (A × ((i : Fin N) → Q i)) (A × ((i : Fin N) → Q i)) ℂ)
    (h : ω.IsHermitian) :
    entropy (prefixMarginal ω 0 (Nat.zero_le N)) = entropy (QAlgorithms.traceRight ω) := by
  have e : prefixMarginal ω 0 (Nat.zero_le N) =
      Matrix.reindex (Equiv.prodUnique A ((i : Fin 0) → Q (Fin.castLE (Nat.zero_le N) i))).symm
        (Equiv.prodUnique A ((i : Fin 0) → Q (Fin.castLE (Nat.zero_le N) i))).symm
        (QAlgorithms.traceRight ω) := by
    ext ⟨a, u⟩ ⟨a', u'⟩
    rw [pm_zero_apply]
    simp [Matrix.reindex_apply]
  rw [e, entropy_reindex _ _ (traceRight_herm ω h)]

theorem tl_pm_zero (ω : Matrix (A × ((i : Fin N) → Q i)) (A × ((i : Fin N) → Q i)) ℂ)
    (htr : ω.trace = 1) :
    QAlgorithms.traceLeft (prefixMarginal ω 0 (Nat.zero_le N)) = 1 := by
  ext u u'
  have : u = u' := Subsingleton.elim u u'
  subst this
  simp only [QAlgorithms.traceLeft, Matrix.of_apply, Matrix.one_apply_eq, pm_zero_apply]
  rw [← htr]
  simp only [Matrix.trace, Matrix.diag, QAlgorithms.traceRight, Matrix.of_apply]
  rw [Fintype.sum_prod_type]

end pref3

end W46B

namespace W46B

section pref4

variable {A : Type} [Fintype A] [DecidableEq A] {N : ℕ} {Q : Fin N → Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]

open DimFreeShadow

theorem cmi_nonneg (ω : Matrix (A × ((i : Fin N) → Q i)) (A × ((i : Fin N) → Q i)) ℂ)
    (hpsd : ω.PosSemidef) (htr : ω.trace = 1) (t : Fin N) : 0 ≤ prefixCondMI ω t := by
  have h1 : t.val + 1 ≤ N := t.isLt
  obtain ⟨hp, ht⟩ := pm_density ω hpsd htr (N - (t.val + 1)) (t.val + 1) (by omega)
  have hR : (Rt ω t.val h1).PosSemidef := by unfold Rt; exact hp.submatrix _
  have hRtr : (Rt ω t.val h1).trace = 1 := by
    rw [Rt_eq, Matrix.reindex_apply, trace_submatrix_equiv]; exact ht
  have hne : Nonempty (A × ((i : Fin N) → Q i)) := nonempty_of_trace ω htr
  obtain ⟨a0, z0⟩ := hne.some
  haveI : Nonempty A := ⟨a0⟩
  haveI : Nonempty ((i : Fin t.val) → Q (Fin.castLE (Nat.le_of_succ_le h1) i)) :=
    ⟨fun i => z0 _⟩
  haveI : Nonempty (Q (Fin.castLE h1 (Fin.last t.val))) := ⟨z0 _⟩
  have hs := ssa (Rt ω t.val h1) hR hRtr
  rw [trtl_Rt, marginalAB_Rt, tl_Rt, entropy_reindex _ _ (traceLeft_herm _ hp.1)] at hs
  rw [Rt_eq, entropy_reindex _ _ hp.1] at hs
  unfold prefixCondMI
  linarith

theorem chain_rule (ω : Matrix (A × ((i : Fin N) → Q i)) (A × ((i : Fin N) → Q i)) ℂ)
    (hpsd : ω.PosSemidef) (htr : ω.trace = 1) :
    ∑ t : Fin N, prefixCondMI ω t = labelMutualInfo ω := by
  set g : ℕ → ℝ := fun s => if h : s ≤ N then entropy (prefixMarginal ω s h) else 0 with hg
  set g' : ℕ → ℝ := fun s =>
    if h : s ≤ N then entropy (QAlgorithms.traceLeft (prefixMarginal ω s h)) else 0 with hg'
  have hterm : ∀ t : Fin N, prefixCondMI ω t =
      (g t - g (t + 1)) - (g' t - g' (t + 1)) := by
    intro t
    have h1 : (t : ℕ) + 1 ≤ N := t.isLt
    simp only [hg, hg', dif_pos t.isLt.le, dif_pos h1]
    unfold prefixCondMI
    ring
  rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_sub_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun t => g t - g (t + 1)) N,
    Fin.sum_univ_eq_sum_range (fun t => g' t - g' (t + 1)) N]
  rw [Finset.sum_range_sub', Finset.sum_range_sub']
  simp only [hg, hg', dif_pos (Nat.zero_le N), dif_pos (le_refl N)]
  rw [entropy_pm_zero ω hpsd.1, tl_pm_zero ω htr, entropy_one, pm_top]
  unfold labelMutualInfo
  ring

theorem labelEntropy_le (ω : Matrix (A × ((i : Fin N) → Q i)) (A × ((i : Fin N) → Q i)) ℂ)
    (hpsd : ω.PosSemidef) (htr : ω.trace = 1) (k : ℕ) (hk : Fintype.card A ≤ k) :
    labelEntropy ω ≤ Real.log k := by
  unfold labelEntropy
  set p : A → ℝ := fun a => (∑ z, ω (a, z) (a, z)).re with hp
  have hp0 : ∀ a, 0 ≤ p a := by
    intro a
    simp only [hp, Complex.re_sum]
    exact Finset.sum_nonneg (fun z _ => (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := (a, z)))).1)
  have hp1 : ∑ a, p a = 1 := by
    simp only [hp, ← Complex.re_sum]
    have : ∑ a, ∑ z, ω (a, z) (a, z) = ω.trace := by
      simp only [Matrix.trace, Matrix.diag]
      rw [Fintype.sum_prod_type]
    rw [this, htr, Complex.one_re]
  have hne : Nonempty (A × ((i : Fin N) → Q i)) := nonempty_of_trace ω htr
  haveI : Nonempty A := ⟨hne.some.1⟩
  set n : ℕ := Fintype.card A with hn
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := Fintype.card_pos
    exact_mod_cast this
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := fun _ => 1 / (n : ℝ))
    (p := p) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]; field_simp)
    (fun a _ => hp0 a)
  simp only [smul_eq_mul, ← Finset.mul_sum, hp1, mul_one] at hJ
  have hneg : Real.negMulLog (1 / (n : ℝ)) = (1 / (n : ℝ)) * Real.log n := by
    rw [Real.negMulLog, one_div, Real.log_inv]; ring
  rw [hneg] at hJ
  have h2 : ∑ a, Real.negMulLog (p a) ≤ Real.log n := by
    have := mul_le_mul_of_nonneg_left hJ hnpos.le
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hnpos.ne', one_mul, one_mul] at this
    exact this
  have h3 : Real.log n ≤ Real.log k := Real.log_le_log hnpos (by exact_mod_cast hk)
  linarith

end pref4

end W46B

open DimFreeShadow W46B

theorem solution {A : Type} [Fintype A] [DecidableEq A] {N : ℕ} {Q : Fin N → Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (ω : Matrix (A × ((i : Fin N) → Q i)) (A × ((i : Fin N) → Q i)) ℂ)
    (hpsd : ω.PosSemidef) (htr : ω.trace = 1)
    (hcl : ∀ a a' : A, a ≠ a' → ∀ z z' : (i : Fin N) → Q i, ω (a, z) (a', z') = 0)
    (k : ℕ) (hk : Fintype.card A ≤ k) :
    ∑ t : Fin N, prefixCondMI ω t = labelMutualInfo ω ∧
    labelMutualInfo ω ≤ labelEntropy ω ∧
    labelEntropy ω ≤ Real.log k ∧
    ∀ t : Fin N, 0 ≤ prefixCondMI ω t := by
  refine ⟨chain_rule ω hpsd htr, ?_, labelEntropy_le ω hpsd htr k hk,
    fun t => cmi_nonneg ω hpsd htr t⟩
  unfold labelMutualInfo labelEntropy
  have h1 := entropy_traceLeft_le ω hpsd htr hcl
  rw [traceRight_classical ω hpsd.1 hcl, entropy_diagonal]
  linarith
