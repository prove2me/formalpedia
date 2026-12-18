-- Prove2me | solution 1 for DimFreeShadow.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:18:31.475144+00:00
-- url     : https://prove2.me/submissions/9d2d5796-89a8-4192-92f8-831a6c2172b8

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_30.hex_67.Def_WildeQIT_fidelity
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_22.hex_da.Def_QAlgorithms_Papers_Independent_Dependency50_P21
import Definitions.hex_50.hex_fd.Def_WildeQIT_Recover_spectralFun
import Theorems.hex_90.hex_c5.Thm_WildeQIT_Recover_theorem_12_5_1
import Theorems.hex_20.hex_e3.Thm_WildeQIT_Recover_rotatedPetz_channel_completion
import Theorems.hex_77.hex_e1.Thm_QAlgorithms_Papers_Independent_Dependency50_P21_hirschmanDensities
import Theorems.hex_ef.hex_5d.Thm_OCB2012_exists_kraus_of_cj_posSemidef
import Theorems.hex_27.hex_da.Thm_FuchsThesis_Fidelity_eq_3_82
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_61.hex_64.Def_DimFreeShadow_labelRecovery
import Theorems.hex_71.hex_58.Thm_DimFreeShadow_lemma_b_1
import Definitions.hex_db.hex_93.Def_DimFreeShadow_labelEntropy
import Definitions.hex_21.hex_2b.Def_DimFreeShadow_outputKernel
import Definitions.hex_b5.hex_a7.Def_DimFreeShadow_recoveryEffect
import Theorems.hex_84.hex_6b.Thm_QAlgorithms_Papers_Independent_Claimed50_P12_backgroundSSA
import Theorems.hex_a0.hex_4a.Thm_OAI_GAD_entropy_blockDiagonal
import Theorems.hex_bd.hex_f6.Thm_OAI_GAD_entropy_reindex
import Theorems.hex_16.hex_5f.Thm_OAI_GAD_entropy_diagonal
import Theorems.hex_aa.hex_cc.Thm_DimFreeShadow_theorem_4_2
import Theorems.hex_12.hex_ef.Thm_DimFreeShadow_app_b_2_label_recovery
import Theorems.hex_03.hex_14.Thm_DimFreeShadow_eq_20
import Theorems.hex_60.hex_22.Thm_DimFreeShadow_lemma_b_2
import Theorems.hex_ba.hex_f4.Thm_DimFreeShadow_lemma_4_1

set_option autoImplicit false
set_option linter.unusedSectionVars false

section secb2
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

end secb2

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P21 (IsSupported relativeEntropy fidelityPenalty
  rotatedPetz recovery)

namespace W46C

/-! ### Spectral functions -/

section spec

variable {n : Type} [Fintype n] [DecidableEq n]

theorem spec_eq (f : ℝ → ℂ) (X : Matrix n n ℂ) :
    QAlgorithms.Papers.Independent.Dependency50.P21.spectralFunction f X =
      WildeQIT.Recover.spectralFun f X := rfl

theorem spectralFun_congr (f g : ℝ → ℂ) (X : Matrix n n ℂ) (hX : X.IsHermitian)
    (hfg : ∀ i, f (hX.eigenvalues i) = g (hX.eigenvalues i)) :
    WildeQIT.Recover.spectralFun f X = WildeQIT.Recover.spectralFun g X := by
  unfold WildeQIT.Recover.spectralFun
  rw [dif_pos hX, dif_pos hX]
  congr 2
  ext i j
  simp only [Matrix.diagonal_apply]
  split_ifs with h
  · subst h; exact hfg i
  · rfl

theorem cfc_eq_spectralFun (f : ℝ → ℝ) (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    cfc f X = WildeQIT.Recover.spectralFun (fun x => (f x : ℂ)) X := by
  rw [hX.cfc_eq, Matrix.IsHermitian.cfc]
  unfold WildeQIT.Recover.spectralFun
  rw [dif_pos hX]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

theorem imaginaryPower_eq (X : Matrix n n ℂ) (t : ℝ) :
    QAlgorithms.Papers.Independent.Dependency50.P21.imaginaryPower X t =
      WildeQIT.Recover.supportPow X ((t : ℂ) * Complex.I) := by
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.imaginaryPower
    WildeQIT.Recover.supportPow
  rw [spec_eq]
  congr 1
  funext x
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.imaginaryScalar
  split_ifs
  · rfl
  · congr 1; push_cast; ring

theorem sqrt_eq_supportPow (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    cfc Real.sqrt X = WildeQIT.Recover.supportPow X (1 / 2) := by
  rw [cfc_eq_spectralFun _ X hX.1]
  unfold WildeQIT.Recover.supportPow
  apply spectralFun_congr _ _ X hX.1
  intro i
  have h0 := hX.eigenvalues_nonneg i
  split_ifs with h
  · rw [h]; simp
  · have hpos : 0 < hX.1.eigenvalues i := lt_of_le_of_ne h0 (Ne.symm h)
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
    push_cast
    congr 1
    ring

theorem invsqrt_eq_supportPow (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    cfc (fun x : ℝ => (Real.sqrt x)⁻¹) X = WildeQIT.Recover.supportPow X (-(1 / 2)) := by
  rw [cfc_eq_spectralFun _ X hX.1]
  unfold WildeQIT.Recover.supportPow
  apply spectralFun_congr _ _ X hX.1
  intro i
  have h0 := hX.eigenvalues_nonneg i
  split_ifs with h
  · rw [h]; simp
  · have hpos : 0 < hX.1.eigenvalues i := lt_of_le_of_ne h0 (Ne.symm h)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, Real.rpow_def_of_pos hpos]
    push_cast
    congr 1
    ring

end spec

end W46C

namespace W46C

/-! ### Channels -/

section chan

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A Kraus channel as a `QChannel`. -/
def toQ {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E) :
    WildeQIT.QChannel I J :=
  { ι := Fin m, K := E, complete := hE }

theorem toQ_apply {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (X : Matrix I I ℂ) : (toQ E hE).apply X = QAlgorithms.krausApply E X := rfl

theorem isChannel_of_Q (R : WildeQIT.QChannel J I) : QAlgorithms.IsChannel R.apply := by
  refine ⟨Fintype.card R.ι, fun j => R.K ((Fintype.equivFin R.ι).symm j), ?_, ?_⟩
  · unfold QAlgorithms.IsKrausFamily
    rw [← R.complete]
    exact (Equiv.sum_comp (Fintype.equivFin R.ι).symm (fun i => (R.K i)ᴴ * R.K i))
  · intro ρ
    unfold QAlgorithms.krausApply WildeQIT.QChannel.apply
    exact (Equiv.sum_comp (Fintype.equivFin R.ι).symm (fun i => R.K i * ρ * (R.K i)ᴴ)).symm

theorem kraus_psd {K : Type} [Fintype K] (E : K → Matrix J I ℂ) (X : Matrix I I ℂ)
    (hX : X.PosSemidef) : (QAlgorithms.krausApply E X).PosSemidef := by
  unfold QAlgorithms.krausApply
  exact Matrix.posSemidef_sum _ (fun j _ => hX.mul_mul_conjTranspose_same (E j))

theorem kraus_single_apply {K : Type} [Fintype K] (E : K → Matrix J I ℂ) (i j : I) (k l : J) :
    QAlgorithms.krausApply E (Matrix.single i j 1) k l = ∑ r, E r k i * star (E r l j) := by
  unfold QAlgorithms.krausApply
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  have h1 : ∀ b, (E r * Matrix.single i j (1 : ℂ)) k b = if j = b then E r k i else 0 := by
    intro b
    rw [Matrix.mul_apply]
    simp only [Matrix.single_apply]
    by_cases hb : j = b
    · subst hb; simp
    · simp [hb]
  rw [Matrix.mul_apply]
  simp_rw [h1]
  simp [Matrix.conjTranspose_apply]

theorem sum3_comm {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun b _ => Finset.sum_comm)]
  rw [Finset.sum_comm]

theorem channelAdjoint_eq {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (X : Matrix J J ℂ) :
    QAlgorithms.Papers.Independent.Dependency50.P21.channelAdjoint (QAlgorithms.krausApply E) X =
      WildeQIT.Recover.adjointMap (toQ E hE) X := by
  ext i j
  have lhs : QAlgorithms.Papers.Independent.Dependency50.P21.channelAdjoint
      (QAlgorithms.krausApply E) X i j = ∑ k, ∑ l, ∑ r, star (E r k i) * E r l j * X k l := by
    simp only [QAlgorithms.Papers.Independent.Dependency50.P21.channelAdjoint]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    rw [kraus_single_apply, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r _
    simp [Complex.star_def]
  have rhs : WildeQIT.Recover.adjointMap (toQ E hE) X i j =
      ∑ k, ∑ l, ∑ r, star (E r k i) * E r l j * X k l := by
    unfold WildeQIT.Recover.adjointMap
    simp only [toQ, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul]
    rw [sum3_comm]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro r _
    ring
  rw [lhs, rhs]

theorem petz_eq {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (σ : Matrix I I ℂ) (hσ : σ.PosSemidef) (X : Matrix J J ℂ) :
    QAlgorithms.Papers.Independent.Dependency50.P21.petz σ (QAlgorithms.krausApply E) X =
      WildeQIT.Recover.petzMap σ (toQ E hE) X := by
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.petz WildeQIT.Recover.petzMap
  simp only
  rw [sqrt_eq_supportPow σ hσ, invsqrt_eq_supportPow _ (kraus_psd E σ hσ), channelAdjoint_eq E hE,
    toQ_apply]

theorem rotatedPetz_eq {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (σ : Matrix I I ℂ) (hσ : σ.PosSemidef) (t : ℝ) (X : Matrix J J ℂ) :
    rotatedPetz σ (QAlgorithms.krausApply E) t X =
      WildeQIT.Recover.rotatedPetz σ (toQ E hE) t X := by
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.rotatedPetz
    WildeQIT.Recover.rotatedPetz WildeQIT.Recover.rotU
  rw [imaginaryPower_eq, imaginaryPower_eq, imaginaryPower_eq, imaginaryPower_eq,
    petz_eq E hE σ hσ, toQ_apply]
  have e1 : ((-t : ℝ) : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I := rfl
  have e2 : -(((-t : ℝ) : ℂ) * Complex.I) = (t : ℂ) * Complex.I := by push_cast; ring
  have e3 : ((-t : ℝ) : ℂ) * Complex.I = -((t : ℂ) * Complex.I) := by push_cast; ring
  rw [e2, e3]

end chan

end W46C

namespace W46C

/-! ### Jensen's inequality for `Tr √·` -/

section jensen

variable {n : Type} [Fintype n] [DecidableEq n]

noncomputable def gTr (Y : Matrix n n ℂ) : ℝ := (CFC.sqrt Y).trace.re

theorem re_trace_mono {X Y : Matrix n n ℂ} (h : X ≤ Y) : X.trace.re ≤ Y.trace.re := by
  have h1 : (Y - X).PosSemidef := Matrix.le_iff.mp h
  have h2 := (Complex.nonneg_iff.mp h1.trace_nonneg).1
  rw [Matrix.trace_sub, Complex.sub_re] at h2
  linarith

theorem gTr_concave : ConcaveOn ℝ (Set.Ici (0 : Matrix n n ℂ)) gTr := by
  have h := CFC.concaveOn_sqrt (A := Matrix n n ℂ)
  refine ⟨h.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h2 := h.2 hx hy ha hb hab
  have h3 := re_trace_mono h2
  simp only [smul_eq_mul]
  unfold gTr
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.smul_re,
    Complex.smul_re, smul_eq_mul, smul_eq_mul] at h3
  exact h3

theorem gTr_cont : ContinuousOn gTr (Set.Ici (0 : Matrix n n ℂ)) := by
  have h := CFC.continuousOn_sqrt (A := Matrix n n ℂ)
  have hc : Continuous (fun Y : Matrix n n ℂ => Y.trace.re) :=
    Complex.continuous_re.comp (continuous_id.matrix_trace)
  exact hc.comp_continuousOn h

theorem ici_closed : IsClosed (Set.Ici (0 : Matrix n n ℂ)) := isClosed_Ici

theorem jensen_hyp (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → Matrix n n ℂ)
    (hc : ConcaveOn ℝ (Set.Ici (0 : Matrix n n ℂ)) gTr)
    (hcc : ContinuousOn gTr (Set.Ici (0 : Matrix n n ℂ)))
    (hcl : IsClosed (Set.Ici (0 : Matrix n n ℂ)))
    (hf0 : ∀ t, 0 ≤ f t) (hfi : Integrable f μ) (hgi : Integrable (fun t => gTr (f t)) μ) :
    ∫ t, gTr (f t) ∂μ ≤ gTr (∫ t, f t ∂μ) :=
  hc.le_map_integral hcc hcl (Filter.Eventually.of_forall hf0) hfi hgi

theorem jensen_gTr (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → Matrix n n ℂ)
    (hf0 : ∀ t, 0 ≤ f t) (hfi : Integrable f μ) (hgi : Integrable (fun t => gTr (f t)) μ) :
    ∫ t, gTr (f t) ∂μ ≤ gTr (∫ t, f t ∂μ) :=
  jensen_hyp μ f gTr_concave gTr_cont ici_closed hf0 hfi hgi

end jensen

end W46C

namespace W46C

/-! ### The probability measure `β₀(t) dt` -/

section meas

open scoped ENNReal NNReal

open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

theorem betaZero_cont : Continuous betaZero := by
  unfold betaZero
  apply Continuous.div continuous_const (by fun_prop)
  intro t
  have := Real.cosh_pos (Real.pi * t)
  positivity

theorem betaZero_nonneg (t : ℝ) : 0 ≤ betaZero t :=
  QAlgorithms.Papers.Independent.Dependency50.P21.hirschmanDensities.2.2.1 t

theorem betaZero_int : Integrable betaZero :=
  QAlgorithms.Papers.Independent.Dependency50.P21.hirschmanDensities.2.2.2.1

theorem betaZero_one : ∫ t : ℝ, betaZero t = 1 :=
  QAlgorithms.Papers.Independent.Dependency50.P21.hirschmanDensities.2.2.2.2

/-- `β₀(t) dt` as a measure. -/
noncomputable def μβ : Measure ℝ := volume.withDensity (fun t => ((betaZero t).toNNReal : ℝ≥0∞))

theorem betaZero_nn_meas : Measurable (fun t => (betaZero t).toNNReal) :=
  (betaZero_cont.measurable).real_toNNReal

instance : IsProbabilityMeasure μβ := by
  constructor
  unfold μβ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := ofReal_integral_eq_lintegral_ofReal betaZero_int
    (Filter.Eventually.of_forall betaZero_nonneg)
  rw [betaZero_one, ENNReal.ofReal_one] at h
  rw [show (fun t => ((betaZero t).toNNReal : ℝ≥0∞)) = fun t => ENNReal.ofReal (betaZero t) from rfl]
  exact h.symm

theorem integral_μβ (F : ℝ → ℂ) : ∫ t, F t ∂μβ = ∫ t, (betaZero t : ℂ) * F t := by
  unfold μβ
  rw [integral_withDensity_eq_integral_smul betaZero_nn_meas]
  apply integral_congr_ae
  filter_upwards with t
  rw [NNReal.smul_def, Real.coe_toNNReal _ (betaZero_nonneg t), Complex.real_smul]

theorem integral_μβ_real (F : ℝ → ℝ) : ∫ t, F t ∂μβ = ∫ t, betaZero t * F t := by
  unfold μβ
  rw [integral_withDensity_eq_integral_smul betaZero_nn_meas]
  apply integral_congr_ae
  filter_upwards with t
  rw [NNReal.smul_def, Real.coe_toNNReal _ (betaZero_nonneg t), smul_eq_mul]

end meas

/-! ### Matrix-valued integrals -/

section matint

variable {n : Type} [Fintype n] [DecidableEq n]

theorem matrix_eq_sum (M : Matrix n n ℂ) :
    M = ∑ i, ∑ j, M i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    simp [hi]
  · simp

theorem int_of_entries (μ : Measure ℝ) (f : ℝ → Matrix n n ℂ)
    (h : ∀ i j, Integrable (fun t => f t i j) μ) : Integrable f μ := by
  have e : f = fun t => ∑ i, ∑ j, f t i j • Matrix.single i j (1 : ℂ) := by
    funext t; exact matrix_eq_sum (f t)
  rw [e]
  refine integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => ?_))
  exact (h i j).smul_const _

theorem integral_entry (μ : Measure ℝ) (f : ℝ → Matrix n n ℂ) (hf : Integrable f μ) (i j : n) :
    (∫ t, f t ∂μ) i j = ∫ t, f t i j ∂μ := by
  let L : Matrix n n ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  have := L.integral_comp_comm hf
  exact this.symm

end matint

end W46C

namespace W46C

/-! ### Bounded continuous matrix families -/

section bdd

variable {m m' m'' : Type} [Fintype m] [Fintype m'] [Fintype m''] [DecidableEq m]
  [DecidableEq m'] [DecidableEq m'']

/-- Entrywise bounded and continuous families of matrices. -/
def BC (F : ℝ → Matrix m m' ℂ) : Prop :=
  (∀ i j, Continuous fun t => F t i j) ∧ ∃ K : ℝ, ∀ t i j, ‖F t i j‖ ≤ K

theorem BC.const (A : Matrix m m' ℂ) : BC (fun _ : ℝ => A) := by
  refine ⟨fun i j => continuous_const, ?_⟩
  refine ⟨∑ i, ∑ j, ‖A i j‖, fun _ i j => ?_⟩
  have h1 : ‖A i j‖ ≤ ∑ j', ‖A i j'‖ :=
    Finset.single_le_sum (f := fun j' => ‖A i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j', ‖A i j'‖ ≤ ∑ i', ∑ j', ‖A i' j'‖ :=
    Finset.single_le_sum (f := fun i' => ∑ j', ‖A i' j'‖)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)
  linarith

theorem BC.mul {F : ℝ → Matrix m m' ℂ} {G : ℝ → Matrix m' m'' ℂ} (hF : BC F) (hG : BC G) :
    BC (fun t => F t * G t) := by
  obtain ⟨hFc, KF, hKF⟩ := hF
  obtain ⟨hGc, KG, hKG⟩ := hG
  refine ⟨fun i j => ?_, ?_⟩
  · simp only [Matrix.mul_apply]
    exact continuous_finset_sum _ (fun k _ => (hFc i k).mul (hGc k j))
  · refine ⟨Fintype.card m' * (KF * KG), fun t i j => ?_⟩
    beta_reduce
    rw [Matrix.mul_apply]
    calc ‖∑ k, F t i k * G t k j‖ ≤ ∑ k, ‖F t i k * G t k j‖ := norm_sum_le _ _
      _ ≤ ∑ _k : m', KF * KG := by
          apply Finset.sum_le_sum; intro k _
          rw [norm_mul]
          exact mul_le_mul (hKF t i k) (hKG t k j) (norm_nonneg _) (le_trans (norm_nonneg _) (hKF t i k))
      _ = Fintype.card m' * (KF * KG) := by simp [Finset.sum_const, Finset.card_univ]

theorem BC.add {F G : ℝ → Matrix m m' ℂ} (hF : BC F) (hG : BC G) : BC (fun t => F t + G t) := by
  obtain ⟨hFc, KF, hKF⟩ := hF
  obtain ⟨hGc, KG, hKG⟩ := hG
  refine ⟨fun i j => ?_, KF + KG, fun t i j => ?_⟩
  · simp only [Matrix.add_apply]; exact (hFc i j).add (hGc i j)
  · beta_reduce
    rw [Matrix.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (hKF t i j) (hKG t i j))

theorem BC.sum {ι : Type} (s : Finset ι) (F : ι → ℝ → Matrix m m' ℂ) (h : ∀ k ∈ s, BC (F k)) :
    BC (fun t => ∑ k ∈ s, F k t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BC.const (0 : Matrix m m' ℂ)
  | insert a s ha ih =>
    have e : (fun t => ∑ k ∈ insert a s, F k t) = fun t => F a t + ∑ k ∈ s, F k t := by
      funext t; rw [Finset.sum_insert ha]
    rw [e]
    exact (h a (Finset.mem_insert_self a s)).add (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem BC.conjT {F : ℝ → Matrix m m' ℂ} (hF : BC F) : BC (fun t => (F t)ᴴ) := by
  obtain ⟨hFc, K, hK⟩ := hF
  refine ⟨fun i j => ?_, K, fun t i j => ?_⟩
  · simp only [Matrix.conjTranspose_apply]; exact (hFc j i).star
  · beta_reduce
    rw [Matrix.conjTranspose_apply, norm_star]; exact hK t j i

theorem BC.spectralFun (X : Matrix m m ℂ) (c : ℝ → ℝ → ℂ) (hc : ∀ x, Continuous fun s => c s x)
    (hb : ∀ s x, ‖c s x‖ ≤ 1) :
    BC (fun s => WildeQIT.Recover.spectralFun (c s) X) := by
  by_cases hX : X.IsHermitian
  · have e : (fun s => WildeQIT.Recover.spectralFun (c s) X) = fun s =>
        (hX.eigenvectorUnitary : Matrix m m ℂ) * Matrix.diagonal (fun i => c s (hX.eigenvalues i)) *
          (hX.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by
      funext s; unfold WildeQIT.Recover.spectralFun; rw [dif_pos hX]
    rw [e]
    refine ((BC.const _).mul ⟨fun i j => ?_, 1, fun s i j => ?_⟩).mul (BC.const _)
    · simp only [Matrix.diagonal_apply]
      split_ifs
      · exact hc _
      · exact continuous_const
    · simp only [Matrix.diagonal_apply]
      split_ifs
      · exact hb _ _
      · simp
  · have e : (fun s => WildeQIT.Recover.spectralFun (c s) X) = fun _ => (0 : Matrix m m ℂ) := by
      funext s; unfold WildeQIT.Recover.spectralFun; rw [dif_neg hX]
    rw [e]; exact BC.const _

theorem BC.supportPowI (X : Matrix m m ℂ) (a : ℝ) :
    BC (fun t : ℝ => WildeQIT.Recover.supportPow X (((a * t : ℝ) : ℂ) * Complex.I)) := by
  unfold WildeQIT.Recover.supportPow
  apply BC.spectralFun X (fun t x => if x = 0 then 0 else
    Complex.exp ((((a * t : ℝ) : ℂ) * Complex.I) * (Real.log x : ℂ)))
  · intro x
    by_cases hx : x = 0
    · simp only [hx, if_true]; exact continuous_const
    · simp only [hx, if_false]; fun_prop
  · intro s x
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, if_false]
      rw [Complex.norm_exp]
      have : ((((a * s : ℝ) : ℂ) * Complex.I) * (Real.log x : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [this, Real.exp_zero]

end bdd

end W46C

namespace W46C

section bcpetz

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem BC.adjointMap (N : WildeQIT.QChannel I J) {F : ℝ → Matrix J J ℂ} (hF : BC F) :
    BC (fun t => WildeQIT.Recover.adjointMap N (F t)) := by
  unfold WildeQIT.Recover.adjointMap
  exact BC.sum _ _ (fun i _ => ((BC.const _).mul hF).mul (BC.const _))

theorem BC_rotatedPetz (τ : Matrix I I ℂ) (N : WildeQIT.QChannel I J) (Y : Matrix J J ℂ) :
    BC (fun t : ℝ => WildeQIT.Recover.rotatedPetz τ N (t / 2) Y) := by
  have e : (fun t : ℝ => WildeQIT.Recover.rotatedPetz τ N (t / 2) Y) = fun t =>
      WildeQIT.Recover.supportPow τ ((((-1 / 2) * t : ℝ) : ℂ) * Complex.I) *
        (WildeQIT.Recover.supportPow τ (1 / 2) *
          WildeQIT.Recover.adjointMap N
            (WildeQIT.Recover.supportPow (N.apply τ) (-(1 / 2)) *
              (WildeQIT.Recover.supportPow (N.apply τ) ((((1 / 2) * t : ℝ) : ℂ) * Complex.I) * Y *
                WildeQIT.Recover.supportPow (N.apply τ) ((((-1 / 2) * t : ℝ) : ℂ) * Complex.I)) *
              WildeQIT.Recover.supportPow (N.apply τ) (-(1 / 2))) *
          WildeQIT.Recover.supportPow τ (1 / 2)) *
        WildeQIT.Recover.supportPow τ ((((1 / 2) * t : ℝ) : ℂ) * Complex.I) := by
    funext t
    unfold WildeQIT.Recover.rotatedPetz WildeQIT.Recover.rotU WildeQIT.Recover.petzMap
    have e1 : (((-(t / 2) : ℝ)) : ℂ) * Complex.I = ((((-1 / 2) * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have e2 : -((((-(t / 2) : ℝ)) : ℂ) * Complex.I) = ((((1 / 2) * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have e3 : (((t / 2 : ℝ)) : ℂ) * Complex.I = ((((1 / 2) * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have e4 : -((((t / 2 : ℝ)) : ℂ) * Complex.I) = ((((-1 / 2) * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [e2, e1, e4, e3]
  rw [e]
  refine ((BC.supportPowI τ _).mul ?_).mul (BC.supportPowI τ _)
  refine ((BC.const _).mul ?_).mul (BC.const _)
  refine BC.adjointMap N ?_
  refine ((BC.const _).mul ?_).mul (BC.const _)
  exact ((BC.supportPowI _ _).mul (BC.const _)).mul (BC.supportPowI _ _)

end bcpetz

end W46C

namespace W46C

/-! ### Spectral calculus identities -/

section specalg

variable {n : Type} [Fintype n] [DecidableEq n]

theorem spectralFun_mul (f g : ℝ → ℂ) (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    WildeQIT.Recover.spectralFun f X * WildeQIT.Recover.spectralFun g X =
      WildeQIT.Recover.spectralFun (fun x => f x * g x) X := by
  unfold WildeQIT.Recover.spectralFun
  rw [dif_pos hX, dif_pos hX, dif_pos hX]
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : Uᴴ * U = 1 := by
    rw [hU, ← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  calc U * Matrix.diagonal (fun i => f (hX.eigenvalues i)) * Uᴴ *
        (U * Matrix.diagonal (fun i => g (hX.eigenvalues i)) * Uᴴ)
      = U * Matrix.diagonal (fun i => f (hX.eigenvalues i)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => g (hX.eigenvalues i)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => f (hX.eigenvalues i) * g (hX.eigenvalues i)) * Uᴴ := by
        rw [hUU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]

theorem spectralFun_id (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    WildeQIT.Recover.spectralFun (fun x => (x : ℂ)) X = X := by
  have h := cfc_eq_spectralFun (fun x => x) X hX
  rw [← h]
  exact cfc_id' ℝ X

theorem spectralFun_one (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    WildeQIT.Recover.spectralFun (fun _ => (1 : ℂ)) X = 1 := by
  have h := cfc_eq_spectralFun (fun _ => (1 : ℝ)) X hX
  simp only [Complex.ofReal_one] at h
  rw [← h]
  exact cfc_const_one ℝ X

theorem supportProj_idem (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    WildeQIT.Recover.supportProj X * WildeQIT.Recover.supportProj X =
      WildeQIT.Recover.supportProj X := by
  unfold WildeQIT.Recover.supportProj
  rw [spectralFun_mul _ _ X hX]
  congr 1
  funext x
  split_ifs <;> simp

theorem supportProj_herm (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (WildeQIT.Recover.supportProj X).IsHermitian := by
  unfold WildeQIT.Recover.supportProj
  have h := cfc_eq_spectralFun (fun x => if x = 0 then 0 else 1) X hX
  have e : (fun x : ℝ => (((if x = 0 then 0 else 1 : ℝ)) : ℂ)) =
      fun x => if x = 0 then 0 else 1 := by
    funext x; split_ifs <;> simp
  rw [e] at h
  rw [← h]
  exact (cfc_predicate (fun x : ℝ => if x = 0 then 0 else 1) X : IsSelfAdjoint _)

/-- `X (1 - P) = 0` for `P` the support projection of `X`. -/
theorem mul_one_sub_supportProj (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    X * (1 - WildeQIT.Recover.supportProj X) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one]
  conv_lhs => rw [show X * WildeQIT.Recover.supportProj X =
    WildeQIT.Recover.spectralFun (fun x : ℝ => (x : ℂ)) X * WildeQIT.Recover.supportProj X by
      rw [spectralFun_id X hX]]
  unfold WildeQIT.Recover.supportProj
  rw [spectralFun_mul _ _ X hX]
  have e : (fun x : ℝ => (x : ℂ) * if x = 0 then 0 else 1) = fun x : ℝ => (x : ℂ) := by
    funext x; split_ifs with h <;> simp [h]
  rw [e, spectralFun_id X hX, sub_self]

theorem supp_of_PXP (P X : Matrix n n ℂ) (hP : P * P = P) (h : P * X * P = X) : P * X = X := by
  calc P * X = P * (P * X * P) := by rw [h]
    _ = (P * P) * X * P := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hP, h]

end specalg

end W46C

namespace W46C

/-! ### Channels: trace, positivity, supports, completions -/

section chanfacts

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem Q_trace (R : WildeQIT.QChannel J I) (X : Matrix J J ℂ) : (R.apply X).trace = X.trace := by
  unfold WildeQIT.QChannel.apply
  rw [Matrix.trace_sum]
  have : ∀ i, (R.K i * X * (R.K i)ᴴ).trace = ((R.K i)ᴴ * R.K i * X).trace := by
    intro i
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp_rw [this]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, R.complete, Matrix.one_mul]

theorem Q_psd (R : WildeQIT.QChannel J I) (X : Matrix J J ℂ) (hX : X.PosSemidef) :
    (R.apply X).PosSemidef := by
  unfold WildeQIT.QChannel.apply
  exact Matrix.posSemidef_sum _ (fun i _ => hX.mul_mul_conjTranspose_same (R.K i))

theorem supportProj_mul_of_supp (A B : Matrix I I ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : WildeQIT.Recover.SuppSubset A B) :
    WildeQIT.Recover.supportProj B * A = A := by
  set P := WildeQIT.Recover.supportProj B with hP
  have hBP : B * (1 - P) = 0 := mul_one_sub_supportProj B hB
  have hAP : A * (1 - P) = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have hv : (1 - P) *ᵥ v ∈ LinearMap.ker (Matrix.toLin' B) := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hBP, Matrix.zero_mulVec]
    have := h hv
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_mulVec] at this
    rw [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply]
    exact this
  have hPh : (1 - P).IsHermitian := Matrix.isHermitian_one.sub (supportProj_herm B hB)
  have h2 : (1 - P) * A = 0 := by
    have := congrArg Matrix.conjTranspose hAP
    rw [Matrix.conjTranspose_mul, hPh.eq, hA.eq, Matrix.conjTranspose_zero] at this
    exact this
  rw [Matrix.sub_mul, Matrix.one_mul] at h2
  exact (sub_eq_zero.mp h2).symm

/-- The completed rotated Petz channel. -/
theorem completion (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (N : WildeQIT.QChannel I J) (t : ℝ)
    (a0 : I) :
    ∃ R : WildeQIT.QChannel J I,
      (∀ Q : Matrix J J ℂ, R.apply Q = WildeQIT.Recover.rotatedPetz τ N t Q +
        Matrix.trace ((1 - WildeQIT.Recover.supportProj (N.apply τ)) * Q) •
          Matrix.single a0 a0 (1 : ℂ)) ∧
      (∀ Q : Matrix J J ℂ, WildeQIT.Recover.supportProj (N.apply τ) * Q = Q →
        R.apply Q = WildeQIT.Recover.rotatedPetz τ N t Q) := by
  obtain ⟨R, h1, -, h3⟩ := WildeQIT.Recover.rotatedPetz_channel_completion τ hτ N t a0
  exact ⟨R, h1, h3⟩

theorem rotatedPetz_trace (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (N : WildeQIT.QChannel I J)
    (t : ℝ) (a0 : I) (Q : Matrix J J ℂ) (hQ : WildeQIT.Recover.supportProj (N.apply τ) * Q = Q) :
    (WildeQIT.Recover.rotatedPetz τ N t Q).trace = Q.trace := by
  obtain ⟨R, -, h2⟩ := completion τ hτ N t a0
  rw [← h2 Q hQ, Q_trace]

theorem rotatedPetz_psd (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (N : WildeQIT.QChannel I J)
    (t : ℝ) (a0 : I) (Q : Matrix J J ℂ) (hQ : WildeQIT.Recover.supportProj (N.apply τ) * Q = Q)
    (hQp : Q.PosSemidef) :
    (WildeQIT.Recover.rotatedPetz τ N t Q).PosSemidef := by
  obtain ⟨R, -, h2⟩ := completion τ hτ N t a0
  rw [← h2 Q hQ]
  exact Q_psd R Q hQp

theorem completed_trace (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (N : WildeQIT.QChannel I J)
    (t : ℝ) (a0 : I) (Q : Matrix J J ℂ) :
    (WildeQIT.Recover.rotatedPetz τ N t Q +
        Matrix.trace ((1 - WildeQIT.Recover.supportProj (N.apply τ)) * Q) •
          Matrix.single a0 a0 (1 : ℂ)).trace = Q.trace := by
  obtain ⟨R, h1, -⟩ := completion τ hτ N t a0
  rw [← h1 Q, Q_trace]

end chanfacts

end W46C

namespace W46C

section rec

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

theorem BC.int_beta {F : ℝ → Matrix I I ℂ} (hF : BC F) (i j : I) :
    Integrable (fun t => (betaZero t : ℂ) * F t i j) := by
  obtain ⟨hc, K, hK⟩ := hF
  have hb : Integrable (fun t => (betaZero t : ℂ)) := betaZero_int.ofReal
  exact hb.mul_bdd (c := K) (hc i j).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => hK t i j))

theorem BC.int_μβ {F : ℝ → Matrix I I ℂ} (hF : BC F) (i j : I) :
    Integrable (fun t => F t i j) μβ := by
  obtain ⟨hc, K, hK⟩ := hF
  exact Integrable.of_bound (hc i j).aestronglyMeasurable K
    (Filter.Eventually.of_forall (fun t => hK t i j))

theorem recovery_eq {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (Q : Matrix J J ℂ) (i j : I) :
    recovery τ (QAlgorithms.krausApply E) Q i j =
      ∫ t, (betaZero t : ℂ) * WildeQIT.Recover.rotatedPetz τ (toQ E hE) (t / 2) Q i j := by
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.recovery
  simp only [rotatedPetz_eq E hE τ hτ]

theorem integral_beta_const (c : ℂ) : ∫ t, (betaZero t : ℂ) * c = c := by
  rw [integral_mul_const, integral_complex_ofReal, betaZero_one]
  simp

theorem recovery_trace_gen {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (Q : Matrix J J ℂ) :
    (recovery τ (QAlgorithms.krausApply E) Q).trace =
      ∫ t, (betaZero t : ℂ) * (WildeQIT.Recover.rotatedPetz τ (toQ E hE) (t / 2) Q).trace := by
  have hF := BC_rotatedPetz τ (toQ E hE) Q
  rw [Matrix.trace]
  simp only [Matrix.diag, recovery_eq E hE τ hτ]
  rw [← integral_finset_sum _ (fun i _ => BC.int_beta hF i i)]
  apply integral_congr_ae
  filter_upwards with t
  rw [Matrix.trace, Finset.mul_sum]
  rfl

theorem recovery_trace {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (a0 : I) (Q : Matrix J J ℂ)
    (hQ : WildeQIT.Recover.supportProj ((toQ E hE).apply τ) * Q = Q) :
    (recovery τ (QAlgorithms.krausApply E) Q).trace = Q.trace := by
  rw [recovery_trace_gen E hE τ hτ]
  have htr : ∀ t : ℝ, (WildeQIT.Recover.rotatedPetz τ (toQ E hE) (t / 2) Q).trace = Q.trace :=
    fun t => rotatedPetz_trace τ hτ (toQ E hE) (t / 2) a0 Q hQ
  simp_rw [htr]
  exact integral_beta_const _

end rec

end W46C

namespace W46C

section avgchan

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

theorem rp_add (τ : Matrix I I ℂ) (N : WildeQIT.QChannel I J) (t : ℝ) (Q1 Q2 : Matrix J J ℂ) :
    WildeQIT.Recover.rotatedPetz τ N t (Q1 + Q2) =
      WildeQIT.Recover.rotatedPetz τ N t Q1 + WildeQIT.Recover.rotatedPetz τ N t Q2 := by
  unfold WildeQIT.Recover.rotatedPetz WildeQIT.Recover.rotU WildeQIT.Recover.petzMap
    WildeQIT.Recover.adjointMap
  simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem rp_smul (τ : Matrix I I ℂ) (N : WildeQIT.QChannel I J) (t : ℝ) (c : ℂ)
    (Q : Matrix J J ℂ) :
    WildeQIT.Recover.rotatedPetz τ N t (c • Q) = c • WildeQIT.Recover.rotatedPetz τ N t Q := by
  unfold WildeQIT.Recover.rotatedPetz WildeQIT.Recover.rotU WildeQIT.Recover.petzMap
    WildeQIT.Recover.adjointMap
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [← Finset.smul_sum]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- The Choi matrix of a Kraus channel is positive semidefinite. -/
theorem cj_Q_psd (R : WildeQIT.QChannel J I) :
    (Matrix.of fun (r c : J × I) => R.apply (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2).PosSemidef := by
  have e : (Matrix.of fun (r c : J × I) => R.apply (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2) =
      ∑ m, (Matrix.of fun (r : J × I) (_ : Unit) => star (R.K m r.2 r.1)) *
        (Matrix.of fun (r : J × I) (_ : Unit) => star (R.K m r.2 r.1))ᴴ := by
    ext r c
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      WildeQIT.QChannel.apply, Finset.univ_unique, Finset.sum_singleton, star_star]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_eq_single r.1]
    · rw [Finset.sum_eq_single c.1]
      · simp [Matrix.single_apply, mul_comm]
      · intro b _ hb; simp [Matrix.single_apply, Ne.symm hb]
      · simp
    · intro b _ hb
      rw [Finset.sum_eq_zero]
      · simp
      · intro a _
        simp [Matrix.single_apply, Ne.symm hb]
    · simp
  rw [e]
  exact Matrix.posSemidef_sum _ (fun m _ => Matrix.posSemidef_self_mul_conjTranspose _)

end avgchan

end W46C

namespace W46C

section avg2

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

theorem ext_of_trace_mul {k : Type} [Fintype k] [DecidableEq k] (A B : Matrix k k ℂ)
    (h : ∀ X : Matrix k k ℂ, (A * X).trace = (B * X).trace) : A = B := by
  ext a b
  have := h (Matrix.single b a 1)
  have e : ∀ K : Matrix k k ℂ, (K * Matrix.single b a 1).trace = K a b := by
    intro K
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  rw [e, e] at this
  exact this

/-- The averaged completed map. -/
noncomputable def Ravg {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (a0 : I) (Q : Matrix J J ℂ) : Matrix I I ℂ :=
  recovery τ (QAlgorithms.krausApply E) Q +
    Matrix.trace ((1 - WildeQIT.Recover.supportProj ((toQ E hE).apply τ)) * Q) •
      Matrix.single a0 a0 (1 : ℂ)

theorem recovery_add {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (Q1 Q2 : Matrix J J ℂ) :
    recovery τ (QAlgorithms.krausApply E) (Q1 + Q2) =
      recovery τ (QAlgorithms.krausApply E) Q1 + recovery τ (QAlgorithms.krausApply E) Q2 := by
  ext i j
  rw [Matrix.add_apply, recovery_eq E hE τ hτ, recovery_eq E hE τ hτ, recovery_eq E hE τ hτ,
    ← integral_add (BC.int_beta (BC_rotatedPetz τ (toQ E hE) Q1) i j)
      (BC.int_beta (BC_rotatedPetz τ (toQ E hE) Q2) i j)]
  apply integral_congr_ae
  filter_upwards with t
  rw [rp_add, Matrix.add_apply, mul_add]

theorem recovery_smul {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (c : ℂ) (Q : Matrix J J ℂ) :
    recovery τ (QAlgorithms.krausApply E) (c • Q) =
      c • recovery τ (QAlgorithms.krausApply E) Q := by
  ext i j
  rw [Matrix.smul_apply, recovery_eq E hE τ hτ, recovery_eq E hE τ hτ, smul_eq_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [rp_smul, Matrix.smul_apply, smul_eq_mul]
  ring

noncomputable def RavgL {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (a0 : I) : Matrix J J ℂ →ₗ[ℂ] Matrix I I ℂ where
  toFun Q := Ravg E hE τ a0 Q
  map_add' Q1 Q2 := by
    unfold Ravg
    rw [recovery_add E hE τ hτ, Matrix.mul_add, Matrix.trace_add, add_smul]
    abel
  map_smul' c Q := by
    unfold Ravg
    rw [recovery_smul E hE τ hτ, Matrix.mul_smul, Matrix.trace_smul, smul_add, smul_assoc,
      RingHom.id_apply]

theorem Ravg_trace {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (a0 : I) (Q : Matrix J J ℂ) :
    (Ravg E hE τ a0 Q).trace = Q.trace := by
  unfold Ravg
  rw [Matrix.trace_add, recovery_trace_gen E hE τ hτ, Matrix.trace_smul]
  have h1 : ∀ t : ℝ, (WildeQIT.Recover.rotatedPetz τ (toQ E hE) (t / 2) Q).trace =
      Q.trace - Matrix.trace ((1 - WildeQIT.Recover.supportProj ((toQ E hE).apply τ)) * Q) := by
    intro t
    have := completed_trace τ hτ (toQ E hE) (t / 2) a0 Q
    rw [Matrix.trace_add, Matrix.trace_smul] at this
    have hs : (Matrix.single a0 a0 (1 : ℂ)).trace = 1 := by
      simp [Matrix.trace, Matrix.single_apply]
    rw [hs, smul_eq_mul, mul_one] at this
    rw [← this]; ring
  simp_rw [h1]
  rw [integral_beta_const]
  have hs : (Matrix.single a0 a0 (1 : ℂ)).trace = 1 := by
    simp [Matrix.trace, Matrix.single_apply]
  rw [hs, smul_eq_mul, mul_one]
  ring

end avg2

end W46C

namespace W46D

/-! ### Basis independence of spectral functions -/

section sfu

variable {n : Type} [Fintype n] [DecidableEq n]

theorem aeval_diag (p : Polynomial ℂ) (e : n → ℂ) :
    Polynomial.aeval (Matrix.diagonal e) p = Matrix.diagonal (fun i => p.eval (e i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, Matrix.diagonal_add]
    congr 1
    funext i
    rw [Polynomial.eval_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Matrix.diagonal_pow, Matrix.algebraMap_eq_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [Polynomial.eval_monomial]
    rfl

theorem conj_pow (V D : Matrix n n ℂ) (hV : Vᴴ * V = 1) (m : ℕ) :
    (V * D * Vᴴ) ^ m = V * D ^ m * Vᴴ := by
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  induction m with
  | zero => simp [hV']
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    calc V * D ^ m * Vᴴ * (V * D * Vᴴ) = V * D ^ m * (Vᴴ * V) * D * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * (D ^ m * D) * Vᴴ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem aeval_conj (p : Polynomial ℂ) (V D : Matrix n n ℂ) (hV : Vᴴ * V = 1) :
    Polynomial.aeval (V * D * Vᴴ) p = V * Polynomial.aeval D p * Vᴴ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, conj_pow V D hV,
      Algebra.algebraMap_eq_smul_one]
    simp only [smul_mul_assoc, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem sf_unique (f : ℝ → ℂ) (X : Matrix n n ℂ) (hX : X.IsHermitian)
    (V : Matrix n n ℂ) (hV : Vᴴ * V = 1) (d : n → ℝ)
    (hXd : X = V * Matrix.diagonal (fun i => (d i : ℂ)) * Vᴴ) :
    WildeQIT.Recover.spectralFun f X = V * Matrix.diagonal (fun i => f (d i)) * Vᴴ := by
  classical
  set S : Finset ℝ := Finset.image d Finset.univ ∪ Finset.image hX.eigenvalues Finset.univ
    with hS
  set p : Polynomial ℂ := Lagrange.interpolate S (fun x : ℝ => (x : ℂ)) (fun x => f x) with hp
  have hinj : Set.InjOn (fun x : ℝ => (x : ℂ)) (S : Set ℝ) :=
    fun x _ y _ h => Complex.ofReal_injective h
  have hpS : ∀ x ∈ S, p.eval (x : ℂ) = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node (fun x => f x) hinj hx
  have key : ∀ W : Matrix n n ℂ, Wᴴ * W = 1 → ∀ e : n → ℝ, (∀ i, e i ∈ S) →
      Polynomial.aeval (W * Matrix.diagonal (fun i => (e i : ℂ)) * Wᴴ) p =
        W * Matrix.diagonal (fun i => f (e i)) * Wᴴ := by
    intro W hW e he
    rw [aeval_conj p W _ hW, aeval_diag,
      show (fun i => p.eval ((e i : ℂ))) = (fun i => f (e i)) from funext (fun i => hpS _ (he i))]
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : Uᴴ * U = 1 := by
    rw [hU, ← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hXU : X = U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have h := W46C.spectralFun_id X hX
    unfold WildeQIT.Recover.spectralFun at h
    rw [dif_pos hX] at h
    exact h.symm
  have h1 : WildeQIT.Recover.spectralFun f X = Polynomial.aeval X p := by
    unfold WildeQIT.Recover.spectralFun
    rw [dif_pos hX]
    conv_rhs => rw [hXU]
    rw [key U hUU hX.eigenvalues (fun i => Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
  rw [h1]
  conv_lhs => rw [hXd]
  exact key V hV d (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

end sfu

end W46D

namespace W46D

/-! ### Block-Kronecker operators `Σ_a |a⟩⟨a| ⊗ G_a ⊗ R` and their spectral functions -/

section bk

variable {A κ γ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ] [Fintype γ]
  [DecidableEq γ]

def BK (G : A → Matrix κ κ ℂ) (R : Matrix γ γ ℂ) : Matrix (A × (κ × γ)) (A × (κ × γ)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then G p.1 p.2.1 q.2.1 * R p.2.2 q.2.2 else 0

theorem BK_apply (G : A → Matrix κ κ ℂ) (R : Matrix γ γ ℂ) (p q : A × (κ × γ)) :
    BK G R p q = if p.1 = q.1 then G p.1 p.2.1 q.2.1 * R p.2.2 q.2.2 else 0 := rfl

theorem BK_mul (G G' : A → Matrix κ κ ℂ) (R R' : Matrix γ γ ℂ) :
    BK G R * BK G' R' = BK (fun a => G a * G' a) (R * R') := by
  ext ⟨a, k, c⟩ ⟨a', k', c'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [BK_apply]
  rw [Finset.sum_eq_single a]
  · simp only [if_true]
    by_cases h : a = a'
    · subst h
      simp only [if_true, Fintype.sum_prod_type, Matrix.mul_apply]
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      ring
    · simp [h]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro x _
    simp [Ne.symm hb]
  · simp

theorem BK_conjT (G : A → Matrix κ κ ℂ) (R : Matrix γ γ ℂ) :
    (BK G R)ᴴ = BK (fun a => (G a)ᴴ) Rᴴ := by
  ext ⟨a, k, c⟩ ⟨a', k', c'⟩
  simp only [Matrix.conjTranspose_apply, BK_apply]
  by_cases h : a = a'
  · subst h; simp [mul_comm]
  · simp [h, Ne.symm h]

theorem BK_one : BK (fun _ : A => (1 : Matrix κ κ ℂ)) (1 : Matrix γ γ ℂ) = 1 := by
  ext ⟨a, k, c⟩ ⟨a', k', c'⟩
  simp only [BK_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : a = a'
  · subst h
    by_cases hk : k = k' <;> by_cases hc : c = c' <;> simp [hk, hc]
  · simp [h]

theorem BK_diag (l : A → κ → ℂ) (m : γ → ℂ) :
    BK (fun a => Matrix.diagonal (l a)) (Matrix.diagonal m) =
      Matrix.diagonal (fun p : A × (κ × γ) => l p.1 p.2.1 * m p.2.2) := by
  ext ⟨a, k, c⟩ ⟨a', k', c'⟩
  simp only [BK_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases h : a = a'
  · subst h
    by_cases hk : k = k' <;> by_cases hc : c = c' <;> simp [hk, hc]
  · simp [h]

theorem herm_eq_spec {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ)
    (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) *
        (hX.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  have h := W46C.spectralFun_id X hX
  unfold WildeQIT.Recover.spectralFun at h
  rw [dif_pos hX] at h
  exact h.symm

theorem unitary_cT_mul {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ)
    (hX : X.IsHermitian) :
    (hX.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hX.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _

theorem sf_BK (g : ℝ → ℂ) (hg : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x * y) = g x * g y)
    (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (R : Matrix γ γ ℂ) (hR : R.PosSemidef) :
    WildeQIT.Recover.spectralFun g (BK C R) =
      BK (fun a => WildeQIT.Recover.spectralFun g (C a)) (WildeQIT.Recover.spectralFun g R) := by
  set U : A → Matrix κ κ ℂ := fun a => ((hC a).1.eigenvectorUnitary : Matrix κ κ ℂ) with hU
  set V : Matrix γ γ ℂ := (hR.1.eigenvectorUnitary : Matrix γ γ ℂ) with hV
  set d : A × (κ × γ) → ℝ := fun p => (hC p.1).1.eigenvalues p.2.1 * hR.1.eigenvalues p.2.2 with hd
  have hW : (BK U V)ᴴ * BK U V = 1 := by
    rw [BK_conjT, BK_mul, ← BK_one]
    congr 1
    · funext a; exact unitary_cT_mul (C a) (hC a).1
    · exact unitary_cT_mul R hR.1
  have hdiag : Matrix.diagonal (fun p : A × (κ × γ) => ((d p : ℝ) : ℂ)) =
      BK (fun a => Matrix.diagonal (fun k => (((hC a).1.eigenvalues k : ℝ) : ℂ)))
        (Matrix.diagonal (fun c => ((hR.1.eigenvalues c : ℝ) : ℂ))) := by
    rw [BK_diag]; congr 1; funext p; simp [hd]
  have hBK : BK C R = BK U V * Matrix.diagonal (fun p => ((d p : ℝ) : ℂ)) * (BK U V)ᴴ := by
    rw [hdiag, BK_conjT, BK_mul, BK_mul]
    congr 1
    · funext a; exact herm_eq_spec (C a) (hC a).1
    · exact herm_eq_spec R hR.1
  have hherm : (BK C R).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [BK_conjT]
    congr 1
    · funext a; exact (hC a).1.eq
    · exact hR.1.eq
  rw [sf_unique g (BK C R) hherm (BK U V) hW d hBK]
  have hgd : Matrix.diagonal (fun p : A × (κ × γ) => g (d p)) =
      BK (fun a => Matrix.diagonal (fun k => g ((hC a).1.eigenvalues k)))
        (Matrix.diagonal (fun c => g (hR.1.eigenvalues c))) := by
    rw [BK_diag]; congr 1; funext p
    exact hg _ _ ((hC p.1).eigenvalues_nonneg _) (hR.eigenvalues_nonneg _)
  rw [hgd, BK_conjT, BK_mul, BK_mul]
  congr 1
  · funext a
    unfold WildeQIT.Recover.spectralFun
    rw [dif_pos (hC a).1]
  · unfold WildeQIT.Recover.spectralFun
    rw [dif_pos hR.1]

end bk

end W46D

namespace W46D

/-! ### Kronecker products, label-block-diagonal operators, the partial trace -/

section kron

open scoped Kronecker

variable {A κ γ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ] [Fintype γ]
  [DecidableEq γ]

theorem sf_kron (g : ℝ → ℂ) (hg : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x * y) = g x * g y)
    (B : Matrix κ κ ℂ) (hB : B.PosSemidef) (R : Matrix γ γ ℂ) (hR : R.PosSemidef) :
    WildeQIT.Recover.spectralFun g (B ⊗ₖ R) =
      WildeQIT.Recover.spectralFun g B ⊗ₖ WildeQIT.Recover.spectralFun g R := by
  set U : Matrix κ κ ℂ := (hB.1.eigenvectorUnitary : Matrix κ κ ℂ) with hU
  set V : Matrix γ γ ℂ := (hR.1.eigenvectorUnitary : Matrix γ γ ℂ) with hV
  set d : κ × γ → ℝ := fun p => hB.1.eigenvalues p.1 * hR.1.eigenvalues p.2 with hd
  have hW : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, unitary_cT_mul B hB.1,
      unitary_cT_mul R hR.1, Matrix.one_kronecker_one]
  have hdiag : Matrix.diagonal (fun p : κ × γ => ((d p : ℝ) : ℂ)) =
      Matrix.diagonal (fun k => ((hB.1.eigenvalues k : ℝ) : ℂ)) ⊗ₖ
        Matrix.diagonal (fun c => ((hR.1.eigenvalues c : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_kronecker_diagonal]; congr 1; funext p; simp [hd]
  have hK : B ⊗ₖ R = (U ⊗ₖ V) * Matrix.diagonal (fun p => ((d p : ℝ) : ℂ)) * (U ⊗ₖ V)ᴴ := by
    rw [hdiag, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← herm_eq_spec B hB.1, ← herm_eq_spec R hR.1]
  have hherm : (B ⊗ₖ R).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_kronecker, hB.1.eq, hR.1.eq]
  rw [sf_unique g (B ⊗ₖ R) hherm (U ⊗ₖ V) hW d hK]
  have hgd : Matrix.diagonal (fun p : κ × γ => g (d p)) =
      Matrix.diagonal (fun k => g (hB.1.eigenvalues k)) ⊗ₖ
        Matrix.diagonal (fun c => g (hR.1.eigenvalues c)) := by
    rw [Matrix.diagonal_kronecker_diagonal]; congr 1; funext p
    exact hg _ _ (hB.eigenvalues_nonneg _) (hR.eigenvalues_nonneg _)
  rw [hgd, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  unfold WildeQIT.Recover.spectralFun
  rw [dif_pos hB.1, dif_pos hR.1]

/-- Operators block diagonal in the label register. -/
def BD (F : A → Matrix (κ × γ) (κ × γ) ℂ) : Matrix (A × (κ × γ)) (A × (κ × γ)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then F p.1 p.2 q.2 else 0

theorem BD_mul (F F' : A → Matrix (κ × γ) (κ × γ) ℂ) :
    BD F * BD F' = BD (fun a => F a * F' a) := by
  ext ⟨a, x⟩ ⟨a', x'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [BD, Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · simp only [if_true]
    by_cases h : a = a'
    · subst h; simp only [if_true]; rw [Matrix.mul_apply]
    · simp [h]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro y _
    simp [Ne.symm hb]
  · simp

theorem BK_eq_BD (G : A → Matrix κ κ ℂ) (R : Matrix γ γ ℂ) :
    BK G R = BD (fun a => G a ⊗ₖ R) := by
  ext ⟨a, k, c⟩ ⟨a', k', c'⟩
  simp only [BK_apply, BD, Matrix.of_apply, Matrix.kronecker_apply]

theorem traceLeft_BK (C : A → Matrix κ κ ℂ) (R : Matrix γ γ ℂ) :
    QAlgorithms.traceLeft (α := A) (β := κ × γ) (BK C R) = (∑ a, C a) ⊗ₖ R := by
  ext ⟨k, c⟩ ⟨k', c'⟩
  simp only [QAlgorithms.traceLeft, Matrix.of_apply, BK_apply, if_true, Matrix.kronecker_apply,
    Matrix.sum_apply, Finset.sum_mul]

theorem chAdj_traceLeft (Y : Matrix (κ × γ) (κ × γ) ℂ) :
    QAlgorithms.Papers.Independent.Dependency50.P21.channelAdjoint
      (QAlgorithms.traceLeft (α := A) (β := κ × γ)) Y = BD (fun _ => Y) := by
  ext ⟨a, x⟩ ⟨a', x'⟩
  simp only [QAlgorithms.Papers.Independent.Dependency50.P21.channelAdjoint, BD, Matrix.of_apply,
    QAlgorithms.traceLeft, Matrix.single_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x']
    · by_cases h : a = a'
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro l _ hl
      apply mul_eq_zero_of_left
      simp [Ne.symm hl]
    · simp
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro l _
    apply mul_eq_zero_of_left
    simp [Ne.symm hk]
  · simp

theorem kron_one_sandwich (M M' : Matrix κ κ ℂ) (X : Matrix (κ × γ) (κ × γ) ℂ) (k k' : κ)
    (c c' : γ) :
    ((M ⊗ₖ (1 : Matrix γ γ ℂ)) * X * (M' ⊗ₖ (1 : Matrix γ γ ℂ))) (k, c) (k', c') =
      (M * (Matrix.of fun i j => X (i, c) (j, c')) * M') k k' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single c']
  · rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
    simp only [Matrix.kronecker_apply, Matrix.one_apply, if_true, mul_one, Matrix.of_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro b _ hb
    simp [Matrix.kronecker_apply, Matrix.one_apply, hb]
  · simp

end kron

end W46D

namespace W46D

/-! ### Scalar identities for the powers in the rotated Petz map -/

section fns

open QAlgorithms.Papers.Independent.Dependency50.P21 (imaginaryScalar)

noncomputable def gs (x : ℝ) : ℂ := ((Real.sqrt x : ℝ) : ℂ)
noncomputable def gi (x : ℝ) : ℂ := (((Real.sqrt x)⁻¹ : ℝ) : ℂ)
noncomputable def spf (z : ℂ) (x : ℝ) : ℂ :=
  if x = 0 then 0 else Complex.exp (z * (Real.log x : ℂ))

theorem mult_gs : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → gs (x * y) = gs x * gs y := by
  intro x y hx _
  unfold gs
  rw [Real.sqrt_mul hx]
  push_cast
  ring

theorem mult_gi : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → gi (x * y) = gi x * gi y := by
  intro x y hx _
  unfold gi
  rw [Real.sqrt_mul hx, mul_inv]
  push_cast
  ring

theorem mult_gt (s : ℝ) :
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → imaginaryScalar s (x * y) = imaginaryScalar s x * imaginaryScalar s y := by
  intro x y _ _
  unfold imaginaryScalar
  by_cases h1 : x = 0
  · simp [h1]
  by_cases h2 : y = 0
  · simp [h2]
  have hxy : x * y ≠ 0 := mul_ne_zero h1 h2
  rw [if_neg hxy, if_neg h1, if_neg h2, ← Complex.exp_add, Real.log_mul h1 h2]
  congr 1
  push_cast
  ring

theorem gs_exp (x : ℝ) (hx : 0 < x) : gs x = Complex.exp ((1 / 2 : ℂ) * (Real.log x : ℂ)) := by
  unfold gs
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem gi_exp (x : ℝ) (hx : 0 < x) : gi x = Complex.exp ((-1 / 2 : ℂ) * (Real.log x : ℂ)) := by
  unfold gi
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le, Real.rpow_def_of_pos hx, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem gt_exp (s x : ℝ) (hx : x ≠ 0) :
    imaginaryScalar s x = Complex.exp (((s : ℂ) * Complex.I) * (Real.log x : ℂ)) := by
  unfold imaginaryScalar
  rw [if_neg hx]
  congr 1
  push_cast
  ring

theorem sf_mul_eq {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (hX : X.PosSemidef)
    (f g h : ℝ → ℂ) (hfg : ∀ x : ℝ, 0 ≤ x → f x * g x = h x) :
    WildeQIT.Recover.spectralFun f X * WildeQIT.Recover.spectralFun g X =
      WildeQIT.Recover.spectralFun h X := by
  rw [W46C.spectralFun_mul _ _ X hX.1]
  exact W46C.spectralFun_congr _ _ X hX.1 (fun i => hfg _ (hX.eigenvalues_nonneg i))

theorem fn_i (u x : ℝ) (hx : 0 ≤ x) :
    imaginaryScalar (-(u / 2)) x * gs x = spf ((1 - (u : ℂ) * Complex.I) / 2) x := by
  unfold spf
  by_cases h : x = 0
  · subst h; simp [imaginaryScalar]
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    rw [if_neg h, gt_exp _ _ h, gs_exp x hp, ← Complex.exp_add]
    congr 1; push_cast; ring

theorem fn_ii (u x : ℝ) (hx : 0 ≤ x) :
    gi x * imaginaryScalar (u / 2) x = spf (-((1 - (u : ℂ) * Complex.I) / 2)) x := by
  unfold spf
  by_cases h : x = 0
  · subst h; simp [imaginaryScalar]
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    rw [if_neg h, gt_exp _ _ h, gi_exp x hp, ← Complex.exp_add]
    congr 1; push_cast; ring

theorem fn_iii (u x : ℝ) (hx : 0 ≤ x) :
    imaginaryScalar (-(u / 2)) x * gi x = spf (-((1 + (u : ℂ) * Complex.I) / 2)) x := by
  unfold spf
  by_cases h : x = 0
  · subst h; simp [imaginaryScalar]
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    rw [if_neg h, gt_exp _ _ h, gi_exp x hp, ← Complex.exp_add]
    congr 1; push_cast; ring

theorem fn_iv (u x : ℝ) (hx : 0 ≤ x) :
    gs x * imaginaryScalar (u / 2) x = spf ((1 + (u : ℂ) * Complex.I) / 2) x := by
  unfold spf
  by_cases h : x = 0
  · subst h; simp [imaginaryScalar]
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    rw [if_neg h, gt_exp _ _ h, gs_exp x hp, ← Complex.exp_add]
    congr 1; push_cast; ring

theorem fn_ind (z : ℂ) (x : ℝ) : spf z x * spf (-z) x = if x = 0 then 0 else 1 := by
  unfold spf
  by_cases h : x = 0
  · simp [h]
  · rw [if_neg h, if_neg h, if_neg h, ← Complex.exp_add]
    rw [show z * (Real.log x : ℂ) + -z * (Real.log x : ℂ) = 0 by ring, Complex.exp_zero]

theorem fn_ind' (z : ℂ) (x : ℝ) : spf (-z) x * spf z x = if x = 0 then 0 else 1 := by
  rw [mul_comm]; exact fn_ind z x

theorem supportPow_eq_sf {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (z : ℂ) :
    WildeQIT.Recover.supportPow X z = WildeQIT.Recover.spectralFun (spf z) X := rfl

theorem supportProj_eq_sf {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    WildeQIT.Recover.supportProj X =
      WildeQIT.Recover.spectralFun (fun x => if x = 0 then 0 else 1) X := rfl

end fns

end W46D

namespace W46D

/-! ### Part (6): the rotated Petz map of the classical-label reference -/

section part6

open scoped Kronecker
open DimFreeShadow (tensorIdRight labelRotated labelRecovery labelCompletion)
open QAlgorithms.Papers.Independent.Dependency50.P21 (imaginaryScalar)

variable {A κ γ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ] [Fintype γ]
  [DecidableEq γ]

theorem BK_herm (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).IsHermitian) (R : Matrix γ γ ℂ)
    (hR : R.IsHermitian) : (BK C R).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [BK_conjT]
  exact congrArg₂ BK (funext fun a => (hC a).eq) hR.eq

theorem kron_herm (B : Matrix κ κ ℂ) (hB : B.IsHermitian) (R : Matrix γ γ ℂ)
    (hR : R.IsHermitian) : (B ⊗ₖ R).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_kronecker, hB.eq, hR.eq]

theorem kron4 {A1 A2 A3 A4 : Matrix κ κ ℂ} {B1 B2 B3 B4 : Matrix γ γ ℂ}
    (Z : Matrix (κ × γ) (κ × γ) ℂ) :
    (A1 ⊗ₖ B1) * ((A2 ⊗ₖ B2) * ((A3 ⊗ₖ B3) * ((A4 ⊗ₖ B4) * Z))) =
      (((A1 * A2) * (A3 * A4)) ⊗ₖ ((B1 * B2) * (B3 * B4))) * Z := by
  have e1 : (A1 * A2 * A3 * A4) ⊗ₖ (B1 * B2 * B3 * B4) =
      (A1 ⊗ₖ B1) * (A2 ⊗ₖ B2) * (A3 ⊗ₖ B3) * (A4 ⊗ₖ B4) := by
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  calc _ = (A1 ⊗ₖ B1) * (A2 ⊗ₖ B2) * (A3 ⊗ₖ B3) * (A4 ⊗ₖ B4) * Z := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [← e1]; simp only [Matrix.mul_assoc]

theorem kron4' {A1 A2 A3 A4 : Matrix κ κ ℂ} {B1 B2 B3 B4 : Matrix γ γ ℂ} :
    (A1 ⊗ₖ B1) * ((A2 ⊗ₖ B2) * ((A3 ⊗ₖ B3) * (A4 ⊗ₖ B4))) =
      ((A1 * A2) * (A3 * A4)) ⊗ₖ ((B1 * B2) * (B3 * B4)) := by
  have e1 : (A1 * A2 * A3 * A4) ⊗ₖ (B1 * B2 * B3 * B4) =
      (A1 ⊗ₖ B1) * (A2 ⊗ₖ B2) * (A3 ⊗ₖ B3) * (A4 ⊗ₖ B4) := by
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  calc _ = (A1 ⊗ₖ B1) * (A2 ⊗ₖ B2) * (A3 ⊗ₖ B3) * (A4 ⊗ₖ B4) := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [← e1]; simp only [Matrix.mul_assoc]


theorem blk (Ca B : Matrix κ κ ℂ) (hCa : Ca.PosSemidef) (hB : B.PosSemidef) (ωC : Matrix γ γ ℂ)
    (hω : ωC.PosSemidef) (u : ℝ) (X : Matrix (κ × γ) (κ × γ) ℂ)
    (hX : (WildeQIT.Recover.supportProj B ⊗ₖ WildeQIT.Recover.supportProj ωC) * X *
      (WildeQIT.Recover.supportProj B ⊗ₖ WildeQIT.Recover.supportProj ωC) = X) :
    (WildeQIT.Recover.spectralFun (imaginaryScalar (-(u / 2))) Ca ⊗ₖ
        WildeQIT.Recover.spectralFun (imaginaryScalar (-(u / 2))) ωC) *
      ((WildeQIT.Recover.spectralFun gs Ca ⊗ₖ WildeQIT.Recover.spectralFun gs ωC) *
          ((WildeQIT.Recover.spectralFun gi B ⊗ₖ WildeQIT.Recover.spectralFun gi ωC) *
              ((WildeQIT.Recover.spectralFun (imaginaryScalar (u / 2)) B ⊗ₖ
                    WildeQIT.Recover.spectralFun (imaginaryScalar (u / 2)) ωC) * X *
                (WildeQIT.Recover.spectralFun (imaginaryScalar (-(u / 2))) B ⊗ₖ
                  WildeQIT.Recover.spectralFun (imaginaryScalar (-(u / 2))) ωC)) *
            (WildeQIT.Recover.spectralFun gi B ⊗ₖ WildeQIT.Recover.spectralFun gi ωC)) *
        (WildeQIT.Recover.spectralFun gs Ca ⊗ₖ WildeQIT.Recover.spectralFun gs ωC)) *
      (WildeQIT.Recover.spectralFun (imaginaryScalar (u / 2)) Ca ⊗ₖ
        WildeQIT.Recover.spectralFun (imaginaryScalar (u / 2)) ωC) =
    ((WildeQIT.Recover.supportPow Ca ((1 - (u : ℂ) * Complex.I) / 2) *
        WildeQIT.Recover.supportPow B (-((1 - (u : ℂ) * Complex.I) / 2))) ⊗ₖ (1 : Matrix γ γ ℂ)) *
      (X * ((WildeQIT.Recover.supportPow B (-((1 + (u : ℂ) * Complex.I) / 2)) *
        WildeQIT.Recover.supportPow Ca ((1 + (u : ℂ) * Complex.I) / 2)) ⊗ₖ (1 : Matrix γ γ ℂ))) := by
  simp only [Matrix.mul_assoc]
  rw [kron4, kron4']
  rw [sf_mul_eq Ca hCa _ _ _ (fn_i u), sf_mul_eq B hB _ _ _ (fn_ii u),
    sf_mul_eq ωC hω _ _ _ (fn_i u), sf_mul_eq ωC hω _ _ _ (fn_ii u),
    sf_mul_eq ωC hω _ _ _ (fun x _ => fn_ind ((1 - (u : ℂ) * Complex.I) / 2) x),
    sf_mul_eq B hB _ _ _ (fn_iii u), sf_mul_eq Ca hCa _ _ _ (fn_iv u),
    sf_mul_eq ωC hω _ _ _ (fn_iii u), sf_mul_eq ωC hω _ _ _ (fn_iv u),
    sf_mul_eq ωC hω _ _ _ (fun x _ => fn_ind' ((1 + (u : ℂ) * Complex.I) / 2) x)]
  rw [← supportProj_eq_sf, ← supportPow_eq_sf, ← supportPow_eq_sf, ← supportPow_eq_sf,
    ← supportPow_eq_sf]
  set P := WildeQIT.Recover.supportProj B
  set Q := WildeQIT.Recover.supportProj ωC
  set M := WildeQIT.Recover.supportPow Ca ((1 - (u : ℂ) * Complex.I) / 2) *
    WildeQIT.Recover.supportPow B (-((1 - (u : ℂ) * Complex.I) / 2))
  set M' := WildeQIT.Recover.supportPow B (-((1 + (u : ℂ) * Complex.I) / 2)) *
    WildeQIT.Recover.supportPow Ca ((1 + (u : ℂ) * Complex.I) / 2)
  have hQQ : Q * Q = Q := W46C.supportProj_idem ωC hω.1
  have L1 : (M ⊗ₖ Q) * (P ⊗ₖ Q) = (M * P) ⊗ₖ Q := by rw [← Matrix.mul_kronecker_mul, hQQ]
  have L2 : (M ⊗ₖ (1 : Matrix γ γ ℂ)) * (P ⊗ₖ Q) = (M * P) ⊗ₖ Q := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have R1 : (P ⊗ₖ Q) * (M' ⊗ₖ Q) = (P * M') ⊗ₖ Q := by rw [← Matrix.mul_kronecker_mul, hQQ]
  have R2 : (P ⊗ₖ Q) * (M' ⊗ₖ (1 : Matrix γ γ ℂ)) = (P * M') ⊗ₖ Q := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  calc (M ⊗ₖ Q) * (X * (M' ⊗ₖ Q))
      = (M ⊗ₖ Q) * (((P ⊗ₖ Q) * X * (P ⊗ₖ Q)) * (M' ⊗ₖ Q)) := by rw [hX]
    _ = ((M ⊗ₖ Q) * (P ⊗ₖ Q)) * X * ((P ⊗ₖ Q) * (M' ⊗ₖ Q)) := by simp only [Matrix.mul_assoc]
    _ = ((M * P) ⊗ₖ Q) * X * ((P * M') ⊗ₖ Q) := by rw [L1, R1]
    _ = ((M ⊗ₖ (1 : Matrix γ γ ℂ)) * (P ⊗ₖ Q)) * X * ((P ⊗ₖ Q) * (M' ⊗ₖ (1 : Matrix γ γ ℂ))) := by
        rw [L2, R2]
    _ = (M ⊗ₖ (1 : Matrix γ γ ℂ)) * (((P ⊗ₖ Q) * X * (P ⊗ₖ Q)) * (M' ⊗ₖ (1 : Matrix γ γ ℂ))) := by
        simp only [Matrix.mul_assoc]
    _ = (M ⊗ₖ (1 : Matrix γ γ ℂ)) * (X * (M' ⊗ₖ (1 : Matrix γ γ ℂ))) := by rw [hX]

theorem part6 (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (ωC : Matrix γ γ ℂ)
    (hω : ωC.PosSemidef) (u : ℝ) (X : Matrix (κ × γ) (κ × γ) ℂ)
    (hX : (WildeQIT.Recover.supportProj (∑ b, C b) ⊗ₖ WildeQIT.Recover.supportProj ωC) * X *
      (WildeQIT.Recover.supportProj (∑ b, C b) ⊗ₖ WildeQIT.Recover.supportProj ωC) = X) :
    rotatedPetz (BK C ωC) (QAlgorithms.traceLeft (α := A) (β := κ × γ)) (u / 2) X =
      Matrix.reindex (Equiv.prodAssoc A κ γ) (Equiv.prodAssoc A κ γ)
        (tensorIdRight (γ := γ) (labelRotated C u) X) := by
  set B := ∑ b, C b with hBdef
  have hB : B.PosSemidef := Matrix.posSemidef_sum _ (fun b _ => hC b)
  have hτh := BK_herm C (fun a => (hC a).1) ωC hω.1
  have hNh := kron_herm B hB.1 ωC hω.1
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.rotatedPetz
    QAlgorithms.Papers.Independent.Dependency50.P21.petz
    QAlgorithms.Papers.Independent.Dependency50.P21.imaginaryPower
  simp only [W46C.spec_eq]
  rw [traceLeft_BK]
  rw [W46C.cfc_eq_spectralFun _ _ hτh, W46C.cfc_eq_spectralFun _ _ hNh]
  rw [chAdj_traceLeft]
  rw [show (fun x : ℝ => ((Real.sqrt x : ℝ) : ℂ)) = gs from rfl,
    show (fun x : ℝ => (((Real.sqrt x)⁻¹ : ℝ) : ℂ)) = gi from rfl]
  rw [sf_BK gs mult_gs C hC ωC hω, sf_kron gi mult_gi B hB ωC hω,
    sf_BK _ (mult_gt (-(u / 2))) C hC ωC hω, sf_BK _ (mult_gt (u / 2)) C hC ωC hω,
    sf_kron _ (mult_gt (-(u / 2))) B hB ωC hω, sf_kron _ (mult_gt (u / 2)) B hB ωC hω]
  simp only [BK_eq_BD, BD_mul]
  have hblk := fun a => blk (C a) B (hC a) hB ωC hω u X hX
  simp only [hblk]
  ext ⟨a, k, c⟩ ⟨a', k', c'⟩
  simp only [BD, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_symm_apply, DimFreeShadow.tensorIdRight, DimFreeShadow.labelRotated,
    DimFreeShadow.blockDiag]
  by_cases h : a = a'
  · subst h
    simp only [if_true]
    rw [← Matrix.mul_assoc, kron_one_sandwich]
    simp only [Matrix.mul_assoc]
    rfl
  · simp [h]

end part6

end W46D

namespace W46D

/-! ### Parts (3)–(4): Kraus form and trace of the rotated label maps -/

section part34

open scoped Kronecker
open DimFreeShadow (tensorIdRight labelRotated labelRecovery labelCompletion)
open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

variable {A κ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ]

theorem supportPow_conjT (X : Matrix κ κ ℂ) (hX : X.IsHermitian) (z : ℂ) :
    (WildeQIT.Recover.supportPow X z)ᴴ = WildeQIT.Recover.supportPow X (star z) := by
  unfold WildeQIT.Recover.supportPow WildeQIT.Recover.spectralFun
  rw [dif_pos hX, dif_pos hX]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc]
  congr 2
  congr 1
  funext i
  simp only [Pi.star_apply]
  split_ifs
  · simp
  · rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, ← Complex.star_def]

noncomputable def Mlab (C : A → Matrix κ κ ℂ) (u : ℝ) (a : A) : Matrix κ κ ℂ :=
  WildeQIT.Recover.supportPow (C a) ((1 - (u : ℂ) * Complex.I) / 2) *
    WildeQIT.Recover.supportPow (∑ b, C b) (-((1 - (u : ℂ) * Complex.I) / 2))

theorem Mlab_conjT (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (u : ℝ) (a : A) :
    (Mlab C u a)ᴴ = WildeQIT.Recover.supportPow (∑ b, C b) (-((1 + (u : ℂ) * Complex.I) / 2)) *
      WildeQIT.Recover.supportPow (C a) ((1 + (u : ℂ) * Complex.I) / 2) := by
  have hB : (∑ b, C b).PosSemidef := Matrix.posSemidef_sum _ (fun b _ => hC b)
  unfold Mlab
  rw [Matrix.conjTranspose_mul, supportPow_conjT _ hB.1, supportPow_conjT _ (hC a).1]
  congr 2
  · simp [Complex.ext_iff, Complex.conj_re, Complex.conj_im]
  · simp [Complex.ext_iff, Complex.conj_re, Complex.conj_im]

theorem labelRotated_eq (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (u : ℝ)
    (X : Matrix κ κ ℂ) :
    labelRotated C u X = DimFreeShadow.blockDiag (fun a => Mlab C u a * X * (Mlab C u a)ᴴ) := by
  unfold labelRotated
  congr 1
  funext a
  rw [Mlab_conjT C hC u a]
  unfold Mlab
  simp only [Matrix.mul_assoc]

/-- The Kraus operators of the rotated label map. -/
noncomputable def Vlab (C : A → Matrix κ κ ℂ) (u : ℝ) (a : A) : Matrix (A × κ) κ ℂ :=
  Matrix.of fun p k => if p.1 = a then Mlab C u a p.2 k else 0

theorem labelRotated_kraus (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (u : ℝ)
    (X : Matrix κ κ ℂ) :
    labelRotated C u X = ∑ a, Vlab C u a * X * (Vlab C u a)ᴴ := by
  rw [labelRotated_eq C hC u X]
  ext ⟨b, k⟩ ⟨b', k'⟩
  simp only [DimFreeShadow.blockDiag, Matrix.of_apply, Matrix.sum_apply]
  have e : ∀ a, (Vlab C u a * X * (Vlab C u a)ᴴ) (b, k) (b', k') =
      if b = a ∧ b' = a then (Mlab C u a * X * (Mlab C u a)ᴴ) k k' else 0 := by
    intro a
    simp only [Matrix.mul_apply, Vlab, Matrix.of_apply, Matrix.conjTranspose_apply]
    by_cases h1 : b = a <;> by_cases h2 : b' = a <;> simp [h1, h2]
  simp_rw [e]
  by_cases h : b = b'
  · subst h
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro a _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact h (h1.trans h2.symm)

theorem spf_one_mul (z : ℂ) (x : ℝ) (hx : 0 ≤ x) (hz : z + (1 - z) = 1) :
    spf z x * spf (1 - z) x = (x : ℂ) := by
  unfold spf
  by_cases h : x = 0
  · simp [h]
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    rw [if_neg h, if_neg h, ← Complex.exp_add, ← add_mul, hz, one_mul,
      ← Complex.ofReal_exp, Real.exp_log hp]

theorem vlab_cTmul (C : A → Matrix κ κ ℂ) (u : ℝ) (a : A) :
    (Vlab C u a)ᴴ * Vlab C u a = (Mlab C u a)ᴴ * Mlab C u a := by
  ext k k'
  simp only [Matrix.mul_apply, Vlab, Matrix.of_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem vlab_trace (C : A → Matrix κ κ ℂ) (u : ℝ) (a : A) (X : Matrix κ κ ℂ) :
    (Vlab C u a * X * (Vlab C u a)ᴴ).trace = ((Mlab C u a)ᴴ * Mlab C u a * X).trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, vlab_cTmul]

theorem supportPow_half_mul (Ca : Matrix κ κ ℂ) (hCa : Ca.PosSemidef) (u : ℝ) :
    WildeQIT.Recover.supportPow Ca ((1 + (u : ℂ) * Complex.I) / 2) *
      WildeQIT.Recover.supportPow Ca ((1 - (u : ℂ) * Complex.I) / 2) = Ca := by
  rw [supportPow_eq_sf, supportPow_eq_sf,
    sf_mul_eq Ca hCa _ _ (fun x : ℝ => (x : ℂ)), W46C.spectralFun_id _ hCa.1]
  intro x hx
  have := spf_one_mul ((1 + (u : ℂ) * Complex.I) / 2) x hx (by ring)
  rw [show (1 : ℂ) - (1 + (u : ℂ) * Complex.I) / 2 = (1 - (u : ℂ) * Complex.I) / 2 by ring]
    at this
  exact this

theorem mlab_cTmul (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (u : ℝ) (a : A) :
    (Mlab C u a)ᴴ * Mlab C u a =
      WildeQIT.Recover.supportPow (∑ b, C b) (-((1 + (u : ℂ) * Complex.I) / 2)) * C a *
        WildeQIT.Recover.supportPow (∑ b, C b) (-((1 - (u : ℂ) * Complex.I) / 2)) := by
  rw [Mlab_conjT C hC u a]
  unfold Mlab
  calc _ = WildeQIT.Recover.supportPow (∑ b, C b) (-((1 + (u : ℂ) * Complex.I) / 2)) *
        (WildeQIT.Recover.supportPow (C a) ((1 + (u : ℂ) * Complex.I) / 2) *
          WildeQIT.Recover.supportPow (C a) ((1 - (u : ℂ) * Complex.I) / 2)) *
        WildeQIT.Recover.supportPow (∑ b, C b) (-((1 - (u : ℂ) * Complex.I) / 2)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [supportPow_half_mul (C a) (hC a) u]

theorem sandwich_proj (B : Matrix κ κ ℂ) (hB : B.PosSemidef) (u : ℝ) :
    WildeQIT.Recover.supportPow B (-((1 + (u : ℂ) * Complex.I) / 2)) * B *
        WildeQIT.Recover.supportPow B (-((1 - (u : ℂ) * Complex.I) / 2)) =
      WildeQIT.Recover.supportProj B := by
  rw [supportPow_eq_sf, supportPow_eq_sf, supportProj_eq_sf]
  have h3 : WildeQIT.Recover.spectralFun (spf (-((1 + (u : ℂ) * Complex.I) / 2))) B *
      WildeQIT.Recover.spectralFun (fun x : ℝ => (x : ℂ)) B *
      WildeQIT.Recover.spectralFun (spf (-((1 - (u : ℂ) * Complex.I) / 2))) B =
      WildeQIT.Recover.spectralFun (fun x => if x = 0 then 0 else 1) B := by
    rw [sf_mul_eq B hB _ _ (fun x => spf (-((1 + (u : ℂ) * Complex.I) / 2)) x * (x : ℂ))
      (fun x _ => rfl)]
    rw [sf_mul_eq B hB _ _ (fun x => if x = 0 then 0 else 1)]
    intro x hx
    unfold spf
    by_cases h : x = 0
    · simp [h]
    · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
      rw [if_neg h, if_neg h, if_neg h]
      have hx' : (x : ℂ) = Complex.exp (Real.log x : ℂ) := by
        rw [← Complex.ofReal_exp, Real.exp_log hp]
      rw [hx', ← Complex.exp_add, ← Complex.exp_add]
      rw [show -((1 + (u : ℂ) * Complex.I) / 2) * (Real.log x : ℂ) + (Real.log x : ℂ) +
          -((1 - (u : ℂ) * Complex.I) / 2) * (Real.log x : ℂ) = 0 by ring, Complex.exp_zero]
  rw [W46C.spectralFun_id B hB.1] at h3
  exact h3

theorem sum_mlab (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (u : ℝ) :
    ∑ a, (Mlab C u a)ᴴ * Mlab C u a = WildeQIT.Recover.supportProj (∑ b, C b) := by
  have hB : (∑ b, C b).PosSemidef := Matrix.posSemidef_sum _ (fun b _ => hC b)
  simp_rw [mlab_cTmul C hC u]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact sandwich_proj _ hB u

theorem labelRotated_trace (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (u : ℝ)
    (X : Matrix κ κ ℂ) :
    (labelRotated C u X).trace = (WildeQIT.Recover.supportProj (∑ b, C b) * X).trace := by
  rw [labelRotated_kraus C hC u X, Matrix.trace_sum]
  simp_rw [vlab_trace]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_mlab C hC u]

end part34

end W46D

namespace W46D

/-! ### Integrability and trace of the averaged label recovery -/

section part4

open scoped Kronecker
open DimFreeShadow (tensorIdRight labelRotated labelRecovery labelCompletion)
open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

variable {A κ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ]

theorem BC.blockDiag (F : ℝ → A → Matrix κ κ ℂ) (h : ∀ a, W46C.BC (fun u => F u a)) :
    W46C.BC (fun u => DimFreeShadow.blockDiag (F u)) := by
  choose hc K hK using h
  refine ⟨fun p q => ?_, ∑ a, |K a|, fun u p q => ?_⟩
  · simp only [DimFreeShadow.blockDiag, Matrix.of_apply]
    split_ifs with h1
    · exact hc p.1 p.2 q.2
    · exact continuous_const
  · simp only [DimFreeShadow.blockDiag, Matrix.of_apply]
    have hsum : |K p.1| ≤ ∑ a, |K a| :=
      Finset.single_le_sum (f := fun a => |K a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    split_ifs with h1
    · exact (hK p.1 u p.2 q.2).trans ((le_abs_self _).trans hsum)
    · simp only [norm_zero]
      exact (abs_nonneg _).trans hsum

theorem spf_split (z w : ℂ) (x : ℝ) (hx : 0 ≤ x) : spf z x * spf w x = spf (z + w) x := by
  unfold spf
  by_cases h : x = 0
  · simp [h]
  · rw [if_neg h, if_neg h, if_neg h, ← Complex.exp_add, ← add_mul]

theorem BC_Mlab (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (a : A) :
    W46C.BC (fun u : ℝ => Mlab C u a) := by
  have hB : (∑ b, C b).PosSemidef := Matrix.posSemidef_sum _ (fun b _ => hC b)
  have e : (fun u : ℝ => Mlab C u a) = fun u =>
      (WildeQIT.Recover.supportPow (C a) (1 / 2) *
        WildeQIT.Recover.supportPow (C a) ((((-1 / 2) * u : ℝ) : ℂ) * Complex.I)) *
      (WildeQIT.Recover.supportPow (∑ b, C b) (-1 / 2) *
        WildeQIT.Recover.supportPow (∑ b, C b) ((((1 / 2) * u : ℝ) : ℂ) * Complex.I)) := by
    funext u
    unfold Mlab
    rw [supportPow_eq_sf, supportPow_eq_sf, supportPow_eq_sf, supportPow_eq_sf, supportPow_eq_sf,
      supportPow_eq_sf, sf_mul_eq (C a) (hC a) _ _ _ (spf_split _ _),
      sf_mul_eq _ hB _ _ _ (spf_split _ _)]
    congr 2
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [e]
  exact ((W46C.BC.const _).mul (W46C.BC.supportPowI _ _)).mul
    ((W46C.BC.const _).mul (W46C.BC.supportPowI _ _))

theorem BC_labelRotated (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (X : Matrix κ κ ℂ) :
    W46C.BC (fun u : ℝ => labelRotated C u X) := by
  have e : (fun u : ℝ => labelRotated C u X) = fun u =>
      DimFreeShadow.blockDiag (fun a => Mlab C u a * X * (Mlab C u a)ᴴ) := by
    funext u; exact labelRotated_eq C hC u X
  rw [e]
  exact BC.blockDiag _ (fun a => ((BC_Mlab C hC a).mul (W46C.BC.const X)).mul (BC_Mlab C hC a).conjT)

theorem labelRecovery_trace (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef)
    (X : Matrix κ κ ℂ) :
    (labelRecovery C X).trace = (WildeQIT.Recover.supportProj (∑ b, C b) * X).trace := by
  have hF := BC_labelRotated C hC X
  unfold labelRecovery
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.of_apply]
  rw [← integral_finset_sum _ (fun i _ => W46C.BC.int_beta hF i i)]
  have h1 : ∀ u : ℝ, ∑ i, (betaZero u : ℂ) * labelRotated C u X i i =
      (betaZero u : ℂ) * (WildeQIT.Recover.supportProj (∑ b, C b) * X).trace := by
    intro u
    rw [← Finset.mul_sum, ← labelRotated_trace C hC u X]
    rfl
  simp_rw [h1]
  exact W46C.integral_beta_const _

theorem labelRecovery_add (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef)
    (X Y : Matrix κ κ ℂ) :
    labelRecovery C (X + Y) = labelRecovery C X + labelRecovery C Y := by
  ext p q
  unfold labelRecovery
  simp only [Matrix.of_apply, Matrix.add_apply]
  rw [← integral_add (W46C.BC.int_beta (BC_labelRotated C hC X) p q)
    (W46C.BC.int_beta (BC_labelRotated C hC Y) p q)]
  apply integral_congr_ae
  filter_upwards with u
  rw [labelRotated_kraus C hC u, labelRotated_kraus C hC u, labelRotated_kraus C hC u]
  simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, Matrix.add_apply, mul_add]

theorem labelRecovery_smul (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef) (c : ℂ)
    (X : Matrix κ κ ℂ) : labelRecovery C (c • X) = c • labelRecovery C X := by
  ext p q
  unfold labelRecovery
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [labelRotated_kraus C hC u, labelRotated_kraus C hC u]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, Matrix.smul_apply, smul_eq_mul]
  ring

end part4

end W46D

namespace W46D

/-! ### Part (5): the completed averaged label recovery is a channel -/

section part5

open scoped Kronecker
open DimFreeShadow (tensorIdRight labelRotated labelRecovery labelCompletion)
open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem cj_kraus_psd {ι : Type} [Fintype ι] (K : ι → Matrix I J ℂ) :
    (Matrix.of fun (r c : J × I) =>
      (∑ m, K m * Matrix.single c.1 r.1 (1 : ℂ) * (K m)ᴴ) c.2 r.2).PosSemidef := by
  have e : (Matrix.of fun (r c : J × I) =>
      (∑ m, K m * Matrix.single c.1 r.1 (1 : ℂ) * (K m)ᴴ) c.2 r.2) =
      ∑ m, (Matrix.of fun (r : J × I) (_ : Unit) => star (K m r.2 r.1)) *
        (Matrix.of fun (r : J × I) (_ : Unit) => star (K m r.2 r.1))ᴴ := by
    ext r c
    rw [Matrix.of_apply, Matrix.sum_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro m _
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      Finset.univ_unique, Finset.sum_singleton, star_star, Matrix.single_apply]
    rw [Finset.sum_eq_single r.1]
    · rw [Finset.sum_eq_single c.1]
      · simp [mul_comm]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro b _ hb
      rw [Finset.sum_eq_zero]
      · simp
      · intro a _
        simp [Ne.symm hb]
    · simp
  rw [e]
  exact Matrix.posSemidef_sum _ (fun m _ => Matrix.posSemidef_self_mul_conjTranspose _)

/-- An averaged family of Kraus maps whose `β₀`-average is a trace-preserving linear map is a
channel. -/
theorem avg_channel (Lc : Matrix J J ℂ →ₗ[ℂ] Matrix I I ℂ)
    (Lu : ℝ → Matrix J J ℂ → Matrix I I ℂ)
    (hKr : ∀ u, ∃ (m : ℕ) (K : Fin m → Matrix I J ℂ), ∀ X, Lu u X = ∑ i, K i * X * (K i)ᴴ)
    (hint : ∀ r c : J × I,
      Integrable (fun u => Lu u (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2) W46C.μβ)
    (hcj : ∀ r c : J × I, Lc (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2 =
      ∫ u, (betaZero u : ℂ) * Lu u (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2)
    (htp : ∀ X, (Lc X).trace = X.trace) : QAlgorithms.IsChannel Lc := by
  set CJt : ℝ → Matrix (J × I) (J × I) ℂ := fun u => Matrix.of fun r c =>
    Lu u (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2 with hCJt
  have hpsd : ∀ u, 0 ≤ CJt u := by
    intro u
    obtain ⟨m, K, hK⟩ := hKr u
    rw [Matrix.nonneg_iff_posSemidef]
    have := cj_kraus_psd K
    simp only [hCJt, hK]
    exact this
  have hint' : Integrable CJt W46C.μβ := W46C.int_of_entries W46C.μβ CJt (fun r c => hint r c)
  have hconv : Convex ℝ (Set.Ici (0 : Matrix (J × I) (J × I) ℂ)) :=
    (CFC.concaveOn_sqrt (A := Matrix (J × I) (J × I) ℂ)).1
  have hmem := hconv.integral_mem W46C.ici_closed (Filter.Eventually.of_forall hpsd) hint'
  have heq : ∫ u, CJt u ∂W46C.μβ = OCB2012.cjMatrix Lc := by
    ext r c
    rw [W46C.integral_entry W46C.μβ CJt hint' r c, W46C.integral_μβ]
    simp only [OCB2012.cjMatrix, Matrix.of_apply, hCJt]
    rw [hcj]
  have hcjp : (OCB2012.cjMatrix Lc).PosSemidef := by
    rw [← heq, ← Matrix.nonneg_iff_posSemidef]; exact hmem
  obtain ⟨K, hK⟩ := OCB2012.exists_kraus_of_cj_posSemidef Lc hcjp
  have hKF : ∑ x, (K x)ᴴ * K x = 1 := by
    apply W46C.ext_of_trace_mul
    intro X
    rw [Matrix.one_mul, ← htp X, hK X]
    unfold PeresTerno.krausUpdate
    rw [Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Matrix.trace_mul_comm (K x * X), ← Matrix.mul_assoc]
  refine ⟨Fintype.card (J × I), fun j => K ((Fintype.equivFin (J × I)).symm j), ?_, ?_⟩
  · unfold QAlgorithms.IsKrausFamily
    rw [← hKF]
    exact Equiv.sum_comp (Fintype.equivFin (J × I)).symm (fun x => (K x)ᴴ * K x)
  · intro ρ
    rw [hK ρ]
    unfold PeresTerno.krausUpdate QAlgorithms.krausApply
    exact (Equiv.sum_comp (Fintype.equivFin (J × I)).symm (fun x => K x * ρ * (K x)ᴴ)).symm

end part5

end W46D

namespace W46D

section part5b

open scoped Kronecker
open DimFreeShadow (tensorIdRight labelRotated labelRecovery labelCompletion)
open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

variable {A κ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ]

/-- The completed rotated label map. -/
noncomputable def Lu (C : A → Matrix κ κ ℂ) (u : ℝ) (X : Matrix κ κ ℂ) : Matrix (A × κ) (A × κ) ℂ :=
  labelRotated C u (WildeQIT.Recover.supportProj (∑ b, C b) * X *
      WildeQIT.Recover.supportProj (∑ b, C b)) +
    Matrix.trace ((1 - WildeQIT.Recover.supportProj (∑ b, C b)) * X) • DimFreeShadow.blockDiag C

/-- Kraus operators of the completed rotated label map. -/
noncomputable def Klab (C : A → Matrix κ κ ℂ) (u : ℝ) :
    A ⊕ ((A × κ) × κ) → Matrix (A × κ) κ ℂ
  | Sum.inl a => Vlab C u a * WildeQIT.Recover.supportProj (∑ b, C b)
  | Sum.inr ij => CFC.sqrt (DimFreeShadow.blockDiag C) * Matrix.single ij.1 ij.2 (1 : ℂ) *
      (1 - WildeQIT.Recover.supportProj (∑ b, C b))

theorem trace_part (S : Matrix (A × κ) (A × κ) ℂ) (hS : Sᴴ = S) (Q Y : Matrix κ κ ℂ)
    (hQ : Qᴴ = Q) :
    ∑ ij : (A × κ) × κ, (S * Matrix.single ij.1 ij.2 (1 : ℂ) * Q) * Y *
        (S * Matrix.single ij.1 ij.2 (1 : ℂ) * Q)ᴴ =
      (Q * Y * Q).trace • (S * S) := by
  have e1 : ∀ ij : (A × κ) × κ, (S * Matrix.single ij.1 ij.2 (1 : ℂ) * Q) * Y *
      (S * Matrix.single ij.1 ij.2 (1 : ℂ) * Q)ᴴ =
      S * Matrix.single ij.1 ij.1 ((Q * Y * Q) ij.2 ij.2) * S := by
    intro ij
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS, hQ, Matrix.conjTranspose_single,
      star_one]
    rw [show S * Matrix.single ij.1 ij.2 (1 : ℂ) * Q * Y *
        (Q * (Matrix.single ij.2 ij.1 (1 : ℂ) * S)) =
        S * (Matrix.single ij.1 ij.2 (1 : ℂ) * (Q * Y * Q) * Matrix.single ij.2 ij.1 (1 : ℂ)) * S by
      simp only [Matrix.mul_assoc]]
    rw [Matrix.single_mul_mul_single, one_mul, mul_one]
  simp_rw [e1]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  have e2 : ∀ i : A × κ, ∑ j : κ, Matrix.single i i ((Q * Y * Q) j j) =
      Matrix.single i i ((Q * Y * Q).trace) := by
    intro i
    ext p q
    rw [Matrix.sum_apply]
    simp only [Matrix.single_apply]
    by_cases h : i = p ∧ i = q
    · have h1 : ∀ x : κ, (if i = p ∧ i = q then (Q * Y * Q) x x else 0) = (Q * Y * Q) x x :=
        fun x => if_pos h
      simp only [h1, if_pos h]
      rfl
    · have h1 : ∀ x : κ, (if i = p ∧ i = q then (Q * Y * Q) x x else 0) = 0 := fun x => if_neg h
      simp only [h1, if_neg h, Finset.sum_const_zero]
  simp_rw [e2]
  have e3 : ∑ i : A × κ, Matrix.single i i ((Q * Y * Q).trace) = (Q * Y * Q).trace • (1 : Matrix (A × κ) (A × κ) ℂ) := by
    ext p q
    rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Matrix.single_apply]
    by_cases h : p = q
    · subst h; simp
    · rw [if_neg h, smul_zero]
      exact Finset.sum_eq_zero (fun c _ => if_neg (fun hc => h (hc.1.symm.trans hc.2)))
  rw [e3, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

theorem Lu_kraus (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef)
    (hσ : (DimFreeShadow.blockDiag C).PosSemidef) (u : ℝ) (X : Matrix κ κ ℂ) :
    Lu C u X = ∑ s, Klab C u s * X * (Klab C u s)ᴴ := by
  have hB : (∑ b, C b).PosSemidef := Matrix.posSemidef_sum _ (fun b _ => hC b)
  unfold Lu
  rw [Fintype.sum_sum_type]
  simp only [Klab]
  set P := WildeQIT.Recover.supportProj (∑ b, C b) with hP
  have hPh : Pᴴ = P := (W46C.supportProj_herm _ hB.1).eq
  have hQh : (1 - P)ᴴ = 1 - P := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hPP : P * P = P := W46C.supportProj_idem _ hB.1
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
  have hS : (CFC.sqrt (DimFreeShadow.blockDiag C))ᴴ = CFC.sqrt (DimFreeShadow.blockDiag C) := by
    rw [← Matrix.star_eq_conjTranspose]; exact (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hSS : CFC.sqrt (DimFreeShadow.blockDiag C) * CFC.sqrt (DimFreeShadow.blockDiag C) =
      DimFreeShadow.blockDiag C :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr hσ)
  congr 1
  · rw [labelRotated_kraus C hC u]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.conjTranspose_mul, hPh]
    simp only [Matrix.mul_assoc]
  · rw [trace_part _ hS (1 - P) X hQh, hSS]
    congr 1
    rw [Matrix.trace_mul_comm ((1 - P) * X) (1 - P), ← Matrix.mul_assoc, hQQ]

end part5b

end W46D

namespace W46D

section part5c

open scoped Kronecker
open DimFreeShadow (tensorIdRight labelRotated labelRecovery labelCompletion)
open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

variable {A κ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ]

theorem labelCompletion_trace (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef)
    (hσ1 : (DimFreeShadow.blockDiag C).trace = 1) (X : Matrix κ κ ℂ) :
    (labelCompletion C X).trace = X.trace := by
  have hB : (∑ b, C b).PosSemidef := Matrix.posSemidef_sum _ (fun b _ => hC b)
  have hPP := W46C.supportProj_idem _ hB.1
  unfold labelCompletion
  rw [Matrix.trace_add, labelRecovery_trace C hC, Matrix.trace_smul, hσ1, smul_eq_mul, mul_one]
  set P := WildeQIT.Recover.supportProj (∑ b, C b)
  have e1 : (P * (P * X * P)).trace = (P * X).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP]
  rw [e1, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  ring

theorem part5 (C : A → Matrix κ κ ℂ) (hC : ∀ a, (C a).PosSemidef)
    (hσ : (DimFreeShadow.blockDiag C).PosSemidef) (hσ1 : (DimFreeShadow.blockDiag C).trace = 1) :
    QAlgorithms.IsChannel (labelCompletion C) := by
  let LcL : Matrix κ κ ℂ →ₗ[ℂ] Matrix (A × κ) (A × κ) ℂ :=
    { toFun := labelCompletion C
      map_add' := fun X Y => by
        unfold labelCompletion
        rw [Matrix.mul_add, Matrix.add_mul, labelRecovery_add C hC, Matrix.mul_add,
          Matrix.trace_add, add_smul]
        abel
      map_smul' := fun c X => by
        unfold labelCompletion
        rw [Matrix.mul_smul, Matrix.smul_mul, labelRecovery_smul C hC, Matrix.mul_smul,
          Matrix.trace_smul, smul_add, smul_assoc, RingHom.id_apply] }
  have hKr : ∀ u, ∃ (m : ℕ) (K : Fin m → Matrix (A × κ) κ ℂ),
      ∀ X, Lu C u X = ∑ i, K i * X * (K i)ᴴ := by
    intro u
    refine ⟨Fintype.card (A ⊕ ((A × κ) × κ)),
      fun i => Klab C u ((Fintype.equivFin (A ⊕ ((A × κ) × κ))).symm i), fun X => ?_⟩
    rw [Lu_kraus C hC hσ u X]
    exact (Equiv.sum_comp (Fintype.equivFin (A ⊕ ((A × κ) × κ))).symm
      (fun s => Klab C u s * X * (Klab C u s)ᴴ)).symm
  have hint : ∀ r c : κ × (A × κ),
      Integrable (fun u => Lu C u (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2) W46C.μβ := by
    intro r c
    have h1 := W46C.BC.int_μβ (BC_labelRotated C hC (WildeQIT.Recover.supportProj (∑ b, C b) *
      Matrix.single c.1 r.1 (1 : ℂ) * WildeQIT.Recover.supportProj (∑ b, C b))) c.2 r.2
    have h2 := integrable_const (μ := W46C.μβ)
      ((Matrix.trace ((1 - WildeQIT.Recover.supportProj (∑ b, C b)) *
        Matrix.single c.1 r.1 (1 : ℂ)) • DimFreeShadow.blockDiag C) c.2 r.2)
    have := h1.add h2
    simp only [Lu, Matrix.add_apply]
    exact this
  have hcj : ∀ r c : κ × (A × κ), LcL (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2 =
      ∫ u, (betaZero u : ℂ) * Lu C u (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2 := by
    intro r c
    simp only [LcL, LinearMap.coe_mk, AddHom.coe_mk, labelCompletion, Lu, Matrix.add_apply]
    simp_rw [mul_add]
    set Y := WildeQIT.Recover.supportProj (∑ b, C b) * Matrix.single c.1 r.1 (1 : ℂ) *
      WildeQIT.Recover.supportProj (∑ b, C b) with hY
    set w := (Matrix.trace ((1 - WildeQIT.Recover.supportProj (∑ b, C b)) *
      Matrix.single c.1 r.1 (1 : ℂ)) • DimFreeShadow.blockDiag C) c.2 r.2 with hw
    have h1 : Integrable (fun u : ℝ => (betaZero u : ℂ) * labelRotated C u Y c.2 r.2) :=
      W46C.BC.int_beta (BC_labelRotated C hC Y) c.2 r.2
    have h2 : Integrable (fun u : ℝ => (betaZero u : ℂ) * w) :=
      (W46C.betaZero_int.ofReal).mul_const _
    rw [integral_add h1 h2, W46C.integral_beta_const]
    rfl
  have htp : ∀ X, (LcL X).trace = X.trace := fun X => labelCompletion_trace C hC hσ1 X
  exact avg_channel LcL (Lu C) hKr hint hcj htp

end part5c

end W46D

namespace W46D

/-! ### Partial traces of states; parts (1)–(2) -/

section ptr

open scoped Kronecker

theorem traceLeft_psd {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) (hM : M.PosSemidef) :
    (QAlgorithms.traceLeft M).PosSemidef := by
  have e : QAlgorithms.traceLeft M = ∑ a, (Matrix.of fun (b : β) (p : α × β) =>
      if p = (a, b) then (1 : ℂ) else 0) * M *
      (Matrix.of fun (b : β) (p : α × β) => if p = (a, b) then (1 : ℂ) else 0)ᴴ := by
    ext b b'
    simp only [QAlgorithms.traceLeft, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single (a, b')]
    · rw [Finset.sum_eq_single (a, b)]
      · simp
      · intro p _ hp; simp [hp]
      · simp
    · intro q _ hq; simp [hq]
    · simp
  rw [e]
  exact Matrix.posSemidef_sum _ (fun a _ => hM.mul_mul_conjTranspose_same _)

theorem traceRight_psd {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) (hM : M.PosSemidef) :
    (QAlgorithms.traceRight M).PosSemidef := by
  have e : QAlgorithms.traceRight M = ∑ h, (Matrix.of fun (j : α) (p : α × β) =>
      if p = (j, h) then (1 : ℂ) else 0) * M *
      (Matrix.of fun (j : α) (p : α × β) => if p = (j, h) then (1 : ℂ) else 0)ᴴ := by
    ext j k
    simp only [QAlgorithms.traceRight, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.sum_eq_single (k, h)]
    · rw [Finset.sum_eq_single (j, h)]
      · simp
      · intro p _ hp; simp [hp]
      · simp
    · intro q _ hq; simp [hq]
    · simp
  rw [e]
  exact Matrix.posSemidef_sum _ (fun h _ => hM.mul_mul_conjTranspose_same _)

theorem traceLeft_trace {α β : Type} [Fintype α] [Fintype β] (M : Matrix (α × β) (α × β) ℂ) :
    (QAlgorithms.traceLeft M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, QAlgorithms.traceLeft, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

theorem traceRight_trace {α β : Type} [Fintype α] [Fintype β] (M : Matrix (α × β) (α × β) ℂ) :
    (QAlgorithms.traceRight M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, QAlgorithms.traceRight, Matrix.of_apply]
  rw [Fintype.sum_prod_type]

theorem traceLeft_density {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) (hM : WildeQIT.IsDensityOperator M) :
    WildeQIT.IsDensityOperator (QAlgorithms.traceLeft M) :=
  ⟨traceLeft_psd M hM.1, by rw [traceLeft_trace]; exact hM.2⟩

theorem traceRight_density {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) (hM : WildeQIT.IsDensityOperator M) :
    WildeQIT.IsDensityOperator (QAlgorithms.traceRight M) :=
  ⟨traceRight_psd M hM.1, by rw [traceRight_trace]; exact hM.2⟩

end ptr

end W46D

namespace W46D

/-! ### Parts (1), (2), (7) -/

section part17

open scoped Kronecker
open DimFreeShadow (tensorIdRight labelRotated labelRecovery labelCompletion)
open QAlgorithms.Papers.Independent.Dependency50.P21 (IsSupported)
open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

variable {A κ γ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ] [Fintype γ]
  [DecidableEq γ]

def Cof (ω : Matrix (A × (κ × γ)) (A × (κ × γ)) ℂ) : A → Matrix κ κ ℂ :=
  fun a => Matrix.of fun k k' => ∑ c, ω (a, (k, c)) (a, (k', c))

def ωCof (ω : Matrix (A × (κ × γ)) (A × (κ × γ)) ℂ) : Matrix γ γ ℂ :=
  Matrix.of fun c c' => ∑ a, ∑ k, ω (a, (k, c)) (a, (k, c'))

theorem pinv {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    WildeQIT.Recover.supportPow X (-1) * X = WildeQIT.Recover.supportProj X := by
  have h3 : WildeQIT.Recover.spectralFun (spf (-1)) X *
      WildeQIT.Recover.spectralFun (fun x : ℝ => (x : ℂ)) X =
      WildeQIT.Recover.spectralFun (fun x => if x = 0 then 0 else 1) X := by
    rw [sf_mul_eq X hX _ _ (fun x => if x = 0 then 0 else 1)]
    intro x hx
    unfold spf
    by_cases h : x = 0
    · simp [h]
    · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
      rw [if_neg h, if_neg h]
      have hx' : (x : ℂ) = Complex.exp (Real.log x : ℂ) := by
        rw [← Complex.ofReal_exp, Real.exp_log hp]
      rw [hx', ← Complex.exp_add]
      rw [show (-1 : ℂ) * (Real.log x : ℂ) + (Real.log x : ℂ) = 0 by ring, Complex.exp_zero]
  rw [W46C.spectralFun_id X hX.1] at h3
  exact h3

theorem part1 (ω : Matrix (A × (κ × γ)) (A × (κ × γ)) ℂ) (hω : WildeQIT.IsDensityOperator ω)
    (hcl : ∀ a a' : A, a ≠ a' → ∀ x x' : κ × γ, ω (a, x) (a', x') = 0) :
    IsSupported ω (BK (Cof ω) (ωCof ω)) ∧
      (DimFreeShadow.blockDiag (Cof ω)).PosSemidef ∧ (DimFreeShadow.blockDiag (Cof ω)).trace = 1 := by
  set e := Equiv.prodAssoc A κ γ with he
  set ω' : Matrix ((A × κ) × γ) ((A × κ) × γ) ℂ := ω.submatrix e e with hω'
  have hω'd : WildeQIT.IsDensityOperator ω' := by
    refine ⟨hω.1.submatrix e, ?_⟩
    rw [← hω.2]
    simp only [hω', Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact Equiv.sum_comp e (fun z => ω z z)
  have hTR : QAlgorithms.traceRight ω' = DimFreeShadow.blockDiag (Cof ω) := by
    ext ⟨a, k⟩ ⟨a', k'⟩
    simp only [QAlgorithms.traceRight, DimFreeShadow.blockDiag, Cof, Matrix.of_apply, hω',
      Matrix.submatrix_apply, he, Equiv.prodAssoc_apply]
    by_cases h : a = a'
    · subst h; simp
    · rw [if_neg h]
      exact Finset.sum_eq_zero (fun c _ => hcl a a' h _ _)
  have hTL : QAlgorithms.traceLeft ω' = ωCof ω := by
    ext c c'
    simp only [QAlgorithms.traceLeft, ωCof, Matrix.of_apply, hω', Matrix.submatrix_apply, he,
      Equiv.prodAssoc_apply]
    rw [Fintype.sum_prod_type]
  have hbd : (DimFreeShadow.blockDiag (Cof ω)).PosSemidef := by
    rw [← hTR]; exact traceRight_psd ω' hω'd.1
  have hbd1 : (DimFreeShadow.blockDiag (Cof ω)).trace = 1 := by
    rw [← hTR, traceRight_trace]; exact hω'd.2
  have hωC : (ωCof ω).PosSemidef := by
    rw [← hTL]; exact traceLeft_psd ω' hω'd.1
  refine ⟨?_, hbd, hbd1⟩
  have h38 := (DimFreeShadow.lemma_b_1 (U := A × κ) (V := γ) (n := Unit) (m := Unit)).1 ω' hω'd
  rw [hTR, hTL] at h38
  set Pk := WildeQIT.Recover.supportProj (DimFreeShadow.blockDiag (Cof ω)) with hPk
  set Q := WildeQIT.Recover.supportProj (ωCof ω) with hQ
  have hPkh : Pkᴴ = Pk := (W46C.supportProj_herm _ hbd.1).eq
  have hQh : Qᴴ = Q := (W46C.supportProj_herm _ hωC.1).eq
  have hR : ω' * (Pk ⊗ₖ Q) = ω' := by
    have := congrArg Matrix.conjTranspose h38
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hPkh, hQh, hω'd.1.1.eq] at this
    exact this
  have hpk : Pk ⊗ₖ Q = (WildeQIT.Recover.supportPow (DimFreeShadow.blockDiag (Cof ω)) (-1) ⊗ₖ
      WildeQIT.Recover.supportPow (ωCof ω) (-1)) * (DimFreeShadow.blockDiag (Cof ω) ⊗ₖ ωCof ω) := by
    rw [← Matrix.mul_kronecker_mul, pinv _ hbd, pinv _ hωC]
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  set v' : (A × κ) × γ → ℂ := fun y => v (e y) with hv'
  have h1 : (DimFreeShadow.blockDiag (Cof ω) ⊗ₖ ωCof ω) *ᵥ v' = 0 := by
    funext x
    have := congrFun hv (e x)
    rw [Pi.zero_apply] at this ⊢
    rw [← this]
    simp only [Matrix.mulVec, dotProduct, hv']
    rw [← Equiv.sum_comp e (fun z => BK (Cof ω) (ωCof ω) (e x) z * v z)]
    apply Finset.sum_congr rfl
    rintro ⟨⟨a', k'⟩, c'⟩ _
    obtain ⟨⟨a, k⟩, c⟩ := x
    simp only [Matrix.kronecker_apply, DimFreeShadow.blockDiag, Matrix.of_apply, BK_apply, he,
      Equiv.prodAssoc_apply]
    split_ifs <;> simp
  have h2 : (Pk ⊗ₖ Q) *ᵥ v' = 0 := by
    rw [hpk, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
  have h3 : ω' *ᵥ v' = 0 := by
    rw [← hR, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]
  funext z
  have := congrFun h3 (e.symm z)
  rw [Pi.zero_apply] at this ⊢
  rw [← this]
  simp only [Matrix.mulVec, dotProduct, hω', hv', Matrix.submatrix_apply, Equiv.apply_symm_apply]
  exact (Equiv.sum_comp e (fun w => ω z w * v w)).symm

end part17

end W46D

namespace W46E

open ShadowTomography.UpperBound (tensorPow)
open DimFreeShadow

/-! ### Tensor powers -/

section tensor

variable {d : Type} [Fintype d] [DecidableEq d] {T : ℕ}

def tprod (A : Fin T → Matrix d d ℂ) : Matrix (Fin T → d) (Fin T → d) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

theorem tprod_mul (A B : Fin T → Matrix d d ℂ) :
    tprod A * tprod B = tprod (fun i => A i * B i) := by
  ext x z
  simp only [tprod, Matrix.mul_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : d) => A i (x i) b * B i b (z i))]

theorem tprod_conjTranspose (A : Fin T → Matrix d d ℂ) :
    (tprod A)ᴴ = tprod (fun i => (A i)ᴴ) := by
  ext x y
  simp [tprod, Matrix.conjTranspose_apply, star_prod]

theorem tprod_posSemidef (A : Fin T → Matrix d d ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (tprod A).PosSemidef := by
  have hB : ∀ i, ∃ B : Matrix d d ℂ, A i = Bᴴ * B := fun i => by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
    exact ⟨B, hB⟩
  choose B hB using hB
  have : tprod A = (tprod B)ᴴ * tprod B := by
    rw [tprod_conjTranspose, tprod_mul]
    congr 1
    funext i
    exact hB i
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem trace_tprod (A : Fin T → Matrix d d ℂ) : (tprod A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tprod]
  exact (Fintype.prod_sum (fun i (a : d) => A i a a)).symm

theorem tensorPow_eq_tprod (ρ : Matrix d d ℂ) : tensorPow ρ T = tprod (fun _ => ρ) := rfl

theorem tensorPow_psd (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) : (tensorPow ρ T).PosSemidef := by
  rw [tensorPow_eq_tprod]; exact tprod_posSemidef _ (fun _ => hρ)

theorem trace_tensorPow (ρ : Matrix d d ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    (tensorPow ρ T).trace = 1 := by
  rw [tensorPow_eq_tprod, trace_tprod]
  simp [hρ.2]

theorem tensorPow_snoc (ρ : Matrix d d ℂ) (t : ℕ) (q q' : Fin t → d) (c c' : d) :
    tensorPow ρ (t + 1) (Fin.snoc q c) (Fin.snoc q' c') = tensorPow ρ t q q' * ρ c c' := by
  simp only [tensorPow]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

end tensor

/-! ### The analysis state `Ω` and its prefix marginals -/

section omega

variable {X d : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] {k : ℕ}

noncomputable def Om (p : X → ℝ) (ρ : X → Matrix d d ℂ) (W : X → Fin k → ℝ) (n : ℕ) :
    Matrix (Fin k × (Fin n → d)) (Fin k × (Fin n → d)) ℂ :=
  Matrix.of fun u v => if u.1 = v.1 then
    ∑ x, ((p x * W x u.1 : ℝ) : ℂ) * tensorPow (ρ x) n u.2 v.2 else 0

theorem Om_classical (p : X → ℝ) (ρ : X → Matrix d d ℂ) (W : X → Fin k → ℝ) (n : ℕ) :
    ∀ a a' : Fin k, a ≠ a' → ∀ z z' : Fin n → d, Om p ρ W n (a, z) (a', z') = 0 := by
  intro a a' h z z'
  simp [Om, h]

theorem Om_eq_sum (p : X → ℝ) (ρ : X → Matrix d d ℂ) (W : X → Fin k → ℝ) (n : ℕ) :
    Om p ρ W n = ∑ x, ∑ a, ((p x * W x a : ℝ) : ℂ) •
      ((Matrix.of fun (u : Fin k × (Fin n → d)) (z : Fin n → d) =>
          if u.1 = a ∧ u.2 = z then (1 : ℂ) else 0) * tensorPow (ρ x) n *
        (Matrix.of fun (u : Fin k × (Fin n → d)) (z : Fin n → d) =>
          if u.1 = a ∧ u.2 = z then (1 : ℂ) else 0)ᴴ) := by
  ext ⟨b, z⟩ ⟨b', z'⟩
  simp only [Om, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  have e : ∀ (x : X) (a : Fin k), ((Matrix.of fun (u : Fin k × (Fin n → d)) (w : Fin n → d) =>
      if u.1 = a ∧ u.2 = w then (1 : ℂ) else 0) * tensorPow (ρ x) n *
      (Matrix.of fun (u : Fin k × (Fin n → d)) (w : Fin n → d) =>
          if u.1 = a ∧ u.2 = w then (1 : ℂ) else 0)ᴴ) (b, z) (b', z') =
      if b = a ∧ b' = a then tensorPow (ρ x) n z z' else 0 := by
    intro x a
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
    by_cases h1 : b = a <;> by_cases h2 : b' = a
    · subst h1; subst h2
      rw [Finset.sum_eq_single z']
      · rw [Finset.sum_eq_single z]
        · simp
        · intro w _ hw; simp [Ne.symm hw]
        · simp
      · intro w _ hw; simp [Ne.symm hw]
      · simp
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  simp_rw [e]
  by_cases hb : b = b'
  · subst hb
    simp only [if_true]
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  · rw [if_neg hb]
    symm
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (fun h => hb (h.1.trans h.2.symm)), mul_zero]

theorem Om_psd (p : X → ℝ) (hp : ∀ x, 0 < p x) (ρ : X → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (W : X → Fin k → ℝ) (hW0 : ∀ x a, 0 ≤ W x a)
    (n : ℕ) : (Om p ρ W n).PosSemidef := by
  rw [Om_eq_sum]
  refine Matrix.posSemidef_sum _ (fun x _ => Matrix.posSemidef_sum _ (fun a _ => ?_))
  apply Matrix.PosSemidef.smul _ (by
    have : 0 ≤ p x * W x a := mul_nonneg (hp x).le (hW0 x a)
    exact_mod_cast this)
  exact (tensorPow_psd (ρ x) (hρ x).1).mul_mul_conjTranspose_same _

theorem Om_trace (p : X → ℝ) (hsum : ∑ x, p x = 1) (ρ : X → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (W : X → Fin k → ℝ) (hW1 : ∀ x, ∑ a, W x a = 1)
    (n : ℕ) : (Om p ρ W n).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Om, Matrix.of_apply, if_true]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ (a : Fin k), ∑ z : Fin n → d, ∑ x, ((p x * W x a : ℝ) : ℂ) * tensorPow (ρ x) n z z =
      ∑ x, ((p x * W x a : ℝ) : ℂ) := by
    intro a
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.mul_sum]
    have := trace_tensorPow (T := n) (ρ x) (hρ x)
    simp only [Matrix.trace, Matrix.diag] at this
    rw [this, mul_one]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x : X, ∑ a : Fin k, ((p x * W x a : ℝ) : ℂ) = (p x : ℂ) := by
    intro x
    rw [← Complex.ofReal_sum, ← Finset.mul_sum, hW1 x, mul_one]
  simp_rw [h2]
  rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one]

end omega

end W46E

namespace W46E

open ShadowTomography.UpperBound (tensorPow)
open DimFreeShadow

section pm

variable {X d : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] {k : ℕ}

theorem pm_Om (p : X → ℝ) (ρ : X → Matrix d d ℂ) (W : X → Fin k → ℝ)
    (hρ1 : ∀ x, (ρ x).trace = 1) (N : ℕ) :
    ∀ j s (hs : s ≤ N), s + j = N →
      prefixMarginal (Om p ρ W N) s hs = Om p ρ W s := by
  intro j
  induction j with
  | zero =>
    intro s hs hsj
    simp only [add_zero] at hsj
    subst hsj
    exact W46B.pm_top _
  | succ j ih =>
    intro s hs hsj
    have h : s + 1 ≤ N := by omega
    rw [← W46B.marginalAB_Rt _ s h, W46B.Rt_eq, ih (s + 1) h (by omega)]
    ext ⟨a, q⟩ ⟨a', q'⟩
    simp only [QAlgorithms.Papers.Independent.Dependency50.P21.marginalAB, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Equiv.prodCongr_apply, Equiv.coe_refl, id_eq,
      Prod.map_apply, Om, Matrix.of_apply]
    by_cases haa : a = a'
    · subst haa
      simp only [if_true]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum]
      congr 1
      have e : ∀ c : d, tensorPow (ρ x) (s + 1) (W46B.eT (Q := fun _ : Fin N => d) s h (q, c)) (W46B.eT (Q := fun _ : Fin N => d) s h (q', c)) =
          tensorPow (ρ x) s q q' * ρ x c c := by
        intro c
        exact tensorPow_snoc (ρ x) s q q' c c
      simp_rw [e]
      rw [← Finset.mul_sum]
      have := hρ1 x
      simp only [Matrix.trace, Matrix.diag] at this
      rw [this, mul_one]
    · simp [haa]

/-- The `(t+1)`-prefix state with the last register split off. -/
noncomputable def OmT (p : X → ℝ) (ρ : X → Matrix d d ℂ) (W : X → Fin k → ℝ) (t : ℕ) :
    Matrix (Fin k × ((Fin t → d) × d)) (Fin k × ((Fin t → d) × d)) ℂ :=
  Matrix.of fun u v => if u.1 = v.1 then
    ∑ x, ((p x * W x u.1 : ℝ) : ℂ) * tensorPow (ρ x) t u.2.1 v.2.1 * ρ x u.2.2 v.2.2 else 0

theorem Rt_Om (p : X → ℝ) (ρ : X → Matrix d d ℂ) (W : X → Fin k → ℝ)
    (hρ1 : ∀ x, (ρ x).trace = 1) (N t : ℕ) (h : t + 1 ≤ N) :
    W46B.Rt (Om p ρ W N) t h = OmT p ρ W t := by
  rw [W46B.Rt_eq, pm_Om p ρ W hρ1 N (N - (t + 1)) (t + 1) h (by omega)]
  ext ⟨a, q, c⟩ ⟨a', q', c'⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.prodCongr_apply, Equiv.coe_refl, id_eq, Prod.map_apply, Om, OmT, Matrix.of_apply]
  by_cases haa : a = a'
  · subst haa
    simp only [if_true]
    apply Finset.sum_congr rfl
    intro x _
    rw [show tensorPow (ρ x) (t + 1) (W46B.eT (Q := fun _ : Fin N => d) t h (q, c)) (W46B.eT (Q := fun _ : Fin N => d) t h (q', c')) =
      tensorPow (ρ x) t q q' * ρ x c c' from tensorPow_snoc (ρ x) t q q' c c']
    ring
  · simp [haa]

end pm

end W46E

namespace W46E

open ShadowTomography.UpperBound (tensorPow)
open DimFreeShadow
open scoped Kronecker

section omt

variable {X d : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] {k : ℕ}

theorem OmT_density (p : X → ℝ) (hp : ∀ x, 0 < p x) (hsum : ∑ x, p x = 1)
    (ρ : X → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (W : X → Fin k → ℝ)
    (hW0 : ∀ x a, 0 ≤ W x a) (hW1 : ∀ x, ∑ a, W x a = 1) (t : ℕ) :
    WildeQIT.IsDensityOperator (OmT p ρ W t) := by
  have e := Rt_Om p ρ W (fun x => (hρ x).2) (t + 1) t le_rfl
  rw [← e, W46B.Rt_eq, W46B.pm_top]
  refine ⟨(Om_psd p hp ρ hρ W hW0 (t + 1)).submatrix _, ?_⟩
  rw [Matrix.reindex_apply, W46B.trace_submatrix_equiv]
  exact Om_trace p hsum ρ hρ W hW1 (t + 1)

theorem OmT_classical (p : X → ℝ) (ρ : X → Matrix d d ℂ) (W : X → Fin k → ℝ) (t : ℕ) :
    ∀ a a' : Fin k, a ≠ a' → ∀ x x' : (Fin t → d) × d, OmT p ρ W t (a, x) (a', x') = 0 := by
  intro a a' h x x'
  simp [OmT, h]

theorem Cof_OmT (p : X → ℝ) (ρ : X → Matrix d d ℂ) (hρ1 : ∀ x, (ρ x).trace = 1)
    (W : X → Fin k → ℝ) (t : ℕ) :
    W46D.Cof (OmT p ρ W t) = fun a => ∑ x, ((p x * W x a : ℝ) : ℂ) • tensorPow (ρ x) t := by
  funext a
  ext q q'
  simp only [W46D.Cof, OmT, Matrix.of_apply, if_true, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  have := hρ1 x
  simp only [Matrix.trace, Matrix.diag] at this
  rw [this, mul_one]

theorem ωCof_OmT (p : X → ℝ) (ρ : X → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x))
    (W : X → Fin k → ℝ) (hW1 : ∀ x, ∑ a, W x a = 1) (t : ℕ) :
    W46D.ωCof (OmT p ρ W t) = ∑ x, (p x : ℂ) • ρ x := by
  ext c c'
  simp only [W46D.ωCof, OmT, Matrix.of_apply, if_true, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  have h1 : ∀ a : Fin k, ∑ q : Fin t → d, ∑ x, ((p x * W x a : ℝ) : ℂ) * tensorPow (ρ x) t q q *
      ρ x c c' = ∑ x, ((p x * W x a : ℝ) : ℂ) * ρ x c c' := by
    intro a
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    have := trace_tensorPow (T := t) (ρ x) (hρ x)
    simp only [Matrix.trace, Matrix.diag] at this
    calc ∑ q : Fin t → d, ((p x * W x a : ℝ) : ℂ) * tensorPow (ρ x) t q q * ρ x c c'
        = ((p x * W x a : ℝ) : ℂ) * (∑ q : Fin t → d, tensorPow (ρ x) t q q) * ρ x c c' := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = _ := by rw [this, mul_one]
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum, hW1 x, mul_one]

theorem traceLeft_OmT (p : X → ℝ) (ρ : X → Matrix d d ℂ) (W : X → Fin k → ℝ)
    (hW1 : ∀ x, ∑ a, W x a = 1) (t : ℕ) :
    QAlgorithms.traceLeft (OmT p ρ W t) = Matrix.of fun u v =>
      ∑ x, (p x : ℂ) * tensorPow (ρ x) t u.1 v.1 * ρ x u.2 v.2 := by
  ext u v
  simp only [QAlgorithms.traceLeft, OmT, Matrix.of_apply, if_true]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [mul_assoc]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum, hW1 x, mul_one]

end omt

/-! ### Kronecker positivity, the partial trace as a channel -/

section misc

theorem kron_psd {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨M, hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have hL' : A = Lᴴ * L := hL
  have hM' : B = Mᴴ * M := hM
  rw [hL', hM', Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem traceLeft_channel {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    QAlgorithms.IsChannel (QAlgorithms.traceLeft (α := α) (β := β)) := by
  set E : α → Matrix β (α × β) ℂ := fun a => Matrix.of fun b p => if p = (a, b) then 1 else 0
    with hE
  have hK : ∑ a, (E a)ᴴ * E a = 1 := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [hE, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · rcases eq_or_ne ((a', b') : α × β) (a, b) with h | h
        · rw [h]; simp
        · rw [if_neg h, if_neg (Ne.symm h)]; simp
      · intro c _ hc; simp [Ne.symm hc]
      · simp
    · intro c _ hc
      apply Finset.sum_eq_zero
      intro x _
      simp [Ne.symm hc]
    · simp
  have hA : ∀ M : Matrix (α × β) (α × β) ℂ, QAlgorithms.traceLeft M = ∑ a, E a * M * (E a)ᴴ := by
    intro M
    ext b b'
    simp only [QAlgorithms.traceLeft, hE, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single (a, b')]
    · rw [Finset.sum_eq_single (a, b)]
      · simp
      · intro q _ hq; simp [hq]
      · simp
    · intro q _ hq; simp [hq]
    · simp
  refine ⟨Fintype.card α, fun j => E ((Fintype.equivFin α).symm j), ?_, ?_⟩
  · unfold QAlgorithms.IsKrausFamily
    rw [← hK]
    exact Equiv.sum_comp (Fintype.equivFin α).symm (fun a => (E a)ᴴ * E a)
  · intro M
    rw [hA M]
    unfold QAlgorithms.krausApply
    exact (Equiv.sum_comp (Fintype.equivFin α).symm (fun a => E a * M * (E a)ᴴ)).symm

end misc

end W46E

namespace W46E

open ShadowTomography.UpperBound (tensorPow)
open DimFreeShadow
open scoped Kronecker
open QAlgorithms.Papers.Independent.Information100.P56 (entropy)
open QAlgorithms.Papers.Independent.Dependency50.P21 (IsSupported relativeEntropy)

section relent

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem sf_kron2 (g g1 h1 g2 h2 : ℝ → ℂ)
    (hg : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x * y) = g1 x * h1 y + g2 x * h2 y)
    (B : Matrix m m ℂ) (hB : B.PosSemidef) (R : Matrix n n ℂ) (hR : R.PosSemidef) :
    WildeQIT.Recover.spectralFun g (B ⊗ₖ R) =
      WildeQIT.Recover.spectralFun g1 B ⊗ₖ WildeQIT.Recover.spectralFun h1 R +
        WildeQIT.Recover.spectralFun g2 B ⊗ₖ WildeQIT.Recover.spectralFun h2 R := by
  set U : Matrix m m ℂ := (hB.1.eigenvectorUnitary : Matrix m m ℂ) with hU
  set V : Matrix n n ℂ := (hR.1.eigenvectorUnitary : Matrix n n ℂ) with hV
  set d : m × n → ℝ := fun p => hB.1.eigenvalues p.1 * hR.1.eigenvalues p.2 with hd
  have hW : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, W46D.unitary_cT_mul B hB.1,
      W46D.unitary_cT_mul R hR.1, Matrix.one_kronecker_one]
  have hdiag : Matrix.diagonal (fun p : m × n => ((d p : ℝ) : ℂ)) =
      Matrix.diagonal (fun k => ((hB.1.eigenvalues k : ℝ) : ℂ)) ⊗ₖ
        Matrix.diagonal (fun c => ((hR.1.eigenvalues c : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_kronecker_diagonal]; congr 1; funext p; simp [hd]
  have hK : B ⊗ₖ R = (U ⊗ₖ V) * Matrix.diagonal (fun p => ((d p : ℝ) : ℂ)) * (U ⊗ₖ V)ᴴ := by
    rw [hdiag, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← W46D.herm_eq_spec B hB.1, ← W46D.herm_eq_spec R hR.1]
  have hherm : (B ⊗ₖ R).IsHermitian := W46D.kron_herm B hB.1 R hR.1
  rw [W46D.sf_unique g (B ⊗ₖ R) hherm (U ⊗ₖ V) hW d hK]
  have hgd : Matrix.diagonal (fun p : m × n => g (d p)) =
      Matrix.diagonal (fun k => g1 (hB.1.eigenvalues k)) ⊗ₖ
          Matrix.diagonal (fun c => h1 (hR.1.eigenvalues c)) +
        Matrix.diagonal (fun k => g2 (hB.1.eigenvalues k)) ⊗ₖ
          Matrix.diagonal (fun c => h2 (hR.1.eigenvalues c)) := by
    rw [Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal,
      Matrix.diagonal_add]
    congr 1; funext p
    exact hg _ _ (hB.eigenvalues_nonneg _) (hR.eigenvalues_nonneg _)
  rw [hgd, Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  unfold WildeQIT.Recover.spectralFun
  rw [dif_pos hB.1, dif_pos hR.1, dif_pos hB.1, dif_pos hR.1]

noncomputable def ind (x : ℝ) : ℂ := if x = 0 then 0 else 1

theorem log_split : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    ((Real.log (x * y) : ℝ) : ℂ) = (Real.log x : ℂ) * ind y + ind x * (Real.log y : ℂ) := by
  intro x y _ _
  unfold ind
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [if_neg hx, if_neg hy, Real.log_mul hx hy]
  push_cast
  ring

theorem trace_kron_one (Z : Matrix (m × n) (m × n) ℂ) (G : Matrix m m ℂ) :
    (Z * (G ⊗ₖ (1 : Matrix n n ℂ))).trace = (QAlgorithms.traceRight Z * G).trace := by
  have lhs : (Z * (G ⊗ₖ (1 : Matrix n n ℂ))).trace =
      ∑ x, ∑ x1, ∑ y, Z (x, y) (x1, y) * G x1 x := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kronecker_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x1 _
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have rhs : (QAlgorithms.traceRight Z * G).trace = ∑ x, ∑ x1, ∑ y, Z (x, y) (x1, y) * G x1 x := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, QAlgorithms.traceRight,
      Matrix.of_apply, Finset.sum_mul]
  rw [lhs, rhs]

theorem trace_one_kron (Z : Matrix (m × n) (m × n) ℂ) (H : Matrix n n ℂ) :
    (Z * ((1 : Matrix m m ℂ) ⊗ₖ H)).trace = (QAlgorithms.traceLeft Z * H).trace := by
  have lhs : (Z * ((1 : Matrix m m ℂ) ⊗ₖ H)).trace =
      ∑ x, ∑ y, ∑ y1, Z (x, y) (x, y1) * H y1 y := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kronecker_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro y1 _
      simp [hb]
    · simp
  have rhs : (QAlgorithms.traceLeft Z * H).trace = ∑ y, ∑ y1, ∑ x, Z (x, y) (x, y1) * H y1 y := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, QAlgorithms.traceLeft,
      Matrix.of_apply, Finset.sum_mul]
  rw [lhs, rhs, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.sum_comm]

theorem cfc_xlogx_mul (X : Matrix m m ℂ) (hX : X.IsHermitian) :
    cfc (fun x : ℝ => x * Real.log x) X = X * cfc Real.log X := by
  have h := W46C.spectralFun_mul (fun x : ℝ => (x : ℂ)) (fun x => (Real.log x : ℂ)) X hX
  rw [W46C.spectralFun_id X hX, ← W46C.cfc_eq_spectralFun Real.log X hX] at h
  rw [h, W46C.cfc_eq_spectralFun _ X hX]
  congr 1
  funext x
  push_cast
  ring

theorem entropy_eq_trace (X : Matrix m m ℂ) (hX : X.IsHermitian) :
    entropy X = -(X * cfc Real.log X).trace.re := by
  unfold entropy
  rw [cfc_xlogx_mul X hX]

end relent

end W46E

namespace W46E

open ShadowTomography.UpperBound (tensorPow)
open DimFreeShadow
open scoped Kronecker
open QAlgorithms.Papers.Independent.Information100.P56 (entropy)
open QAlgorithms.Papers.Independent.Dependency50.P21 (IsSupported relativeEntropy)

section relent2

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem cfc_log_eq_sf (X : Matrix m m ℂ) (hX : X.IsHermitian) :
    cfc Real.log X = WildeQIT.Recover.spectralFun (fun x => (Real.log x : ℂ)) X :=
  W46C.cfc_eq_spectralFun _ X hX

theorem relEnt_product (Z : Matrix (m × n) (m × n) ℂ) (hZ : WildeQIT.IsDensityOperator Z) :
    IsSupported Z (QAlgorithms.traceRight Z ⊗ₖ QAlgorithms.traceLeft Z) ∧
    relativeEntropy Z (QAlgorithms.traceRight Z ⊗ₖ QAlgorithms.traceLeft Z) =
      ((entropy (QAlgorithms.traceRight Z) + entropy (QAlgorithms.traceLeft Z) - entropy Z : ℝ) :
        EReal) := by
  set B := QAlgorithms.traceRight Z with hBdef
  set R := QAlgorithms.traceLeft Z with hRdef
  have hB : B.PosSemidef := W46D.traceRight_psd Z hZ.1
  have hR : R.PosSemidef := W46D.traceLeft_psd Z hZ.1
  set P := WildeQIT.Recover.supportProj B with hP
  set Q := WildeQIT.Recover.supportProj R with hQ
  have h38 : (P ⊗ₖ Q) * Z = Z :=
    (DimFreeShadow.lemma_b_1 (U := m) (V := n) (n := Unit) (m := Unit)).1 Z hZ
  have hPh : Pᴴ = P := (W46C.supportProj_herm _ hB.1).eq
  have hQh : Qᴴ = Q := (W46C.supportProj_herm _ hR.1).eq
  have hPP : P * P = P := W46C.supportProj_idem _ hB.1
  have hQQ : Q * Q = Q := W46C.supportProj_idem _ hR.1
  have hZR : Z * (P ⊗ₖ Q) = Z := by
    have := congrArg Matrix.conjTranspose h38
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hPh, hQh, hZ.1.1.eq] at this
    exact this
  have hsupp : IsSupported Z (B ⊗ₖ R) := by
    have hpk : P ⊗ₖ Q = (WildeQIT.Recover.supportPow B (-1) ⊗ₖ WildeQIT.Recover.supportPow R (-1)) *
        (B ⊗ₖ R) := by
      rw [← Matrix.mul_kronecker_mul, W46D.pinv _ hB, W46D.pinv _ hR]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    have h2 : (P ⊗ₖ Q) *ᵥ v = 0 := by
      rw [hpk, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    rw [← hZR, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]
  refine ⟨hsupp, ?_⟩
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.relativeEntropy
  rw [if_pos hsupp]
  congr 1
  have hBR : (B ⊗ₖ R).PosSemidef := kron_psd B R hB hR
  rw [cfc_log_eq_sf _ hBR.1, sf_kron2 _ _ _ _ _ log_split B hB R hR]
  rw [show (WildeQIT.Recover.spectralFun ind R) = Q from rfl,
    show (WildeQIT.Recover.spectralFun ind B) = P from rfl,
    ← cfc_log_eq_sf B hB.1, ← cfc_log_eq_sf R hR.1]
  have hQZ : ((1 : Matrix m m ℂ) ⊗ₖ Q) * Z = Z := by
    calc ((1 : Matrix m m ℂ) ⊗ₖ Q) * Z = ((1 : Matrix m m ℂ) ⊗ₖ Q) * ((P ⊗ₖ Q) * Z) := by rw [h38]
      _ = (P ⊗ₖ Q) * Z := by rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hQQ]
      _ = Z := h38
  have hZP : Z * (P ⊗ₖ (1 : Matrix n n ℂ)) = Z := by
    calc Z * (P ⊗ₖ (1 : Matrix n n ℂ)) = (Z * (P ⊗ₖ Q)) * (P ⊗ₖ (1 : Matrix n n ℂ)) := by rw [hZR]
      _ = Z * (P ⊗ₖ Q) := by rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPP, Matrix.mul_one]
      _ = Z := hZR
  have t1 : (Z * (cfc Real.log B ⊗ₖ Q)).trace = (B * cfc Real.log B).trace := by
    rw [show cfc Real.log B ⊗ₖ Q = (cfc Real.log B ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ Q) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQZ, trace_kron_one]
  have t2 : (Z * (P ⊗ₖ cfc Real.log R)).trace = (R * cfc Real.log R).trace := by
    rw [show P ⊗ₖ cfc Real.log R = (P ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ cfc Real.log R) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]]
    rw [← Matrix.mul_assoc, hZP, trace_one_kron]
  rw [Matrix.trace_sub, Matrix.mul_add, Matrix.trace_add, t1, t2, Complex.sub_re, Complex.add_re,
    entropy_eq_trace B hB.1, entropy_eq_trace R hR.1]
  unfold entropy
  ring

theorem sf_submatrix (f : ℝ → ℂ) (e : m ≃ n) (M : Matrix n n ℂ) (hM : M.IsHermitian) :
    WildeQIT.Recover.spectralFun f (M.submatrix e e) =
      (WildeQIT.Recover.spectralFun f M).submatrix e e := by
  set U : Matrix n n ℂ := (hM.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : Uᴴ * U = 1 := W46D.unitary_cT_mul M hM
  have hW : (U.submatrix e e)ᴴ * U.submatrix e e = 1 := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e, hUU,
      Matrix.submatrix_one_equiv]
  have hMd : M.submatrix e e = U.submatrix e e *
      Matrix.diagonal (fun i => ((hM.eigenvalues (e i) : ℝ) : ℂ)) * (U.submatrix e e)ᴴ := by
    calc M.submatrix e e = (U * Matrix.diagonal (fun i => ((hM.eigenvalues i : ℝ) : ℂ)) *
          Uᴴ).submatrix e e := by rw [← W46D.herm_eq_spec M hM]
      _ = U.submatrix e e * (Matrix.diagonal (fun i => ((hM.eigenvalues i : ℝ) : ℂ))).submatrix e e *
          Uᴴ.submatrix e e := by
          rw [Matrix.submatrix_mul_equiv _ _ _ e, Matrix.submatrix_mul_equiv _ _ _ e]
      _ = _ := by rw [Matrix.submatrix_diagonal_equiv, Matrix.conjTranspose_submatrix]; rfl
  rw [W46D.sf_unique f _ (hM.submatrix e) _ hW (fun i => hM.eigenvalues (e i)) hMd]
  unfold WildeQIT.Recover.spectralFun
  rw [dif_pos hM]
  calc U.submatrix e e * Matrix.diagonal (fun i => f (hM.eigenvalues (e i))) * (U.submatrix e e)ᴴ
      = U.submatrix e e * (Matrix.diagonal (fun i => f (hM.eigenvalues i))).submatrix e e *
          Uᴴ.submatrix e e := by
        rw [Matrix.submatrix_diagonal_equiv, Matrix.conjTranspose_submatrix]; rfl
    _ = _ := by rw [Matrix.submatrix_mul_equiv _ _ _ e, Matrix.submatrix_mul_equiv _ _ _ e]

theorem mulVec_submatrix (M : Matrix n n ℂ) (e : m ≃ n) (v : m → ℂ) :
    (M.submatrix e e) *ᵥ v = (M *ᵥ (v ∘ e.symm)) ∘ e := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  rw [← Equiv.sum_comp e (fun k => M (e i) k * v (e.symm k))]
  simp

theorem supp_submatrix (e : m ≃ n) (ρ σ : Matrix n n ℂ) :
    IsSupported (ρ.submatrix e e) (σ.submatrix e e) ↔ IsSupported ρ σ := by
  constructor
  · intro h v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    have h1 : (σ.submatrix e e) *ᵥ (v ∘ e) = 0 := by
      rw [mulVec_submatrix]
      have : (v ∘ e) ∘ e.symm = v := by funext z; simp
      rw [this, hv]; rfl
    have h2 := h (show v ∘ e ∈ LinearMap.ker (σ.submatrix e e).mulVecLin by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact h1)
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_submatrix] at h2
    have : (v ∘ e) ∘ e.symm = v := by funext z; simp
    rw [this] at h2
    funext z
    have := congrFun h2 (e.symm z)
    simpa using this
  · intro h v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_submatrix] at hv ⊢
    have h1 : σ *ᵥ (v ∘ e.symm) = 0 := by
      funext z
      have := congrFun hv (e.symm z)
      simpa using this
    have h2 := h (show v ∘ e.symm ∈ LinearMap.ker σ.mulVecLin by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact h1)
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h2
    rw [h2]; rfl

theorem relEnt_submatrix (e : m ≃ n) (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) :
    relativeEntropy (ρ.submatrix e e) (σ.submatrix e e) = relativeEntropy ρ σ := by
  have hS := supp_submatrix e ρ σ
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.relativeEntropy
  by_cases h : IsSupported ρ σ
  · rw [if_pos (hS.mpr h), if_pos h]
    congr 1
    rw [W46C.cfc_eq_spectralFun _ _ (hρ.submatrix e), W46C.cfc_eq_spectralFun _ _ (hσ.submatrix e),
      sf_submatrix _ e ρ hρ, sf_submatrix _ e σ hσ, ← W46C.cfc_eq_spectralFun _ _ hρ,
      ← W46C.cfc_eq_spectralFun _ _ hσ, Matrix.submatrix_mul_equiv, Matrix.trace_sub,
      W46B.trace_submatrix_equiv, W46B.trace_submatrix_equiv, ← Matrix.trace_sub]
  · rw [if_neg (fun h' => h (hS.mp h')), if_neg h]

end relent2

end W46E

namespace W46E

open ShadowTomography.UpperBound (tensorPow)
open DimFreeShadow
open scoped Kronecker
open QAlgorithms.Papers.Independent.Information100.P56 (entropy)
open QAlgorithms.Papers.Independent.Dependency50.P21 (IsSupported relativeEntropy marginalAB)

section relent3

variable {A κ γ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ] [Fintype γ]
  [DecidableEq γ]

theorem Cof_psd (ω : Matrix (A × (κ × γ)) (A × (κ × γ)) ℂ) (hω : ω.PosSemidef) (a : A) :
    (W46D.Cof ω a).PosSemidef := by
  have e : W46D.Cof ω a = QAlgorithms.traceRight (ω.submatrix (fun x : κ × γ => (a, x))
      (fun x : κ × γ => (a, x))) := by
    ext k k'; rfl
  rw [e]
  exact W46D.traceRight_psd _ (hω.submatrix _)

theorem relEnt_classical (ω : Matrix (A × (κ × γ)) (A × (κ × γ)) ℂ)
    (hω : WildeQIT.IsDensityOperator ω)
    (hcl : ∀ a a' : A, a ≠ a' → ∀ x x' : κ × γ, ω (a, x) (a', x') = 0) :
    relativeEntropy ω (W46D.BK (W46D.Cof ω) (W46D.ωCof ω)) -
      relativeEntropy (QAlgorithms.traceLeft ω)
        (QAlgorithms.traceLeft (α := A) (β := κ × γ) (W46D.BK (W46D.Cof ω) (W46D.ωCof ω))) =
      ((entropy (marginalAB ω) + entropy (QAlgorithms.traceLeft ω) -
        entropy (QAlgorithms.traceRight (QAlgorithms.traceLeft ω)) - entropy ω : ℝ) : EReal) := by
  set e := Equiv.prodAssoc A κ γ with he
  set ω' : Matrix ((A × κ) × γ) ((A × κ) × γ) ℂ := ω.submatrix e e with hω'
  have hω'd : WildeQIT.IsDensityOperator ω' := by
    refine ⟨hω.1.submatrix e, ?_⟩
    rw [hω', W46B.trace_submatrix_equiv]; exact hω.2
  have hTR : QAlgorithms.traceRight ω' = DimFreeShadow.blockDiag (W46D.Cof ω) := by
    ext ⟨a, k⟩ ⟨a', k'⟩
    simp only [QAlgorithms.traceRight, DimFreeShadow.blockDiag, W46D.Cof, Matrix.of_apply, hω',
      Matrix.submatrix_apply, he, Equiv.prodAssoc_apply]
    by_cases h : a = a'
    · subst h; simp
    · rw [if_neg h]
      exact Finset.sum_eq_zero (fun c _ => hcl a a' h _ _)
  have hTL : QAlgorithms.traceLeft ω' = W46D.ωCof ω := by
    ext c c'
    simp only [QAlgorithms.traceLeft, W46D.ωCof, Matrix.of_apply, hω', Matrix.submatrix_apply, he,
      Equiv.prodAssoc_apply]
    rw [Fintype.sum_prod_type]
  have hmAB : QAlgorithms.traceRight ω' = marginalAB ω := by
    ext ⟨a, k⟩ ⟨a', k'⟩
    rfl
  have hC : ∀ a, (W46D.Cof ω a).PosSemidef := Cof_psd ω hω.1
  have hR : (W46D.ωCof ω).PosSemidef := by rw [← hTL]; exact W46D.traceLeft_psd _ hω'd.1
  have hτh : (W46D.BK (W46D.Cof ω) (W46D.ωCof ω)).IsHermitian :=
    W46D.BK_herm _ (fun a => (hC a).1) _ hR.1
  have hτ' : (W46D.BK (W46D.Cof ω) (W46D.ωCof ω)).submatrix e e =
      QAlgorithms.traceRight ω' ⊗ₖ QAlgorithms.traceLeft ω' := by
    rw [hTR, hTL]
    ext ⟨⟨a, k⟩, c⟩ ⟨⟨a', k'⟩, c'⟩
    simp only [Matrix.submatrix_apply, he, Equiv.prodAssoc_apply, W46D.BK_apply,
      Matrix.kronecker_apply, DimFreeShadow.blockDiag, Matrix.of_apply]
    split_ifs <;> simp
  have h1 : relativeEntropy ω (W46D.BK (W46D.Cof ω) (W46D.ωCof ω)) =
      ((entropy (marginalAB ω) + entropy (W46D.ωCof ω) - entropy ω : ℝ) : EReal) := by
    rw [← relEnt_submatrix e ω _ hω.1.1 hτh, ← hω', hτ', (relEnt_product ω' hω'd).2, hmAB, hTL,
      hω', show ω.submatrix e e = Matrix.reindex e.symm e.symm ω by
        rw [Matrix.reindex_apply, Equiv.symm_symm], W46B.entropy_reindex e.symm ω hω.1.1]
  set Y := QAlgorithms.traceLeft (α := A) (β := κ × γ) ω with hY
  have hYd : WildeQIT.IsDensityOperator Y := W46D.traceLeft_density ω hω
  have hTRY : QAlgorithms.traceRight Y = ∑ a, W46D.Cof ω a := by
    ext k k'
    simp only [QAlgorithms.traceRight, QAlgorithms.traceLeft, hY, Matrix.of_apply,
      Matrix.sum_apply, W46D.Cof]
    rw [Finset.sum_comm]
  have hTLY : QAlgorithms.traceLeft Y = W46D.ωCof ω := by
    ext c c'
    simp only [QAlgorithms.traceLeft, hY, Matrix.of_apply, W46D.ωCof]
    rw [Finset.sum_comm]
  have h2 : relativeEntropy Y (QAlgorithms.traceLeft (α := A) (β := κ × γ)
      (W46D.BK (W46D.Cof ω) (W46D.ωCof ω))) =
      ((entropy (QAlgorithms.traceRight Y) + entropy (W46D.ωCof ω) - entropy Y : ℝ) : EReal) := by
    rw [W46D.traceLeft_BK, ← hTRY, ← hTLY, (relEnt_product Y hYd).2]
  rw [h1, h2, ← EReal.coe_sub]
  congr 1
  ring

theorem cmi_eq {N : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (Ω : Matrix (A × (Fin N → d)) (A × (Fin N → d)) ℂ) (hΩ : Ω.PosSemidef) (hΩ1 : Ω.trace = 1)
    (t : ℕ) (ht : t < N) :
    prefixCondMI Ω ⟨t, ht⟩ =
      entropy (marginalAB (W46B.Rt Ω t ht)) + entropy (QAlgorithms.traceLeft (W46B.Rt Ω t ht)) -
        entropy (QAlgorithms.traceRight (QAlgorithms.traceLeft (W46B.Rt Ω t ht))) -
        entropy (W46B.Rt Ω t ht) := by
  have hpm := W46B.pm_density Ω hΩ hΩ1 (N - (t + 1)) (t + 1) (by omega)
  have hpmh : (prefixMarginal Ω (t + 1) ht).IsHermitian := hpm.1.1
  unfold prefixCondMI
  simp only
  rw [W46B.marginalAB_Rt, W46B.trtl_Rt, W46B.tl_Rt,
    W46B.entropy_reindex _ _ (W46B.traceLeft_herm _ hpmh), W46B.Rt_eq,
    W46B.entropy_reindex _ _ hpmh]

end relent3

end W46E

namespace W46E

open ShadowTomography.UpperBound (tensorPow)
open DimFreeShadow
open scoped Kronecker

section eff

variable {d : Type} [Fintype d] [DecidableEq d] {k t : ℕ}

/-- Operators `Σ_a |a⟩⟨a| ⊗ 1 ⊗ F_a`. -/
noncomputable def blkE (F : Fin k → Matrix d d ℂ) :
    Matrix (Fin k × ((Fin t → d) × d)) (Fin k × ((Fin t → d) × d)) ℂ :=
  Matrix.of fun u v => if u.1 = v.1 ∧ u.2.1 = v.2.1 then F u.1 u.2.2 v.2.2 else 0

noncomputable def Vaq (a : Fin k) (q : Fin t → d) : Matrix (Fin k × ((Fin t → d) × d)) d ℂ :=
  Matrix.of fun u c => if u.1 = a ∧ u.2.1 = q ∧ u.2.2 = c then 1 else 0

theorem blkE_eq (F : Fin k → Matrix d d ℂ) :
    (blkE F : Matrix (Fin k × ((Fin t → d) × d)) _ ℂ) =
      ∑ a, ∑ q : Fin t → d, Vaq a q * F a * (Vaq a q)ᴴ := by
  ext ⟨b, r, c⟩ ⟨b', r', c'⟩
  simp only [blkE, Matrix.of_apply, Matrix.sum_apply]
  have e1 : ∀ (a : Fin k) (q : Fin t → d), (Vaq a q * F a * (Vaq a q)ᴴ) (b, r, c) (b', r', c') =
      if (b = a ∧ r = q) ∧ (b' = a ∧ r' = q) then F a c c' else 0 := by
    intro a q
    simp only [Vaq, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
    by_cases h1 : b = a ∧ r = q <;> by_cases h2 : b' = a ∧ r' = q
    · obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      rw [Finset.sum_eq_single c']
      · rw [Finset.sum_eq_single c]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · simp
      · intro x _ hx; simp [Ne.symm hx]
      · simp
    · rw [if_neg (fun h => h2 h.2)]
      apply Finset.sum_eq_zero; intro x _
      have : ¬ (b' = a ∧ r' = q ∧ c' = x) := fun h => h2 ⟨h.1, h.2.1⟩
      simp [this]
    · rw [if_neg (fun h => h1 h.1)]
      apply Finset.sum_eq_zero; intro x _
      rw [Finset.sum_eq_zero]
      · simp
      intro y _
      have : ¬ (b = a ∧ r = q ∧ c = y) := fun h => h1 ⟨h.1, h.2.1⟩
      simp [this]
    · rw [if_neg (fun h => h1 h.1)]
      apply Finset.sum_eq_zero; intro x _
      have : ¬ (b' = a ∧ r' = q ∧ c' = x) := fun h => h2 ⟨h.1, h.2.1⟩
      simp [this]
  simp_rw [e1]
  by_cases h : b = b' ∧ r = r'
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single r]
      · simp
      · intro q _ hq; simp [Ne.symm hq]
      · simp
    · intro a _ ha
      apply Finset.sum_eq_zero; intro q _
      simp [Ne.symm ha]
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro q _
    rw [if_neg]
    rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact h ⟨h1.trans h3.symm, h2.trans h4.symm⟩

theorem blkE_one : (blkE (fun _ : Fin k => (1 : Matrix d d ℂ)) :
    Matrix (Fin k × ((Fin t → d) × d)) _ ℂ) = 1 := by
  ext ⟨b, r, c⟩ ⟨b', r', c'⟩
  simp only [blkE, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : b = b' <;> by_cases h2 : r = r' <;> by_cases h3 : c = c' <;> simp [h1, h2, h3]

theorem blkE_sub (F G : Fin k → Matrix d d ℂ) :
    (blkE (fun a => F a - G a) : Matrix (Fin k × ((Fin t → d) × d)) _ ℂ) = blkE F - blkE G := by
  ext u v
  simp only [blkE, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> simp

theorem blkE_effect (Aeff : Fin k → Matrix d d ℂ) (hA : ∀ a, QAlgorithms.IsEffect (Aeff a)) :
    QAlgorithms.IsEffect (blkE Aeff : Matrix (Fin k × ((Fin t → d) × d)) _ ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [blkE_eq]
    exact Matrix.posSemidef_sum _ (fun a _ => Matrix.posSemidef_sum _
      (fun q _ => (hA a).1.mul_mul_conjTranspose_same _))
  · rw [← blkE_one, ← blkE_sub, blkE_eq]
    exact Matrix.posSemidef_sum _ (fun a _ => Matrix.posSemidef_sum _
      (fun q _ => (hA a).2.mul_mul_conjTranspose_same _))

end eff

end W46E

namespace W46E

open ShadowTomography.UpperBound (tensorPow)
open DimFreeShadow
open scoped Kronecker

section traces

variable {d : Type} [Fintype d] [DecidableEq d] {k t : ℕ}

/-- Block `a` of an operator on `J Q^t C`, with `Q^t` traced out. -/
noncomputable def Mq (a : Fin k) (M : Matrix (Fin k × ((Fin t → d) × d)) (Fin k × ((Fin t → d) × d)) ℂ) :
    Matrix d d ℂ :=
  Matrix.of fun c c' => ∑ q : Fin t → d, M (a, (q, c)) (a, (q, c'))

theorem Vaq_sandwich (a : Fin k) (q : Fin t → d)
    (M : Matrix (Fin k × ((Fin t → d) × d)) (Fin k × ((Fin t → d) × d)) ℂ) :
    (Vaq a q)ᴴ * M * Vaq a q = Matrix.of fun c c' => M (a, (q, c)) (a, (q, c')) := by
  ext c c'
  simp only [Vaq, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (a, (q, c'))]
  · rw [Finset.sum_eq_single (a, (q, c))]
    · simp
    · intro u _ hu
      have : ¬ (u.1 = a ∧ u.2.1 = q ∧ u.2.2 = c) := by
        rintro ⟨h1, h2, h3⟩; exact hu (by ext <;> simp [h1, h2, h3])
      simp [this]
    · simp
  · intro u _ hu
    have : ¬ (u.1 = a ∧ u.2.1 = q ∧ u.2.2 = c') := by
      rintro ⟨h1, h2, h3⟩; exact hu (by ext <;> simp [h1, h2, h3])
    simp [this]
  · simp

theorem trace_blkE (F : Fin k → Matrix d d ℂ)
    (M : Matrix (Fin k × ((Fin t → d) × d)) (Fin k × ((Fin t → d) × d)) ℂ) :
    (blkE F * M).trace = ∑ a, (F a * Mq a M).trace := by
  rw [blkE_eq, Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_mul, Matrix.trace_sum]
  have e : ∀ q : Fin t → d, (Vaq a q * F a * (Vaq a q)ᴴ * M).trace =
      (F a * Matrix.of fun c c' => M (a, (q, c)) (a, (q, c'))).trace := by
    intro q
    rw [← Vaq_sandwich, show Vaq a q * F a * (Vaq a q)ᴴ * M =
      Vaq a q * (F a * (Vaq a q)ᴴ * M) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp_rw [e]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum]
  congr 2
  ext c c'
  simp [Mq, Matrix.sum_apply]

end traces

section traces2

variable {X d : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] {k : ℕ}

theorem Mq_OmT (p : X → ℝ) (ρ : X → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x))
    (W : X → Fin k → ℝ) (t : ℕ) (a : Fin k) :
    Mq a (OmT p ρ W t) = ∑ x, ((p x * W x a : ℝ) : ℂ) • ρ x := by
  ext c c'
  simp only [Mq, OmT, Matrix.of_apply, if_true, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have := trace_tensorPow (T := t) (ρ x) (hρ x)
  simp only [Matrix.trace, Matrix.diag] at this
  calc ∑ q : Fin t → d, ((p x * W x a : ℝ) : ℂ) * tensorPow (ρ x) t q q * ρ x c c'
      = ((p x * W x a : ℝ) : ℂ) * (∑ q : Fin t → d, tensorPow (ρ x) t q q) * ρ x c c' := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by rw [this, mul_one]

theorem trace_blkE_OmT (p : X → ℝ) (ρ : X → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (W : X → Fin k → ℝ) (t : ℕ)
    (Aeff : Fin k → Matrix d d ℂ) :
    (blkE Aeff * OmT p ρ W t).trace =
      ∑ x, ∑ a, ((p x * W x a : ℝ) : ℂ) * (Aeff a * ρ x).trace := by
  rw [trace_blkE, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Mq_OmT p ρ hρ W t a, Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end traces2

end W46E

namespace W46E

open ShadowTomography.UpperBound (tensorPow)
open DimFreeShadow
open scoped Kronecker

section tilde

variable {X d : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] {k : ℕ}

theorem block_traceLeft_OmT (p : X → ℝ) (ρ : X → Matrix d d ℂ) (W : X → Fin k → ℝ)
    (hW1 : ∀ x, ∑ a, W x a = 1) (t : ℕ) (c c' : d) :
    (Matrix.of fun i j => QAlgorithms.traceLeft (OmT p ρ W t) (i, c) (j, c')) =
      ∑ x, ((p x : ℂ) * ρ x c c') • tensorPow (ρ x) t := by
  rw [traceLeft_OmT p ρ W hW1 t]
  ext i j
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem trace_blkE_tilde (p : X → ℝ) (hp : ∀ x, 0 < p x) (hsum : ∑ x, p x = 1)
    (ρ : X → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (W : X → Fin k → ℝ)
    (hW0 : ∀ x a, 0 ≤ W x a) (hW1 : ∀ x, ∑ a, W x a = 1) (t : ℕ)
    (Aeff : Fin k → Matrix d d ℂ) :
    (blkE Aeff * Matrix.reindex (Equiv.prodAssoc (Fin k) (Fin t → d) d)
        (Equiv.prodAssoc (Fin k) (Fin t → d) d)
        (tensorIdRight (γ := d)
          (labelCompletion (fun a => ∑ x, ((p x * W x a : ℝ) : ℂ) • tensorPow (ρ x) t))
          (QAlgorithms.traceLeft (OmT p ρ W t)))).trace =
      ∑ x, ∑ y, ∑ a, ((p x : ℂ) * (W y a : ℂ) *
        (recoveryEffect p ρ t y * tensorPow (ρ x) t).trace) * (Aeff a * ρ x).trace := by
  have h20 := (DimFreeShadow.eq_20 p ρ hp hsum hρ k W hW0 hW1 t).2.2
  rw [trace_blkE]
  have hMq : ∀ a, Mq a (Matrix.reindex (Equiv.prodAssoc (Fin k) (Fin t → d) d)
        (Equiv.prodAssoc (Fin k) (Fin t → d) d)
        (tensorIdRight (γ := d)
          (labelCompletion (fun a => ∑ x, ((p x * W x a : ℝ) : ℂ) • tensorPow (ρ x) t))
          (QAlgorithms.traceLeft (OmT p ρ W t)))) =
      ∑ x, ∑ y, ((p x : ℂ) * (W y a : ℂ) * (recoveryEffect p ρ t y * tensorPow (ρ x) t).trace) •
        ρ x := by
    intro a
    ext c c'
    simp only [Mq, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
      tensorIdRight, Matrix.of_apply]
    rw [h20 a, block_traceLeft_OmT p ρ W hW1 t c c']
    rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro x _
    rw [Matrix.mul_smul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum, Matrix.sum_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [hMq]
  have e : ∀ a, (Aeff a * ∑ x, ∑ y, ((p x : ℂ) * (W y a : ℂ) *
      (recoveryEffect p ρ t y * tensorPow (ρ x) t).trace) • ρ x).trace =
      ∑ x, ∑ y, ((p x : ℂ) * (W y a : ℂ) *
        (recoveryEffect p ρ t y * tensorPow (ρ x) t).trace) * (Aeff a * ρ x).trace := by
    intro a
    rw [Matrix.mul_sum, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Matrix.mul_sum, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  simp_rw [e]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]

end tilde

end W46E

namespace W46E

open ShadowTomography.UpperBound (tensorPow)
open DimFreeShadow
open scoped Kronecker
open QAlgorithms.Papers.Independent.Information100.P56 (entropy)
open QAlgorithms.Papers.Independent.Dependency50.P21 (IsSupported relativeEntropy marginalAB
  fidelityPenalty recovery)

section tau

variable {A κ γ : Type} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ] [Fintype γ]
  [DecidableEq γ]

theorem supportProj_kron (B : Matrix κ κ ℂ) (hB : B.PosSemidef) (R : Matrix γ γ ℂ)
    (hR : R.PosSemidef) :
    WildeQIT.Recover.supportProj (B ⊗ₖ R) =
      WildeQIT.Recover.supportProj B ⊗ₖ WildeQIT.Recover.supportProj R := by
  unfold WildeQIT.Recover.supportProj
  apply W46D.sf_kron _ _ B hB R hR
  intro x y _ _
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  simp [hx, hy, mul_ne_zero hx hy]

theorem tau_density (ω : Matrix (A × (κ × γ)) (A × (κ × γ)) ℂ)
    (hω : WildeQIT.IsDensityOperator ω)
    (hcl : ∀ a a' : A, a ≠ a' → ∀ x x' : κ × γ, ω (a, x) (a', x') = 0) :
    WildeQIT.IsDensityOperator (W46D.BK (W46D.Cof ω) (W46D.ωCof ω)) := by
  obtain ⟨-, hσ, hσ1⟩ := W46D.part1 ω hω hcl
  set e := Equiv.prodAssoc A κ γ with he
  set ω' : Matrix ((A × κ) × γ) ((A × κ) × γ) ℂ := ω.submatrix e e with hω'
  have hω'd : WildeQIT.IsDensityOperator ω' := by
    refine ⟨hω.1.submatrix e, ?_⟩
    rw [hω', W46B.trace_submatrix_equiv]; exact hω.2
  have hTL : QAlgorithms.traceLeft ω' = W46D.ωCof ω := by
    ext c c'
    simp only [QAlgorithms.traceLeft, W46D.ωCof, Matrix.of_apply, hω', Matrix.submatrix_apply, he,
      Equiv.prodAssoc_apply]
    rw [Fintype.sum_prod_type]
  have hR : (W46D.ωCof ω).PosSemidef := by rw [← hTL]; exact W46D.traceLeft_psd _ hω'd.1
  have hR1 : (W46D.ωCof ω).trace = 1 := by rw [← hTL, W46D.traceLeft_trace]; exact hω'd.2
  have hK : W46D.BK (W46D.Cof ω) (W46D.ωCof ω) =
      (DimFreeShadow.blockDiag (W46D.Cof ω) ⊗ₖ W46D.ωCof ω).submatrix e.symm e.symm := by
    ext ⟨a, k, c⟩ ⟨a', k', c'⟩
    simp only [Matrix.submatrix_apply, he, Equiv.prodAssoc_symm_apply, W46D.BK_apply,
      Matrix.kronecker_apply, DimFreeShadow.blockDiag, Matrix.of_apply]
    split_ifs <;> simp
  rw [hK]
  refine ⟨(kron_psd _ _ hσ hR).submatrix _, ?_⟩
  rw [W46B.trace_submatrix_equiv, Matrix.trace_kronecker, hσ1, hR1, mul_one]

end tau

end W46E

namespace W46E

open ShadowTomography.UpperBound (tensorPow)
open DimFreeShadow
open scoped Kronecker
open QAlgorithms.Papers.Independent.Information100.P56 (entropy)
open QAlgorithms.Papers.Independent.Dependency50.P21 (IsSupported relativeEntropy marginalAB
  fidelityPenalty recovery)

section step

variable {X d : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] {k : ℕ}

theorem trace_mul_psd_nonneg {m : Type} [Fintype m] [DecidableEq m]
    (M P : Matrix m m ℂ) (hM : M.PosSemidef) (hP : P.PosSemidef) : 0 ≤ (M * P).trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have hB' : P = Bᴴ * B := hB
  rw [hB', ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hM.mul_mul_conjTranspose_same B).trace_nonneg

theorem fid_bound (F η : ℝ) (h : fidelityPenalty F ≤ (η : EReal)) : 1 - F ^ 2 ≤ η := by
  unfold fidelityPenalty QAlgorithms.Papers.Independent.Dependency50.P21.extendedLog at h
  by_cases hF : F ≤ 0
  · rw [if_pos hF] at h
    exfalso
    have h2 : (2 : EReal) * ⊥ = ⊥ := EReal.mul_bot_of_pos (by norm_num)
    rw [h2, EReal.neg_bot] at h
    exact absurd h (not_le.mpr (EReal.coe_lt_top η))
  · rw [if_neg hF] at h
    have hFpos : 0 < F := lt_of_not_ge hF
    have h3 : -(2 * Real.log F) ≤ η := by
      have e : -((2 : EReal) * ((Real.log F : ℝ) : EReal)) = ((-(2 * Real.log F) : ℝ) : EReal) := by
        rw [EReal.coe_neg, EReal.coe_mul]; rfl
      rw [e] at h
      exact EReal.coe_le_coe_iff.mp h
    have h4 : Real.exp (-η) ≤ F ^ 2 := by
      have : Real.exp (-η) ≤ Real.exp (2 * Real.log F) := Real.exp_le_exp.mpr (by linarith)
      calc Real.exp (-η) ≤ Real.exp (2 * Real.log F) := this
        _ = F ^ 2 := by
          rw [show 2 * Real.log F = Real.log F + Real.log F by ring, Real.exp_add,
            Real.exp_log hFpos]
          ring
    have h5 := Real.add_one_le_exp (-η)
    linarith

theorem step_t (p : X → ℝ) (hp : ∀ x, 0 < p x) (hsum : ∑ x, p x = 1) (ρ : X → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (N : ℕ) (W : X → Fin k → ℝ)
    (hW0 : ∀ x a, 0 ≤ W x a) (hW1 : ∀ x, ∑ a, W x a = 1) (Aeff : Fin k → Matrix d d ℂ)
    (hA : ∀ a, QAlgorithms.IsEffect (Aeff a)) (t : ℕ) (ht : t < N) :
    |∑ x, ∑ a, p x * W x a * (Aeff a * ρ x).trace.re -
        ∑ x, ∑ y, ∑ a, p x * outputKernelT p ρ t y x * W y a * (Aeff a * ρ x).trace.re| ≤
      Real.sqrt (prefixCondMI (Om p ρ W N) ⟨t, ht⟩) := by
  have hρ1 : ∀ x, (ρ x).trace = 1 := fun x => (hρ x).2
  set ω := OmT p ρ W t with hωdef
  have hωd : WildeQIT.IsDensityOperator ω := OmT_density p hp hsum ρ hρ W hW0 hW1 t
  have hcl := OmT_classical p ρ W t
  have hη : prefixCondMI (Om p ρ W N) ⟨t, ht⟩ = entropy (marginalAB ω) +
      entropy (QAlgorithms.traceLeft ω) - entropy (QAlgorithms.traceRight (QAlgorithms.traceLeft ω)) -
      entropy ω := by
    rw [cmi_eq (Om p ρ W N) (Om_psd p hp ρ hρ W hW0 N) (Om_trace p hsum ρ hρ W hW1 N) t ht,
      Rt_Om p ρ W hρ1 N t ht]
  have hτd := tau_density ω hωd hcl
  obtain ⟨hsupp, h2, -, -, -, -, h7⟩ := DimFreeShadow.app_b_2_label_recovery ω hωd hcl
  have hτeq : (Matrix.of fun p q => DimFreeShadow.blockDiag (W46D.Cof ω) (p.1, p.2.1) (q.1, q.2.1) *
      W46D.ωCof ω p.2.2 q.2.2) = W46D.BK (W46D.Cof ω) (W46D.ωCof ω) := by
    ext ⟨a, q, c⟩ ⟨a', q', c'⟩
    simp only [Matrix.of_apply, W46D.BK_apply, DimFreeShadow.blockDiag]
    split_ifs <;> simp
  have hsupp' : IsSupported ω (W46D.BK (W46D.Cof ω) (W46D.ωCof ω)) := by
    rw [← hτeq]; exact hsupp
  have h7' : recovery (W46D.BK (W46D.Cof ω) (W46D.ωCof ω))
      (QAlgorithms.traceLeft (α := Fin k) (β := (Fin t → d) × d)) (QAlgorithms.traceLeft ω) =
      Matrix.reindex (Equiv.prodAssoc (Fin k) (Fin t → d) d) (Equiv.prodAssoc (Fin k) (Fin t → d) d)
        (tensorIdRight (γ := d)
          (labelCompletion (fun a => ∑ x, ((p x * W x a : ℝ) : ℂ) • tensorPow (ρ x) t))
          (QAlgorithms.traceLeft ω)) := by
    rw [← hτeq, ← Cof_OmT p ρ hρ1 W t]
    exact h7
  have hPQ : (WildeQIT.Recover.supportProj (∑ a, W46D.Cof ω a) ⊗ₖ
      WildeQIT.Recover.supportProj (W46D.ωCof ω)) * QAlgorithms.traceLeft ω =
      QAlgorithms.traceLeft ω := h2
  obtain ⟨-, -, -, ⟨R, hRch, hRX⟩, hmain⟩ := DimFreeShadow.theorem_4_2 ω
    (W46D.BK (W46D.Cof ω) (W46D.ωCof ω)) hωd hτd hsupp'
    (QAlgorithms.traceLeft (α := Fin k) (β := (Fin t → d) × d)) traceLeft_channel
  rw [relEnt_classical ω hωd hcl, ← hη] at hmain
  set Ωt := recovery (W46D.BK (W46D.Cof ω) (W46D.ωCof ω))
      (QAlgorithms.traceLeft (α := Fin k) (β := (Fin t → d) × d)) (QAlgorithms.traceLeft ω)
    with hΩt
  -- the recovered state is a state
  have hXd : WildeQIT.IsDensityOperator (QAlgorithms.traceLeft ω) := W46D.traceLeft_density ω hωd
  have hC : ∀ a, (W46D.Cof ω a).PosSemidef := Cof_psd ω hωd.1
  have hB : (∑ a, W46D.Cof ω a).PosSemidef := Matrix.posSemidef_sum _ (fun a _ => hC a)
  have hRp : (W46D.ωCof ω).PosSemidef := by
    have := tau_density ω hωd hcl
    obtain ⟨-, hσ, -⟩ := W46D.part1 ω hωd hcl
    set e := Equiv.prodAssoc (Fin k) (Fin t → d) d
    have hTL : QAlgorithms.traceLeft (ω.submatrix e e) = W46D.ωCof ω := by
      ext c c'
      simp only [QAlgorithms.traceLeft, W46D.ωCof, Matrix.of_apply, Matrix.submatrix_apply, e,
        Equiv.prodAssoc_apply]
      rw [Fintype.sum_prod_type]
    rw [← hTL]; exact W46D.traceLeft_psd _ (hωd.1.submatrix e)
  have hsP : WildeQIT.Recover.supportProj (QAlgorithms.traceLeft (α := Fin k) (β := (Fin t → d) × d)
      (W46D.BK (W46D.Cof ω) (W46D.ωCof ω))) =
      WildeQIT.Recover.supportProj (∑ a, W46D.Cof ω a) ⊗ₖ WildeQIT.Recover.supportProj (W46D.ωCof ω) := by
    rw [W46D.traceLeft_BK, supportProj_kron _ hB _ hRp]
  have hPQh : (WildeQIT.Recover.supportProj (∑ a, W46D.Cof ω a) ⊗ₖ
      WildeQIT.Recover.supportProj (W46D.ωCof ω))ᴴ = WildeQIT.Recover.supportProj (∑ a, W46D.Cof ω a) ⊗ₖ
      WildeQIT.Recover.supportProj (W46D.ωCof ω) := by
    rw [Matrix.conjTranspose_kronecker, (W46C.supportProj_herm _ hB.1).eq,
      (W46C.supportProj_herm _ hRp.1).eq]
  have hPQ2 : QAlgorithms.traceLeft ω * (WildeQIT.Recover.supportProj (∑ a, W46D.Cof ω a) ⊗ₖ
      WildeQIT.Recover.supportProj (W46D.ωCof ω)) = QAlgorithms.traceLeft ω := by
    have := congrArg Matrix.conjTranspose hPQ
    rw [Matrix.conjTranspose_mul, hPQh, hXd.1.1.eq] at this
    exact this
  have hΩeq : R (QAlgorithms.traceLeft ω) = Ωt := by
    apply hRX
    rw [hsP, hPQ, hPQ2]
  have hΩd : WildeQIT.IsDensityOperator Ωt := by
    obtain ⟨m, K, hK, hRK⟩ := hRch
    rw [← hΩeq, hRK]
    refine ⟨W46C.kraus_psd K _ hXd.1, ?_⟩
    rw [← W46C.toQ_apply K hK, W46C.Q_trace]
    exact hXd.2
  -- fidelity and trace distance
  have hF := fid_bound _ _ hmain
  have hLB := DimFreeShadow.lemma_b_1 (U := Unit) (V := Unit)
    (n := Fin k × ((Fin t → d) × d)) (m := Unit)
  have htd := hLB.2.2.2 ω Ωt hωd hΩd
  have heff := (hLB.2.1 ω Ωt hωd hΩd).1 (blkE Aeff) (blkE_effect Aeff hA)
  -- the two rewards
  have hT1 := trace_blkE_OmT p ρ hρ W t Aeff
  have hT2 : (blkE Aeff * Ωt).trace =
      ∑ x, ∑ y, ∑ a, ((p x : ℂ) * (W y a : ℂ) *
        (recoveryEffect p ρ t y * tensorPow (ρ x) t).trace) * (Aeff a * ρ x).trace := by
    rw [h7']; exact trace_blkE_tilde p hp hsum ρ hρ W hW0 hW1 t Aeff
  have hDT : ∀ x y, (recoveryEffect p ρ t y * tensorPow (ρ x) t).trace =
      ((outputKernelT p ρ t y x : ℝ) : ℂ) := by
    intro x y
    have hPOVM := (DimFreeShadow.lemma_4_1 p ρ hp hsum hρ N (by omega)).1 t ht
    have h0 := trace_mul_psd_nonneg _ _ (hPOVM.1 y) (tensorPow_psd (ρ x) (hρ x).1)
    apply Complex.ext
    · simp [outputKernelT]
    · simp only [Complex.ofReal_im]
      exact ((Complex.nonneg_iff.mp h0).2).symm
  have hdiff : (blkE Aeff * (ω - Ωt)).trace.re =
      ∑ x, ∑ a, p x * W x a * (Aeff a * ρ x).trace.re -
        ∑ x, ∑ y, ∑ a, p x * outputKernelT p ρ t y x * W y a * (Aeff a * ρ x).trace.re := by
    rw [Matrix.mul_sub, Matrix.trace_sub, hT1, hT2, Complex.sub_re]
    simp_rw [hDT]
    congr 1
    · simp only [Complex.re_sum]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro a _
      rw [Complex.re_ofReal_mul]
    · simp only [Complex.re_sum]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      apply Finset.sum_congr rfl; intro a _
      rw [show ((p x : ℂ) * (W y a : ℂ) * ((outputKernelT p ρ t y x : ℝ) : ℂ)) =
        ((p x * W y a * outputKernelT p ρ t y x : ℝ) : ℂ) by push_cast; ring,
        Complex.re_ofReal_mul]
      ring
  rw [← hdiff]
  calc |(blkE Aeff * (ω - Ωt)).trace.re| ≤ ‖(blkE Aeff * (ω - Ωt)).trace‖ :=
        Complex.abs_re_le_norm _
    _ ≤ traceDistance ω Ωt := heff
    _ ≤ Real.sqrt (1 - WildeQIT.rootFidelity ω Ωt ^ 2) := htd
    _ ≤ Real.sqrt (prefixCondMI (Om p ρ W N) ⟨t, ht⟩) := Real.sqrt_le_sqrt hF

end step

end W46E

open DimFreeShadow

theorem solution {X d : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]
    (p : X → ℝ) (ρ : X → Matrix d d ℂ) (hp : ∀ x, 0 < p x) (hsum : ∑ x, p x = 1)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (N : ℕ) (hN : 1 ≤ N)
    (k : ℕ) (W : X → Fin k → ℝ) (hW0 : ∀ x a, 0 ≤ W x a) (hW1 : ∀ x, ∑ a, W x a = 1)
    (Aeff : Fin k → Matrix d d ℂ) (hA : ∀ a, QAlgorithms.IsEffect (Aeff a)) :
    |∑ x, ∑ a, p x * W x a * (Aeff a * ρ x).trace.re -
        ∑ x, ∑ y, ∑ a, p x * outputKernel p ρ N y x * W y a * (Aeff a * ρ x).trace.re| ≤
      Real.sqrt (Real.log k / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set first := ∑ x, ∑ a, p x * W x a * (Aeff a * ρ x).trace.re with hfirst
  set sec : ℕ → ℝ := fun t =>
    ∑ x, ∑ y, ∑ a, p x * outputKernelT p ρ t y x * W y a * (Aeff a * ρ x).trace.re with hsec
  have hsecond : ∑ x, ∑ y, ∑ a, p x * outputKernel p ρ N y x * W y a * (Aeff a * ρ x).trace.re =
      (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, sec t := by
    have e1 : ∀ x y a, p x * outputKernel p ρ N y x * W y a * (Aeff a * ρ x).trace.re =
        (1 / (N : ℝ)) * ∑ t ∈ Finset.range N,
          p x * outputKernelT p ρ t y x * W y a * (Aeff a * ρ x).trace.re := by
      intro x y a
      unfold outputKernel
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      ring
    simp_rw [e1]
    simp_rw [← Finset.mul_sum]
    congr 1
    simp only [hsec]
    calc ∑ x, ∑ y, ∑ a, ∑ t ∈ Finset.range N,
          p x * outputKernelT p ρ t y x * W y a * (Aeff a * ρ x).trace.re
        = ∑ x, ∑ y, ∑ t ∈ Finset.range N, ∑ a,
          p x * outputKernelT p ρ t y x * W y a * (Aeff a * ρ x).trace.re := by
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro y _
          exact Finset.sum_comm
      _ = ∑ x, ∑ t ∈ Finset.range N, ∑ y, ∑ a,
          p x * outputKernelT p ρ t y x * W y a * (Aeff a * ρ x).trace.re := by
          apply Finset.sum_congr rfl; intro x _
          exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hfirst' : first = (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, first := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [hsecond, hfirst', ← mul_sub, ← Finset.sum_sub_distrib]
  rw [← Fin.sum_univ_eq_sum_range (fun t => first - sec t) N]
  -- the entropy side
  have hb2 := DimFreeShadow.lemma_b_2 (W46E.Om p ρ W N) (W46E.Om_psd p hp ρ hρ W hW0 N)
    (W46E.Om_trace p hsum ρ hρ W hW1 N) (W46E.Om_classical p ρ W N) k (by simp)
  obtain ⟨hchain, hle1, hle2, hnn⟩ := hb2
  set η : Fin N → ℝ := fun i => prefixCondMI (W46E.Om p ρ W N) i with hη
  have hstep : ∀ i : Fin N, |first - sec i| ≤ Real.sqrt (η i) := by
    intro i
    have := W46E.step_t p hp hsum ρ hρ N W hW0 hW1 Aeff hA i i.isLt
    simpa [hfirst, hsec, hη] using this
  have hsumη : ∑ i, η i ≤ Real.log k := by
    rw [hη]; simp only; rw [hchain]; exact hle1.trans hle2
  have hηnn : ∀ i, 0 ≤ η i := fun i => hnn i
  have hcs : (∑ i : Fin N, Real.sqrt (η i)) ^ 2 ≤ N * ∑ i, η i := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun i => Real.sqrt (η i))
    simp only [Finset.card_univ, Fintype.card_fin] at this
    calc (∑ i : Fin N, Real.sqrt (η i)) ^ 2 ≤ N * ∑ i, Real.sqrt (η i) ^ 2 := by exact_mod_cast this
      _ = N * ∑ i, η i := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        exact Real.sq_sqrt (hηnn i)
  have hS0 : 0 ≤ ∑ i : Fin N, Real.sqrt (η i) := Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
  calc |1 / (N : ℝ) * ∑ i : Fin N, (first - sec i)|
      ≤ 1 / (N : ℝ) * ∑ i : Fin N, Real.sqrt (η i) := by
        rw [abs_mul, abs_of_pos (by positivity)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hstep i))
    _ ≤ Real.sqrt ((∑ i, η i) / N) := by
        apply Real.le_sqrt_of_sq_le
        calc (1 / (N : ℝ) * ∑ i : Fin N, Real.sqrt (η i)) ^ 2 =
            (∑ i : Fin N, Real.sqrt (η i)) ^ 2 / (N : ℝ) ^ 2 := by field_simp
          _ ≤ (N * ∑ i, η i) / (N : ℝ) ^ 2 := by
            apply div_le_div_of_nonneg_right hcs (by positivity)
          _ = (∑ i, η i) / N := by field_simp
    _ ≤ Real.sqrt (Real.log k / N) := by
        apply Real.sqrt_le_sqrt
        exact div_le_div_of_nonneg_right hsumη hN0.le
