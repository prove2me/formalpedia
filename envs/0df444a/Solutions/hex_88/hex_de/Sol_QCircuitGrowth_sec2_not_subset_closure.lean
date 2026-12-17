-- Prove2me | solution 1 for QCircuitGrowth.sec2_not_subset_closure
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:31:20.981574+00:00
-- url     : https://prove2.me/submissions/5862e189-80c3-4ebf-a90d-30c4c5ced390

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension

open QCircuitGrowth

namespace A8QC

open Matrix
open scoped Kronecker

/-! ### Two-qubit gates and blocks lie in `SU(2^n)` -/

section Embed

variable {n : ℕ}

/-- The qubits other than `i` and `j`. -/
abbrev Others (i j : Fin n) := {l : Fin n // l ≠ i ∧ l ≠ j}

/-- The first qubit of a two-qubit basis index. -/
def hiB (c : Fin 4) : Fin 2 := ⟨c.val / 2, by omega⟩

/-- The second qubit of a two-qubit basis index. -/
def loB (c : Fin 4) : Fin 2 := ⟨c.val % 2, by omega⟩

lemma hiB_enc (a b : Fin 2) : hiB (enc a b) = a := by
  apply Fin.ext
  simp only [hiB, enc]
  omega

lemma loB_enc (a b : Fin 2) : loB (enc a b) = b := by
  apply Fin.ext
  simp only [loB, enc]
  omega

lemma enc_hiB_loB (c : Fin 4) : enc (hiB c) (loB c) = c := by
  apply Fin.ext
  simp only [hiB, loB, enc]
  omega

/-- Splitting the computational basis of `n` qubits into the qubits `(i, j)` and the rest. -/
def splitEquiv (i j : Fin n) (hij : i ≠ j) : Qubits n ≃ Fin 4 × (Others i j → Fin 2) where
  toFun x := (enc (x i) (x j), fun l => x l.1)
  invFun p := fun l =>
    if h1 : l = i then hiB p.1 else if h2 : l = j then loB p.1 else p.2 ⟨l, h1, h2⟩
  left_inv x := by
    funext l
    by_cases h1 : l = i
    · subst h1
      simp [hiB_enc]
    · by_cases h2 : l = j
      · subst h2
        simp [h1, loB_enc]
      · simp [h1, h2]
  right_inv p := by
    obtain ⟨c, r⟩ := p
    have hji : j ≠ i := Ne.symm hij
    simp only [Prod.mk.injEq]
    constructor
    · simp only [dif_pos rfl, dif_neg hji]
      exact enc_hiB_loB c
    · funext l
      simp only [dif_neg l.2.1, dif_neg l.2.2]

lemma embed_eq (i j : Fin n) (hij : i ≠ j) (u : Matrix (Fin 4) (Fin 4) ℂ) :
    embed i j u = (u ⊗ₖ (1 : Matrix (Others i j → Fin 2) (Others i j → Fin 2) ℂ)).submatrix
      (splitEquiv i j hij) (splitEquiv i j hij) := by
  ext x y
  simp only [embed, Matrix.of_apply, submatrix_apply, kroneckerMap_apply, splitEquiv,
    Equiv.coe_fn_mk, one_apply]
  by_cases h : ∀ l, l ≠ i → l ≠ j → x l = y l
  · have h' : (fun l : Others i j => x l.1) = (fun l => y l.1) := by
      funext l
      exact h l.1 l.2.1 l.2.2
    rw [if_pos h, if_pos h', mul_one]
  · have h' : ¬ (fun l : Others i j => x l.1) = (fun l => y l.1) := by
      intro hc
      apply h
      intro l hl1 hl2
      exact congrFun hc ⟨l, hl1, hl2⟩
    rw [if_neg h, if_neg h', mul_zero]

lemma submatrix_mem_unitary {m p : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (e : p ≃ m) (A : Matrix m m ℂ) (hA : A ∈ unitaryGroup m ℂ) :
    A.submatrix e e ∈ unitaryGroup p ℂ := by
  rw [mem_unitaryGroup_iff] at hA ⊢
  rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
    ← star_eq_conjTranspose, hA, submatrix_one_equiv]

lemma embed_mem (i j : Fin n) (hij : i ≠ j) (u : SU4) :
    embed i j (u : Matrix (Fin 4) (Fin 4) ℂ) ∈ specialUnitaryGroup (Qubits n) ℂ := by
  rw [embed_eq i j hij]
  have hu := u.2
  rw [mem_specialUnitaryGroup_iff] at hu ⊢
  constructor
  · apply submatrix_mem_unitary
    exact kronecker_mem_unitary hu.1 (one_mem _)
  · rw [det_submatrix_equiv_self, det_kronecker, hu.2, det_one, one_pow, one_pow, one_mul]

lemma blockMat_mem (B : Architecture n) (u : Fin B.size → SU4) :
    blockMat B (fun t => (u t : Matrix (Fin 4) (Fin 4) ℂ)) ∈ specialUnitaryGroup (Qubits n) ℂ := by
  unfold blockMat
  apply list_prod_mem
  intro g hg
  rw [List.mem_ofFn] at hg
  obtain ⟨t, rfl⟩ := hg
  exact embed_mem _ _ (B.distinct _ (List.get_mem _ _)) (u t)

lemma F_mem (B : Architecture n) (k : ℕ) (x : Config (k * B.size)) : F B k x ∈ SUset n := by
  unfold F constructMat SUset
  apply list_prod_mem
  intro g hg
  rw [List.mem_ofFn] at hg
  obtain ⟨t, rfl⟩ := hg
  exact blockMat_mem B (fun s => x (finProdFinEquiv (t, s)))

lemma UB_sub (B : Architecture n) (k : ℕ) : UB B k ⊆ SUset n := by
  rintro _ ⟨x, rfl⟩
  exact F_mem B k x

end Embed

/-! ### Zariski closure facts -/

section Zariski

variable {n : ℕ}

lemma mem_vanishing (A : Set (MatN n)) (p : MvPolynomial (Qubits n × Qubits n × Bool) ℝ) :
    p ∈ vanishing A ↔ ∀ a ∈ A, MvPolynomial.eval (realCoord a) p = 0 := by
  unfold vanishing
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  constructor
  · intro h a ha
    exact h _ ⟨a, ha, rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩
    exact h a ha

lemma cl_sub_SU (A : Set (MatN n)) : zariskiClosure A ⊆ SUset n := fun _ hg => hg.1

lemma sub_cl (A : Set (MatN n)) (hA : A ⊆ SUset n) : A ⊆ zariskiClosure A :=
  fun g hg => ⟨hA hg, fun p hp => (mem_vanishing A p).mp hp g hg⟩

lemma cl_mono_cl (A C : Set (MatN n)) (h : A ⊆ zariskiClosure C) :
    zariskiClosure A ⊆ zariskiClosure C := by
  intro g hg
  refine ⟨hg.1, fun p hp => hg.2 p ?_⟩
  rw [mem_vanishing]
  intro a ha
  exact (h ha).2 p hp

/-- The real coordinates of `M * w` as linear polynomials in the real coordinates of `M`. -/
noncomputable def linW (w : MatN n) (c : Qubits n × Qubits n × Bool) :
    MvPolynomial (Qubits n × Qubits n × Bool) ℝ :=
  if c.2.2 then
    ∑ k, (MvPolynomial.C (w k c.2.1).im * MvPolynomial.X (c.1, k, false) +
      MvPolynomial.C (w k c.2.1).re * MvPolynomial.X (c.1, k, true))
  else
    ∑ k, (MvPolynomial.C (w k c.2.1).re * MvPolynomial.X (c.1, k, false) -
      MvPolynomial.C (w k c.2.1).im * MvPolynomial.X (c.1, k, true))

lemma linW_eval (M w : MatN n) (c : Qubits n × Qubits n × Bool) :
    MvPolynomial.eval (realCoord M) (linW w c) = realCoord (M * w) c := by
  obtain ⟨a, b, s⟩ := c
  cases s
  · simp only [linW, realCoord, Bool.false_eq_true, if_false, map_sum, map_sub, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, if_true, Matrix.mul_apply, Complex.re_sum,
      Complex.mul_re]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · simp only [linW, realCoord, if_true, map_sum, map_add, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Bool.false_eq_true, if_false, Matrix.mul_apply, Complex.im_sum,
      Complex.mul_im]
    apply Finset.sum_congr rfl
    intro k _
    ring

lemma eval_bind₁' {σ τ : Type} (g : τ → ℝ) (h : σ → MvPolynomial τ ℝ) (φ : MvPolynomial σ ℝ) :
    MvPolynomial.eval g (MvPolynomial.bind₁ h φ) =
      MvPolynomial.eval (fun i => MvPolynomial.eval g (h i)) φ :=
  MvPolynomial.eval₂Hom_bind₁ _ _ _ _

/-- Right multiplication by an element of `SU(2^n)` is a polynomial map, hence it maps the
Zariski closure of `Y` into the Zariski closure of any set containing `Y w`. -/
lemma cl_mul_right (Y Z : Set (MatN n)) (w : MatN n) (hw : w ∈ SUset n)
    (hYZ : ∀ y ∈ Y, y * w ∈ Z) (g : MatN n) (hg : g ∈ zariskiClosure Y) :
    g * w ∈ zariskiClosure Z := by
  refine ⟨?_, fun p hp => ?_⟩
  · exact Submonoid.mul_mem _ hg.1 hw
  · have key : ∀ M : MatN n, MvPolynomial.eval (realCoord M) (MvPolynomial.bind₁ (linW w) p) =
        MvPolynomial.eval (realCoord (M * w)) p := by
      intro M
      rw [eval_bind₁', show (fun i => MvPolynomial.eval (realCoord M) (linW w i)) =
        realCoord (M * w) from funext (linW_eval M w)]
    have hq : MvPolynomial.bind₁ (linW w) p ∈ vanishing Y := by
      rw [mem_vanishing]
      intro y hy
      rw [key]
      exact (mem_vanishing Z p).mp hp _ (hYZ y hy)
    have := hg.2 _ hq
    rwa [key] at this

end Zariski

/-! ### Splitting off the last block -/

section Split

variable {n : ℕ}

lemma F_succ (B : Architecture n) (j : ℕ) (x : Config ((j + 1) * B.size)) :
    F B (j + 1) x = F B j (fun idx => x (finProdFinEquiv
        (Fin.castSucc (finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2))) *
      blockMat B (fun t => (x (finProdFinEquiv (Fin.last j, t)) : Matrix (Fin 4) (Fin 4) ℂ)) := by
  simp only [F, constructMat]
  rw [List.ofFn_succ', List.prod_concat]
  congr 1
  congr 1
  apply List.ofFn_inj.2
  funext i
  congr 1
  funext t
  simp [Equiv.symm_apply_apply]

lemma glue_mem (B : Architecture n) (k : ℕ) (y : Config (k * B.size)) (u : Fin B.size → SU4) :
    F B k y * blockMat B (fun t => (u t : Matrix (Fin 4) (Fin 4) ℂ)) ∈ UB B (k + 1) := by
  refine ⟨fun idx => if h : (finProdFinEquiv.symm idx).1.val < k then
      y (finProdFinEquiv (⟨(finProdFinEquiv.symm idx).1.val, h⟩, (finProdFinEquiv.symm idx).2))
    else u (finProdFinEquiv.symm idx).2, ?_⟩
  rw [F_succ]
  congr 1
  · congr 1
    funext idx
    simp only [Equiv.symm_apply_apply, Fin.coe_castSucc]
    split_ifs with hlt
    · simp only [Fin.eta, Prod.mk.eta, Equiv.apply_symm_apply]
    · exact absurd (finProdFinEquiv.symm idx).1.isLt hlt
  · congr 1
    funext t
    simp [Equiv.symm_apply_apply]

end Split

end A8QC

open A8QC in
/-- Section II (arXiv:2205.05668v1, p. 1). Let `K` be the least `k` such that the Zariski closure of
`U^B(k)` in `SU(2^n)` is all of `SU(2^n)`. Then `U^B(k+1) ⊈ closure(U^B(k))` for every `k < K`. -/
theorem solution {n : ℕ} (B : Architecture n) (K : ℕ)
    (hK : IsLeast {k | zariskiClosure (UB B k) = SUset n} K) (k : ℕ) (hk : k < K) :
    ¬ UB B (k + 1) ⊆ zariskiClosure (UB B k) := by
  intro h
  have hcl : zariskiClosure (UB B (k + 1)) ⊆ zariskiClosure (UB B k) := cl_mono_cl _ _ h
  have hall : ∀ j, UB B (k + j) ⊆ zariskiClosure (UB B k) := by
    intro j
    induction j with
    | zero => simpa using sub_cl _ (UB_sub B k)
    | succ j ih =>
      rintro _ ⟨x, rfl⟩
      have hx := F_succ B (k + j) x
      rw [show F B (k + (j + 1)) x = F B (k + j + 1) x from rfl, hx]
      apply hcl
      apply cl_mul_right (UB B k) (UB B (k + 1)) _ (blockMat_mem B _)
      · rintro _ ⟨y, rfl⟩
        exact glue_mem B k y _
      · exact ih ⟨_, rfl⟩
  have hK' : UB B K ⊆ zariskiClosure (UB B k) := by
    have := hall (K - k)
    rwa [show k + (K - k) = K by omega] at this
  have h1 : zariskiClosure (UB B k) = SUset n := by
    apply Set.Subset.antisymm (cl_sub_SU _)
    rw [← hK.1]
    exact cl_mono_cl _ _ hK'
  have := hK.2 h1
  omega
