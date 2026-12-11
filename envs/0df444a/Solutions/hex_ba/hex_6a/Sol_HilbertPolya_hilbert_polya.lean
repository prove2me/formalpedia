-- Prove2me | solution 1 for HilbertPolya.hilbert_polya
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:50:51.346618+00:00
-- url     : https://prove2.me/submissions/6b5076b5-4dd3-43ce-9d4b-d5496be1a3eb

import Mathlib
import Definitions.hex_81.hex_2e.Def_HilbertPolya_operator
import Theorems.hex_a2.hex_85.Thm_AlpoegeClaudeRH_EveryCharacter
import Theorems.hex_10.hex_f3.Thm_AlpoegeClaudeRH_RH_from_EveryCharacter

open scoped ENNReal

noncomputable section

namespace HPDiag

variable {ι : Type}

/-- The domain of the diagonal operator with weights `w` on `ℓ²(ι)`: those `x` with
`(w i * x i)_i` again square-summable. -/
def dom (w : ι → ℝ) : Submodule ℝ (lp (fun _ : ι => ℝ) 2) where
  carrier := {x | Memℓp (fun i => w i * x i) 2}
  zero_mem' := by
    have h : (fun i => w i * (0 : lp (fun _ : ι => ℝ) 2) i) = (0 : ι → ℝ) := by
      funext i
      simp
    show Memℓp (fun i => w i * (0 : lp (fun _ : ι => ℝ) 2) i) 2
    rw [h]
    exact zero_memℓp
  add_mem' := by
    intro x y hx hy
    have h : (fun i => w i * (x + y) i) = (fun i => w i * x i) + (fun i => w i * y i) := by
      funext i
      simp [mul_add]
    show Memℓp (fun i => w i * (x + y) i) 2
    rw [h]
    exact Memℓp.add hx hy
  smul_mem' := by
    intro c x hx
    have h : (fun i => w i * (c • x) i) = c • (fun i => w i * x i) := by
      funext i
      simp [mul_left_comm]
    show Memℓp (fun i => w i * (c • x) i) 2
    rw [h]
    exact Memℓp.const_smul hx c

theorem mem_dom (w : ι → ℝ) (x : lp (fun _ : ι => ℝ) 2) :
    x ∈ dom w ↔ Memℓp (fun i => w i * x i) 2 := Iff.rfl

open Classical in
/-- The diagonal operator `x ↦ (w i * x i)_i`, extended by `0` outside its domain. -/
def diag (w : ι → ℝ) (x : lp (fun _ : ι => ℝ) 2) : lp (fun _ : ι => ℝ) 2 :=
  if h : Memℓp (fun i => w i * x i) 2 then ⟨fun i => w i * x i, h⟩ else 0

theorem diag_apply (w : ι → ℝ) {x : lp (fun _ : ι => ℝ) 2} (hx : x ∈ dom w) (i : ι) :
    diag w x i = w i * x i := by
  have h : Memℓp (fun i => w i * x i) 2 := hx
  unfold diag
  rw [dif_pos h]

theorem single_mem_dom [DecidableEq ι] (w : ι → ℝ) (i : ι) (a : ℝ) :
    (lp.single 2 i a : lp (fun _ : ι => ℝ) 2) ∈ dom w := by
  have h : (fun j => w j * (lp.single 2 i a : lp (fun _ : ι => ℝ) 2) j) =
      ⇑(lp.single 2 i (w i * a) : lp (fun _ : ι => ℝ) 2) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_eq_of_ne hj]
  rw [mem_dom, h]
  exact lp.memℓp _

theorem diag_single [DecidableEq ι] (w : ι → ℝ) (i : ι) (a : ℝ) :
    diag w (lp.single 2 i a : lp (fun _ : ι => ℝ) 2) =
      w i • (lp.single 2 i a : lp (fun _ : ι => ℝ) 2) := by
  apply lp.ext
  funext j
  rw [diag_apply w (single_mem_dom w i a)]
  by_cases hj : j = i
  · subst hj
    simp
  · simp [Pi.single_eq_of_ne hj]

theorem dense_dom (w : ι → ℝ) : Dense (dom w : Set (lp (fun _ : ι => ℝ) 2)) := by
  classical
  intro f
  have hs := lp.hasSum_single (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f
  rw [HasSum] at hs
  refine mem_closure_of_tendsto hs (Filter.Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem _ fun i _ => single_mem_dom w i (f i)

theorem diag_linear (w : ι → ℝ) (a b : ℝ) {x y : lp (fun _ : ι => ℝ) 2}
    (hx : x ∈ dom w) (hy : y ∈ dom w) :
    diag w (a • x + b • y) = a • diag w x + b • diag w y := by
  have hxy : a • x + b • y ∈ dom w :=
    (dom w).add_mem ((dom w).smul_mem a hx) ((dom w).smul_mem b hy)
  apply lp.ext
  funext i
  rw [diag_apply w hxy]
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [diag_apply w hx, diag_apply w hy]
  ring

theorem diag_symm (w : ι → ℝ) {x y : lp (fun _ : ι => ℝ) 2}
    (hx : x ∈ dom w) (hy : y ∈ dom w) :
    inner ℝ (diag w x) y = inner ℝ x (diag w y) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext i
  rw [diag_apply w hx, diag_apply w hy]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem diag_adjoint_dom (w : ι → ℝ) (y : lp (fun _ : ι => ℝ) 2)
    (h : ∃ z : lp (fun _ : ι => ℝ) 2, ∀ x : lp (fun _ : ι => ℝ) 2, x ∈ dom w →
      inner ℝ (diag w x) y = inner ℝ x z) :
    y ∈ dom w := by
  classical
  obtain ⟨z, hz⟩ := h
  have hfun : (fun i => w i * y i) = ⇑z := by
    funext i
    have h1 := hz (lp.single 2 i 1) (single_mem_dom w i 1)
    rw [diag_single, inner_smul_left, lp.inner_single_left, lp.inner_single_left] at h1
    simpa [RCLike.inner_apply] using h1
  rw [mem_dom, hfun]
  exact lp.memℓp z

theorem eigen_of_weight [DecidableEq ι] (w : ι → ℝ) (i : ι) :
    HilbertPolya.IsEigenvalue (diag w) (dom w) (w i) := by
  refine ⟨lp.single 2 i 1, single_mem_dom w i 1, ?_, diag_single w i 1⟩
  intro h
  have h1 := congrArg (fun f : lp (fun _ : ι => ℝ) 2 => f i) h
  simp at h1

theorem weight_of_eigen (w : ι → ℝ) (γ : ℝ)
    (h : HilbertPolya.IsEigenvalue (diag w) (dom w) γ) : ∃ i, w i = γ := by
  obtain ⟨v, hv, hv0, hTv⟩ := h
  by_contra hne
  apply hv0
  apply lp.ext
  funext i
  have h1 := congrArg (fun f : lp (fun _ : ι => ℝ) 2 => f i) hTv
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
  rw [diag_apply w hv] at h1
  have h2 : (w i - γ) * v i = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd ⟨i, sub_eq_zero.mp h3⟩ hne
  · simpa using h3

end HPDiag

theorem solution : ∃ op : HilbertPolya.Operator, op.matchesZetaZeros := by
  classical
  have RH := AlpoegeClaudeRH.RH_from_EveryCharacter AlpoegeClaudeRH.EveryCharacter
  let w : {γ : ℝ // riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0} → ℝ := fun g => g.1
  refine ⟨⟨lp (fun _ : {γ : ℝ // riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0} => ℝ) 2,
    HPDiag.dom w, HPDiag.diag w, ⟨HPDiag.dense_dom w, ?_, ?_, ?_⟩⟩, ?_⟩
  · intro a b x y hx hy
    exact HPDiag.diag_linear w a b hx hy
  · intro x y hx hy
    exact HPDiag.diag_symm w hx hy
  · intro y hy
    exact HPDiag.diag_adjoint_dom w y hy
  · intro s
    constructor
    · rintro ⟨hz, h0, h1⟩
      have hre := RH s h0 h1 hz
      have hs : s = (1 / 2 : ℂ) + (s.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hre]
      have hmem : riemannZeta ((1 / 2 : ℂ) + (s.im : ℂ) * Complex.I) = 0 := by
        rw [← hs]
        exact hz
      exact ⟨s.im, HPDiag.eigen_of_weight w ⟨s.im, hmem⟩, hs⟩
    · rintro ⟨γ, hγ, rfl⟩
      obtain ⟨g, hg⟩ := HPDiag.weight_of_eigen w γ hγ
      have hzero : riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 := by
        rw [← hg]
        exact g.2
      refine ⟨hzero, ?_, ?_⟩
      · simp
      · simp
        norm_num
