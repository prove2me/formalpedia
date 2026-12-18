-- Prove2me | solution 1 for QLSSimOpt.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:37:48.14348+00:00
-- url     : https://prove2.me/submissions/5db1db96-9a6a-4e78-bb51-4cf372c126fe

import Mathlib
import Definitions.hex_45.hex_a0.Def_QLSSimOpt_Compile

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate Kronecker

open QLSSimOpt

namespace L49

variable {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

section spaces
variable (H : Matrix γ γ ℂ) (e₀ : γ → ℂ)

/-- The real Krylov space `{p(H) e₀ : p ∈ ℝ[X]}`. -/
noncomputable def Vs : Submodule ℝ (γ → ℂ) := Submodule.span ℝ (Set.range fun j : ℕ => (H ^ j) *ᵥ e₀)

lemma mulVec_real_smul (X : Matrix γ γ ℂ) (r : ℝ) (v : γ → ℂ) : X *ᵥ (r • v) = r • (X *ᵥ v) := by
  rw [show r • v = (r : ℂ) • v by ext; simp, Matrix.mulVec_smul]; ext; simp

lemma e_mem : e₀ ∈ Vs H e₀ := Submodule.subset_span ⟨0, by simp⟩

lemma H_mem {v : γ → ℂ} (hv : v ∈ Vs H e₀) : H *ᵥ v ∈ Vs H e₀ := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Submodule.subset_span ⟨j + 1, by
      show H ^ (j + 1) *ᵥ e₀ = H *ᵥ (H ^ j *ᵥ e₀)
      rw [pow_succ', ← Matrix.mulVec_mulVec]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mulVec_real_smul]; exact Submodule.smul_mem _ r hx

lemma dot_real (hH : H.IsHermitian) {v : γ → ℂ} (hv : v ∈ Vs H e₀) : (star e₀ ⬝ᵥ v).im = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    have hHj : (H ^ j).IsHermitian := hH.pow j
    have h1 : star (star e₀ ⬝ᵥ (H ^ j *ᵥ e₀)) = star e₀ ⬝ᵥ (H ^ j *ᵥ e₀) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro k _
      rw [← hHj.apply i k]
      ring
    have h2 := congrArg Complex.im h1
    simp only [Complex.star_def, Complex.conj_im] at h2
    linarith
  | zero => simp
  | add x y _ _ hx hy => rw [dotProduct_add, Complex.add_im, hx, hy, add_zero]
  | smul r x _ hx =>
    rw [show r • x = (r : ℂ) • x by ext; simp, dotProduct_smul, smul_eq_mul, Complex.mul_im]
    simp [hx]

lemma refl_mulVec (e : EuclideanSpace ℂ γ) (v : γ → ℂ) :
    reflAbout e *ᵥ v = (2 * (star (WithLp.ofLp e) ⬝ᵥ v)) • WithLp.ofLp e - v := by
  ext i
  rw [reflAbout, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  simp only [RCLike.star_def]
  ring

lemma refl_mem (hH : H.IsHermitian) (e : EuclideanSpace ℂ γ) (he : WithLp.ofLp e = e₀)
    {v : γ → ℂ} (hv : v ∈ Vs H e₀) : reflAbout e *ᵥ v ∈ Vs H e₀ := by
  rw [refl_mulVec, he]
  have hr := dot_real H e₀ hH hv
  have : (2 * (star e₀ ⬝ᵥ v)) • e₀ = ((2 * (star e₀ ⬝ᵥ v)).re : ℝ) • e₀ := by
    ext g
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    congr 1
    apply Complex.ext <;> simp [hr]
  rw [this]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (e_mem H e₀)) hv

lemma P_mem (P : Matrix γ γ ℂ) (hPH : P * H = 0) {v : γ → ℂ} (hv : v ∈ Vs H e₀) :
    ∃ c : ℝ, P *ᵥ v = (c : ℂ) • (P *ᵥ e₀) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rcases j with _ | k
    · exact ⟨1, by simp⟩
    · refine ⟨0, ?_⟩
      show P *ᵥ (H ^ (k + 1) *ᵥ e₀) = _
      rw [Matrix.mulVec_mulVec, pow_succ', ← Matrix.mul_assoc, hPH, Matrix.zero_mul]
      simp
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c₁, h₁⟩ := hx
    obtain ⟨c₂, h₂⟩ := hy
    exact ⟨c₁ + c₂, by rw [Matrix.mulVec_add, h₁, h₂, Complex.ofReal_add, add_smul]⟩
  | smul r x _ hx =>
    obtain ⟨c, h⟩ := hx
    exact ⟨r * c, by rw [mulVec_real_smul, h, Complex.ofReal_mul, mul_smul]; ext; simp⟩

end spaces

section Sspace
variable (H : Matrix γ γ ℂ) (e₀ : γ → ℂ) (UH : Matrix (β × γ) (β × γ) ℂ) (b₀ : β)

/-- `|b₀⟩ ⊗ v`. -/
def sz (v : γ → ℂ) : β × γ → ℂ := fun q => if q.1 = b₀ then v q.2 else 0

noncomputable def Ss : Submodule ℝ (β × γ → ℂ) :=
  Submodule.span ℝ ({w | ∃ v ∈ Vs H e₀, w = sz b₀ v} ∪ {w | ∃ v ∈ Vs H e₀, w = UH *ᵥ sz b₀ v})

omit [DecidableEq γ] in
lemma mulVec_real_smul' (X : Matrix (β × γ) (β × γ) ℂ) (r : ℝ) (v : β × γ → ℂ) :
    X *ᵥ (r • v) = r • (X *ᵥ v) := by
  rw [show r • v = (r : ℂ) • v by ext; simp, Matrix.mulVec_smul]; ext; simp

lemma sz_mem {v : γ → ℂ} (hv : v ∈ Vs H e₀) : sz b₀ v ∈ Ss H e₀ UH b₀ :=
  Submodule.subset_span (Or.inl ⟨v, hv, rfl⟩)

lemma UH_mem (hUU : UH * UH = 1) {w : β × γ → ℂ} (hw : w ∈ Ss H e₀ UH b₀) :
    UH *ᵥ w ∈ Ss H e₀ UH b₀ := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact Submodule.subset_span (Or.inr ⟨v, hv, rfl⟩)
    · rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
      exact Submodule.subset_span (Or.inl ⟨v, hv, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mulVec_real_smul']; exact Submodule.smul_mem _ r hx

lemma slice_mem (c₀ : ℝ) (hblk : ∀ g g', UH (b₀, g) (b₀, g') = (c₀ : ℂ) * H g g')
    {w : β × γ → ℂ} (hw : w ∈ Ss H e₀ UH b₀) : (fun g => w (b₀, g)) ∈ Vs H e₀ := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · simpa [sz] using hv
    · have : (fun g => (UH *ᵥ sz b₀ v) (b₀, g)) = c₀ • (H *ᵥ v) := by
        funext g
        simp only [Matrix.mulVec, dotProduct, sz, Fintype.sum_prod_type, mul_ite, mul_zero,
          Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
        rw [Finset.sum_eq_single b₀]
        · simp only [if_true]
          apply Finset.sum_congr rfl; intro g' _; rw [hblk]; ring
        · intro b _ hb; simp [hb]
        · simp
      rw [this]
      exact Submodule.smul_mem _ _ (H_mem H e₀ hv)
  | zero => show (0 : γ → ℂ) ∈ _; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (fun g => (x + y) (b₀, g)) = (fun g => x (b₀, g)) + (fun g => y (b₀, g)) := rfl
    rw [this]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have : (fun g => (r • x) (b₀, g)) = r • (fun g => x (b₀, g)) := rfl
    rw [this]; exact Submodule.smul_mem _ r hx

lemma scale_mem (c₀ : ℝ) (hblk : ∀ g g', UH (b₀, g) (b₀, g') = (c₀ : ℂ) * H g g') (α β' : ℝ)
    {w : β × γ → ℂ} (hw : w ∈ Ss H e₀ UH b₀) :
    (fun q : β × γ => (if q.1 = b₀ then (α : ℂ) else (β' : ℂ)) * w q) ∈ Ss H e₀ UH b₀ := by
  have : (fun q : β × γ => (if q.1 = b₀ then (α : ℂ) else (β' : ℂ)) * w q) =
      β' • w + (α - β') • sz b₀ (fun g => w (b₀, g)) := by
    funext q
    simp only [Pi.add_apply, Pi.smul_apply, sz, Complex.real_smul]
    split_ifs with h
    · rw [← h]; push_cast; ring
    · push_cast; ring
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hw)
    (Submodule.smul_mem _ _ (sz_mem H e₀ UH b₀ (slice_mem H e₀ UH b₀ c₀ hblk hw)))

end Sspace

section inv
variable (H : Matrix γ γ ℂ) (e₀ : γ → ℂ) (UH : Matrix (β × γ) (β × γ) ℂ) (b₀ : β)

/-- The invariant on one clock configuration. -/
def InvT (Φ : Fin 8 × β → γ → ℂ) : Prop :=
  ∀ s : Fin 8, ((s = 2 ∨ s = 3) → (fun q : β × γ => Φ (s, q.1) q.2) ∈ Ss H e₀ UH b₀) ∧
    (¬(s = 2 ∨ s = 3) → (∀ b, b ≠ b₀ → Φ (s, b) = 0) ∧ Φ (s, b₀) ∈ Vs H e₀)

/-- The action of a label–signal matrix. -/
def Xact (X : Matrix (Fin 8 × β) (Fin 8 × β) ℂ) (Φ : Fin 8 × β → γ → ℂ) : Fin 8 × β → γ → ℂ :=
  fun sb g => ∑ sb', X sb sb' * Φ sb' g

omit [DecidableEq β] [DecidableEq γ] [Fintype γ] in
lemma Xact_mul (X Y : Matrix (Fin 8 × β) (Fin 8 × β) ℂ) (Φ : Fin 8 × β → γ → ℂ) :
    Xact (X * Y) Φ = Xact X (Xact Y Φ) := by
  funext sb g
  simp only [Xact, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro _ _; apply Finset.sum_congr rfl; intro _ _; ring

/-- Matrices respecting the signal structure. -/
def GoodX (X : Matrix (Fin 8 × β) (Fin 8 × β) ℂ) : Prop :=
  (∀ s b s' b', b ≠ b' → X (s, b) (s', b') = 0) ∧
  (∀ s s', ∃ α β' : ℝ, ∀ b, X (s, b) (s', b) = if b = b₀ then (α : ℂ) else (β' : ℂ)) ∧
  (∀ s s' b, ¬(s = 2 ∨ s = 3) → (s' = 2 ∨ s' = 3) → b ≠ b₀ → X (s, b) (s', b) = 0)

lemma goodX_inv (c₀ : ℝ) (hblk : ∀ g g', UH (b₀, g) (b₀, g') = (c₀ : ℂ) * H g g')
    (X : Matrix (Fin 8 × β) (Fin 8 × β) ℂ) (hX : GoodX b₀ X) (Φ : Fin 8 × β → γ → ℂ)
    (hΦ : InvT H e₀ UH b₀ Φ) : InvT H e₀ UH b₀ (Xact X Φ) := by
  obtain ⟨G1, G2, G3⟩ := hX
  have hsimp : ∀ s b g, Xact X Φ (s, b) g = ∑ s', X (s, b) (s', b) * Φ (s', b) g := by
    intro s b g
    simp only [Xact, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s' _
    rw [Finset.sum_eq_single b]
    · intro b' _ hb'; rw [G1 s b s' b' (Ne.symm hb'), zero_mul]
    · simp
  -- every slice, as a `B ⊗ GD` vector, lies in `Ss`
  have hslice : ∀ s', (fun q : β × γ => Φ (s', q.1) q.2) ∈ Ss H e₀ UH b₀ := by
    intro s'
    by_cases hs' : s' = 2 ∨ s' = 3
    · exact (hΦ s').1 hs'
    · have h0 := ((hΦ s').2 hs').1
      have : (fun q : β × γ => Φ (s', q.1) q.2) = sz b₀ (Φ (s', b₀)) := by
        funext q
        simp only [sz]
        split_ifs with h
        · rw [h]
        · rw [h0 q.1 h]; rfl
      rw [this]
      exact sz_mem H e₀ UH b₀ ((hΦ s').2 hs').2
  intro s
  constructor
  · intro hs
    have : (fun q : β × γ => Xact X Φ (s, q.1) q.2) =
        ∑ s', (fun q : β × γ => X (s, q.1) (s', q.1) * Φ (s', q.1) q.2) := by
      funext q; rw [hsimp, Finset.sum_apply]
    rw [this]
    apply Submodule.sum_mem
    intro s' _
    obtain ⟨α, β', hαβ⟩ := G2 s s'
    have : (fun q : β × γ => X (s, q.1) (s', q.1) * Φ (s', q.1) q.2) =
        (fun q : β × γ => (if q.1 = b₀ then (α : ℂ) else (β' : ℂ)) * Φ (s', q.1) q.2) := by
      funext q; rw [hαβ]
    rw [this]
    exact scale_mem H e₀ UH b₀ c₀ hblk α β' (hslice s')
  · intro hs
    constructor
    · intro b hb
      funext g
      rw [hsimp]
      apply Finset.sum_eq_zero
      intro s' _
      by_cases hs' : s' = 2 ∨ s' = 3
      · rw [G3 s s' b hs hs' hb, zero_mul]
      · rw [((hΦ s').2 hs').1 b hb]; simp
    · have : Xact X Φ (s, b₀) = ∑ s', X (s, b₀) (s', b₀) • Φ (s', b₀) := by
        funext g; rw [hsimp, Finset.sum_apply]; rfl
      rw [this]
      apply Submodule.sum_mem
      intro s' _
      obtain ⟨α, β', hαβ⟩ := G2 s s'
      rw [hαβ, if_pos rfl]
      have hmem : Φ (s', b₀) ∈ Vs H e₀ := by
        by_cases hs' : s' = 2 ∨ s' = 3
        · exact slice_mem H e₀ UH b₀ c₀ hblk ((hΦ s').1 hs')
        · exact ((hΦ s').2 hs').2
      have : (α : ℂ) • Φ (s', b₀) = α • Φ (s', b₀) := by ext; simp
      rw [this]
      exact Submodule.smul_mem _ _ hmem

end inv

section factors
variable (b₀ : β)

lemma goodX_kron (L : Matrix (Fin 8) (Fin 8) ℂ) (hLr : ∀ s s', ∃ a : ℝ, L s s' = a)
    (hL23 : ∀ s s', ¬(s = 2 ∨ s = 3) → (s' = 2 ∨ s' = 3) → L s s' = 0) :
    GoodX b₀ (Matrix.kronecker L (1 : Matrix β β ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s b s' b' hb
    show L s s' * (1 : Matrix β β ℂ) b b' = 0
    rw [Matrix.one_apply_ne hb, mul_zero]
  · intro s s'
    obtain ⟨a, ha⟩ := hLr s s'
    refine ⟨a, a, fun b => ?_⟩
    show L s s' * (1 : Matrix β β ℂ) b b = _
    rw [Matrix.one_apply_eq, mul_one, ha]
    split_ifs <;> rfl
  · intro s s' b hs hs' _
    show L s s' * (1 : Matrix β β ℂ) b b = 0
    rw [hL23 s s' hs hs', zero_mul]

lemma goodX_B (r : ℝ) : GoodX b₀ (Matrix.kronecker (labelB r) (1 : Matrix β β ℂ)) := by
  apply goodX_kron
  · intro s s'
    simp only [labelB, Matrix.of_apply]
    split_ifs
    · exact ⟨-r, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨r, rfl⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  · intro s s' hs hs'
    push_neg at hs
    simp only [labelB, Matrix.of_apply]
    rcases hs' with rfl | rfl <;> fin_cases s <;> simp_all

lemma goodX_Z : GoodX b₀ (Matrix.kronecker labelZ (1 : Matrix β β ℂ)) := by
  apply goodX_kron
  · intro s s'
    simp only [labelZ, Matrix.diagonal_apply]
    split_ifs
    · exact ⟨-1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  · intro s s' hs hs'
    simp only [labelZ, Matrix.diagonal_apply]
    rw [if_neg]
    intro h; subst h; exact hs hs'

lemma goodX_X : GoodX b₀ (Matrix.kronecker labelX (1 : Matrix β β ℂ)) := by
  apply goodX_kron
  · intro s s'
    simp only [labelX, Matrix.of_apply]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  · intro s s' hs hs'
    push_neg at hs
    simp only [labelX, Matrix.of_apply]
    rcases hs' with rfl | rfl <;> fin_cases s <;> simp_all

lemma kwe_G1 (μ : ℝ) (s s' : Fin 8) (b b' : β) (hb : b ≠ b') :
    kernelWorkEmb μ b₀ (s, b) (s', b') = 0 := by
  simp only [kernelWorkEmb, kernelWorkLB, Matrix.of_apply]
  split_ifs <;> simp_all [Matrix.one_apply]

lemma kwe_im (μ : ℝ) (s s' : Fin 8) (b : β) : (kernelWorkEmb μ b₀ (s, b) (s', b)).im = 0 := by
  simp only [kernelWorkEmb, kernelWorkLB, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> simp only [Complex.ofReal_im, Complex.one_im, Complex.zero_im, Complex.neg_im, neg_zero]

lemma kwe_real (μ : ℝ) (s s' : Fin 8) (b : β) : ∃ a : ℝ, kernelWorkEmb μ b₀ (s, b) (s', b) = a :=
  ⟨(kernelWorkEmb μ b₀ (s, b) (s', b)).re, Complex.ext (by simp) (by simp [kwe_im])⟩

lemma kwe_same (μ : ℝ) (s s' : Fin 8) (b b₁ : β) (hb : b ≠ b₀) (hb₁ : b₁ ≠ b₀) :
    kernelWorkEmb μ b₀ (s, b) (s', b) = kernelWorkEmb μ b₀ (s, b₁) (s', b₁) := by
  simp only [kernelWorkEmb, kernelWorkLB, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
    hb, hb₁, false_and, if_false, true_and, ne_eq, not_false_eq_true]

lemma kwe_G3 (μ : ℝ) (s s' : Fin 8) (b : β) (hs : ¬(s = 2 ∨ s = 3)) (hs' : s' = 2 ∨ s' = 3)
    (hb : b ≠ b₀) : kernelWorkEmb μ b₀ (s, b) (s', b) = 0 := by
  push_neg at hs
  simp only [kernelWorkEmb, kernelWorkLB, Matrix.of_apply, Matrix.one_apply]
  rcases hs' with rfl | rfl <;> fin_cases s <;> simp_all [kernelLabel]

lemma goodX_K (μ : ℝ) : GoodX b₀ (kernelWorkEmb μ b₀) := by
  refine ⟨fun s b s' b' hb => kwe_G1 b₀ μ s s' b b' hb, ?_, fun s s' b hs hs' hb => kwe_G3 b₀ μ s s' b hs hs' hb⟩
  intro s s'
  obtain ⟨α, hα⟩ := kwe_real b₀ μ s s' b₀
  by_cases hex : ∃ b₁ : β, b₁ ≠ b₀
  · obtain ⟨b₁, hb₁⟩ := hex
    obtain ⟨β', hβ'⟩ := kwe_real b₀ μ s s' b₁
    refine ⟨α, β', fun b => ?_⟩
    split_ifs with hb
    · rw [hb, hα]
    · rw [kwe_same b₀ μ s s' b b₁ hb hb₁, hβ']
  · push_neg at hex
    refine ⟨α, 0, fun b => ?_⟩
    rw [hex b, if_pos rfl, hα]

lemma goodX_work (κ ŝ : ℝ) (Φ : Fin 8 × β → γ → ℂ) :
    Xact (prepWorkSB κ ŝ b₀) Φ =
      Xact (Matrix.kronecker (labelB (rParam κ ŝ)) (1 : Matrix β β ℂ))
        (Xact (Matrix.kronecker labelZ (1 : Matrix β β ℂ))
          (Xact (Matrix.kronecker labelX (1 : Matrix β β ℂ)) (Xact (kernelWorkEmb (alphaH κ * ŝ) b₀) Φ))) := by
  unfold prepWorkSB
  rw [Xact_mul, Xact_mul, Xact_mul]

end factors

section steps
variable (H : Matrix γ γ ℂ) (e₀ : γ → ℂ) (UH : Matrix (β × γ) (β × γ) ℂ) (b₀ : β) {t : ℕ}

/-- The full invariant. -/
def Inv (Ψ : ((Fin 8 × β) × Qubits t) × γ → ℂ) : Prop :=
  ∀ τ : Qubits t, InvT H e₀ UH b₀ (fun sb g => Ψ ((sb, τ), g))

omit [DecidableEq γ] in
lemma sum4 (F : ((Fin 8 × β) × Qubits t) × γ → ℂ) :
    ∑ q, F q = ∑ sb : Fin 8 × β, ∑ τ : Qubits t, ∑ g : γ, F ((sb, τ), g) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]

lemma work_slice (Sw : Matrix (Fin 8 × β) (Fin 8 × β) ℂ) (Re : Matrix γ γ ℂ) (c : Option (Fin t))
    (Ψ : ((Fin 8 × β) × Qubits t) × γ → ℂ) (τ : Qubits t) :
    (fun sb g => ((CompStep.work c).mat Sw UH Re *ᵥ Ψ) ((sb, τ), g)) =
      Xact (if CompStep.active c τ then Sw else 1) (fun sb g => Ψ ((sb, τ), g)) := by
  funext sb g
  simp only [Matrix.mulVec, dotProduct, CompStep.mat, Matrix.of_apply, Xact]
  rw [sum4]
  apply Finset.sum_congr rfl
  intro sb' _
  rw [Finset.sum_eq_single τ, Finset.sum_eq_single g]
  · simp only [and_self, if_true]
    split_ifs <;> rfl
  · intro g' _ hg'; rw [if_neg (fun h => hg' h.2.symm), zero_mul]
  · simp
  · intro τ' _ hτ'
    apply Finset.sum_eq_zero
    intro g' _
    rw [if_neg (fun h => hτ' h.1.symm), zero_mul]
  · simp

lemma uh_slice (Sw : Matrix (Fin 8 × β) (Fin 8 × β) ℂ) (Re : Matrix γ γ ℂ) (c : Option (Fin t))
    (Ψ : ((Fin 8 × β) × Qubits t) × γ → ℂ) (s : Fin 8) (τ : Qubits t) :
    (fun q : β × γ => ((CompStep.callUH c).mat Sw UH Re *ᵥ Ψ) (((s, q.1), τ), q.2)) =
      if CompStep.active c τ ∧ (s = 2 ∨ s = 3) then UH *ᵥ (fun q : β × γ => Ψ (((s, q.1), τ), q.2))
      else (fun q : β × γ => Ψ (((s, q.1), τ), q.2)) := by
  funext q
  simp only [Matrix.mulVec, dotProduct, CompStep.mat, Matrix.of_apply]
  rw [sum4]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · split_ifs with h
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro b' _
      rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ hτ'; apply Finset.sum_eq_zero; intro g' _
        rw [if_neg (fun h' => hτ' h'.1.symm), zero_mul]
      · simp
    · rw [Finset.sum_eq_single q.1]
      · rw [Finset.sum_eq_single τ, Finset.sum_eq_single q.2]
        · simp [Matrix.one_apply]
        · intro g' _ hg'
          simp only [and_self, true_and, if_true, h, if_false, Matrix.one_apply]
          rw [if_neg (fun h' => hg' (congrArg Prod.snd h').symm), zero_mul]
        · simp
        · intro τ' _ hτ'; apply Finset.sum_eq_zero; intro g' _
          rw [if_neg (fun h' => hτ' h'.1.symm), zero_mul]
        · simp
      · intro b' _ hb'
        apply Finset.sum_eq_zero; intro τ' _; apply Finset.sum_eq_zero; intro g' _
        by_cases hc : τ = τ' ∧ s = s
        · rw [if_pos hc]
          rw [Matrix.one_apply_ne (fun h' => hb' (congrArg Prod.fst h').symm), zero_mul]
        · rw [if_neg hc, zero_mul]
      · simp
  · intro s' _ hs'
    apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro τ' _
    apply Finset.sum_eq_zero; intro g' _
    rw [if_neg (fun h' => hs' h'.2.symm), zero_mul]
  · simp

lemma re_slice (Sw : Matrix (Fin 8 × β) (Fin 8 × β) ℂ) (Re : Matrix γ γ ℂ) (c : Option (Fin t))
    (Ψ : ((Fin 8 × β) × Qubits t) × γ → ℂ) (s : Fin 8) (b : β) (τ : Qubits t) :
    (fun g => ((CompStep.callRe c).mat Sw UH Re *ᵥ Ψ) (((s, b), τ), g)) =
      if CompStep.active c τ ∧ s = 4 then Re *ᵥ (fun g => Ψ (((s, b), τ), g))
      else (fun g => Ψ (((s, b), τ), g)) := by
  funext g
  simp only [Matrix.mulVec, dotProduct, CompStep.mat, Matrix.of_apply]
  rw [sum4, Fintype.sum_prod_type, Finset.sum_eq_single s, Finset.sum_eq_single b, Finset.sum_eq_single τ]
  · split_ifs with h
    · simp [Matrix.mulVec, dotProduct]
    · rw [Finset.sum_eq_single g]
      · simp
      · intro g' _ hg'; simp only [and_self, if_true, h, if_false, Matrix.one_apply_ne (Ne.symm hg'), zero_mul]
      · simp
  · intro τ' _ hτ'; apply Finset.sum_eq_zero; intro g' _
    rw [if_neg (fun h' => hτ' h'.1.symm), zero_mul]
  · simp
  · intro b' _ hb'; apply Finset.sum_eq_zero; intro τ' _; apply Finset.sum_eq_zero; intro g' _
    rw [if_neg (fun h' => hb' h'.2.2.symm), zero_mul]
  · simp
  · intro s' _ hs'; apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro τ' _
    apply Finset.sum_eq_zero; intro g' _
    rw [if_neg (fun h' => hs' h'.2.1.symm), zero_mul]
  · simp

lemma te_apply (Sw : Matrix (Fin 8 × β) (Fin 8 × β) ℂ) (Re : Matrix γ γ ℂ) (w : Fin 2 ↪ Fin t)
    (R : Fin 8 → Matrix (Qubits 2) (Qubits 2) ℝ) (hR : ∀ s, R s ∈ Matrix.orthogonalGroup (Qubits 2) ℝ)
    (Ψ : ((Fin 8 × β) × Qubits t) × γ → ℂ) (s : Fin 8) (b : β) (τ : Qubits t) (g : γ) :
    ((CompStep.teGate w R hR).mat Sw UH Re *ᵥ Ψ) (((s, b), τ), g) =
      ∑ τ', applyOn w ((R s).map (fun x : ℝ => (x : ℂ))) τ τ' * Ψ (((s, b), τ'), g) := by
  simp only [Matrix.mulVec, dotProduct, CompStep.mat, Matrix.of_apply]
  rw [sum4, Finset.sum_eq_single (s, b)]
  · apply Finset.sum_congr rfl; intro τ' _
    rw [Finset.sum_eq_single g]
    · simp
    · intro g' _ hg'; rw [if_neg (fun h' => hg' h'.2.symm), zero_mul]
    · simp
  · intro sb' _ hsb'; apply Finset.sum_eq_zero; intro τ' _; apply Finset.sum_eq_zero; intro g' _
    rw [if_neg (fun h' => hsb' h'.1.symm), zero_mul]
  · simp

lemma applyOn_real (w : Fin 2 ↪ Fin t) (M : Matrix (Qubits 2) (Qubits 2) ℝ) (τ τ' : Qubits t) :
    ∃ a : ℝ, applyOn w (M.map (fun x : ℝ => (x : ℂ))) τ τ' = a := by
  unfold applyOn
  simp only [Matrix.of_apply]
  split_ifs
  · exact ⟨M (τ ∘ w) (τ' ∘ w), by simp⟩
  · exact ⟨0, by simp⟩

omit [DecidableEq γ] [Fintype γ] in
lemma Xact_one (Φ : Fin 8 × β → γ → ℂ) : Xact (1 : Matrix (Fin 8 × β) (Fin 8 × β) ℂ) Φ = Φ := by
  funext sb g
  simp only [Xact, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

lemma step_inv (hH : H.IsHermitian) (hUU : UH * UH = 1) (c₀ : ℝ)
    (hblk : ∀ g g', UH (b₀, g) (b₀, g') = (c₀ : ℂ) * H g g') (κ ŝ : ℝ) (e : EuclideanSpace ℂ γ)
    (he : WithLp.ofLp e = e₀) (st : CompStep t) (Ψ : ((Fin 8 × β) × Qubits t) × γ → ℂ)
    (hΨ : Inv H e₀ UH b₀ Ψ) :
    Inv H e₀ UH b₀ (st.mat (prepWorkSB κ ŝ b₀) UH (reflAbout e) *ᵥ Ψ) := by
  intro τ
  have hT := hΨ τ
  cases st with
  | work c =>
    show InvT H e₀ UH b₀ (fun sb g => ((CompStep.work c).mat (prepWorkSB κ ŝ b₀) UH (reflAbout e) *ᵥ Ψ) ((sb, τ), g))
    rw [work_slice]
    split_ifs
    · rw [goodX_work]
      apply goodX_inv H e₀ UH b₀ c₀ hblk _ (goodX_B b₀ _)
      apply goodX_inv H e₀ UH b₀ c₀ hblk _ (goodX_Z b₀)
      apply goodX_inv H e₀ UH b₀ c₀ hblk _ (goodX_X b₀)
      exact goodX_inv H e₀ UH b₀ c₀ hblk _ (goodX_K b₀ _) _ hT
    · rw [Xact_one]; exact hT
  | callUH c =>
    intro s
    have hU := uh_slice UH (prepWorkSB κ ŝ b₀) (reflAbout e) c Ψ s τ
    constructor
    · intro hs
      show (fun q : β × γ => ((CompStep.callUH c).mat (prepWorkSB κ ŝ b₀) UH (reflAbout e) *ᵥ Ψ) (((s, q.1), τ), q.2)) ∈ _
      rw [hU]
      split_ifs
      · exact UH_mem H e₀ UH b₀ hUU ((hT s).1 hs)
      · exact (hT s).1 hs
    · intro hs
      have hU' : ∀ b g, ((CompStep.callUH c).mat (prepWorkSB κ ŝ b₀) UH (reflAbout e) *ᵥ Ψ) (((s, b), τ), g) =
          Ψ (((s, b), τ), g) := by
        intro b g
        have := congrFun hU (b, g)
        rw [if_neg (fun h => hs h.2)] at this
        exact this
      constructor
      · intro b hb; funext g
        show (_ *ᵥ Ψ) (((s, b), τ), g) = (0 : γ → ℂ) g
        rw [hU' b g]; exact congrFun (((hT s).2 hs).1 b hb) g
      · have : (fun g => ((CompStep.callUH c).mat (prepWorkSB κ ŝ b₀) UH (reflAbout e) *ᵥ Ψ) (((s, b₀), τ), g)) =
            fun g => Ψ (((s, b₀), τ), g) := by funext g; exact hU' b₀ g
        show (fun g => ((CompStep.callUH c).mat (prepWorkSB κ ŝ b₀) UH (reflAbout e) *ᵥ Ψ) (((s, b₀), τ), g)) ∈ _
        rw [this]; exact ((hT s).2 hs).2
  | callRe c =>
    intro s
    have hR := fun b => re_slice UH (prepWorkSB κ ŝ b₀) (reflAbout e) c Ψ s b τ
    constructor
    · intro hs
      have hs4 : s ≠ 4 := by rintro rfl; rcases hs with h | h <;> exact absurd h (by decide)
      have : (fun q : β × γ => ((CompStep.callRe c).mat (prepWorkSB κ ŝ b₀) UH (reflAbout e) *ᵥ Ψ) (((s, q.1), τ), q.2)) =
          fun q : β × γ => Ψ (((s, q.1), τ), q.2) := by
        funext q
        have := congrFun (hR q.1) q.2
        rw [if_neg (fun h => hs4 h.2)] at this
        exact this
      show (fun q : β × γ => ((CompStep.callRe c).mat (prepWorkSB κ ŝ b₀) UH (reflAbout e) *ᵥ Ψ) (((s, q.1), τ), q.2)) ∈ _
      rw [this]; exact (hT s).1 hs
    · intro hs
      constructor
      · intro b hb
        show (fun g => ((CompStep.callRe c).mat (prepWorkSB κ ŝ b₀) UH (reflAbout e) *ᵥ Ψ) (((s, b), τ), g)) = 0
        rw [hR b]
        have h0 : (fun g => Ψ (((s, b), τ), g)) = 0 := ((hT s).2 hs).1 b hb
        rw [h0]
        split_ifs <;> simp
      · show (fun g => ((CompStep.callRe c).mat (prepWorkSB κ ŝ b₀) UH (reflAbout e) *ᵥ Ψ) (((s, b₀), τ), g)) ∈ _
        rw [hR b₀]
        split_ifs
        · exact refl_mem H e₀ hH e he ((hT s).2 hs).2
        · exact ((hT s).2 hs).2
  | teGate w R hR =>
    intro s
    have hte := te_apply UH (prepWorkSB κ ŝ b₀) (reflAbout e) w R hR Ψ s
    have hreal := fun τ' => applyOn_real w (R s) τ τ'
    choose a ha using hreal
    constructor
    · intro hs
      have : (fun q : β × γ => ((CompStep.teGate w R hR).mat (prepWorkSB κ ŝ b₀) UH (reflAbout e) *ᵥ Ψ) (((s, q.1), τ), q.2)) =
          ∑ τ', a τ' • (fun q : β × γ => Ψ (((s, q.1), τ'), q.2)) := by
        funext q
        rw [hte, Finset.sum_apply]
        apply Finset.sum_congr rfl; intro τ' _
        rw [ha τ']; simp [Complex.real_smul]
      show (fun q : β × γ => ((CompStep.teGate w R hR).mat (prepWorkSB κ ŝ b₀) UH (reflAbout e) *ᵥ Ψ) (((s, q.1), τ), q.2)) ∈ _
      rw [this]
      exact Submodule.sum_mem _ (fun τ' _ => Submodule.smul_mem _ _ (((hΨ τ') s).1 hs))
    · intro hs
      have hgen : ∀ b, (fun g => ((CompStep.teGate w R hR).mat (prepWorkSB κ ŝ b₀) UH (reflAbout e) *ᵥ Ψ) (((s, b), τ), g)) =
          ∑ τ', a τ' • (fun g => Ψ (((s, b), τ'), g)) := by
        intro b
        funext g
        rw [hte, Finset.sum_apply]
        apply Finset.sum_congr rfl; intro τ' _
        rw [ha τ']; simp [Complex.real_smul]
      constructor
      · intro b hb
        show (fun g => _) = 0
        rw [hgen b]
        apply Finset.sum_eq_zero; intro τ' _
        have h0 : (fun g => Ψ (((s, b), τ'), g)) = 0 := (((hΨ τ') s).2 hs).1 b hb
        rw [h0, smul_zero]
      · show (fun g => _) ∈ _
        rw [hgen b₀]
        exact Submodule.sum_mem _ (fun τ' _ => Submodule.smul_mem _ _ (((hΨ τ') s).2 hs).2)

lemma circuit_inv (hH : H.IsHermitian) (hUU : UH * UH = 1) (c₀ : ℝ)
    (hblk : ∀ g g', UH (b₀, g) (b₀, g') = (c₀ : ℂ) * H g g') (κ ŝ : ℝ) (e : EuclideanSpace ℂ γ)
    (he : WithLp.ofLp e = e₀) (U : CompCircuit t) :
    ∀ Ψ : ((Fin 8 × β) × Qubits t) × γ → ℂ, Inv H e₀ UH b₀ Ψ →
      Inv H e₀ UH b₀ (U.mat (prepWorkSB κ ŝ b₀) UH (reflAbout e) *ᵥ Ψ) := by
  induction U with
  | nil => intro Ψ hΨ; simpa [CompCircuit.mat] using hΨ
  | cons st rest ih =>
    intro Ψ hΨ
    have : CompCircuit.mat (st :: rest) (prepWorkSB κ ŝ b₀) UH (reflAbout e) =
        CompCircuit.mat rest (prepWorkSB κ ŝ b₀) UH (reflAbout e) * st.mat (prepWorkSB κ ŝ b₀) UH (reflAbout e) := by
      simp [CompCircuit.mat, List.prod_append]
    rw [this, ← Matrix.mulVec_mulVec]
    exact ih _ (step_inv H e₀ UH b₀ hH hUU c₀ hblk κ ŝ e he st Ψ hΨ)

end steps

end L49

namespace L49

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

lemma gX_herm (j : Fin 4) : (gX j)ᴴ = gX j := by
  ext a a'
  simp only [Matrix.conjTranspose_apply, gX, Matrix.of_apply]
  split_ifs with h1 h2 h2 <;> simp_all <;> tauto

lemma auxH_herm (κ : ℝ) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) : (auxH κ A).IsHermitian := by
  unfold auxH
  show (Matrix.kronecker (gX 1) A - ((κ⁻¹ : ℝ) : ℂ) • Matrix.kronecker (gX 2) (1 : Matrix ι ι ℂ))ᴴ = _
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
  show ((gX 1) ⊗ₖ A)ᴴ - star ((κ⁻¹ : ℝ) : ℂ) • ((gX 2) ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ = (gX 1) ⊗ₖ A - ((κ⁻¹ : ℝ) : ℂ) • ((gX 2) ⊗ₖ (1 : Matrix ι ι ℂ))
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, gX_herm, gX_herm, hA.eq,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

lemma kerProj_mul {γ : Type*} [Fintype γ] [DecidableEq γ] (M : Matrix γ γ ℂ) (hM : M.IsHermitian) :
    kerProj M * M = 0 := by
  set K := LinearMap.ker (Matrix.toEuclideanLin M) with hK
  have hcol : ∀ j, K.starProjection (Matrix.toEuclideanLin M (EuclideanSpace.single j 1)) = 0 := by
    intro j
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    intro u hu
    have hsym := Matrix.isHermitian_iff_isSymmetric.mp hM
    rw [← hsym u, LinearMap.mem_ker.mp hu, inner_zero_left]
  have hexp : ∀ j, Matrix.toEuclideanLin M (EuclideanSpace.single j 1) =
      ∑ k, M k j • EuclideanSpace.single k (1 : ℂ) := by
    intro j
    ext l
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  calc ∑ k, kerProj M i k * M k j = ∑ k, M k j * (K.starProjection (EuclideanSpace.single k 1)) i := by
        apply Finset.sum_congr rfl; intro k _; rw [mul_comm]; rfl
    _ = (K.starProjection (∑ k, M k j • EuclideanSpace.single k (1 : ℂ))) i := by
        simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
    _ = 0 := by rw [← hexp j, hcol j]; rfl

end L49

open L49

theorem solution {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (κ ŝ : ℝ) (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (b₀ : β)
    (UH : Matrix (β × (Fin 4 × ι)) (β × (Fin 4 × ι)) ℂ) (t : ℕ) (U : CompCircuit t)
    (hκ : 2 ≤ κ) (hŝ : 0 < ŝ) (hA : A.IsHermitian) (hAu : IsUnit A) (hA1 : specNorm A ≤ 1)
    (hAinv : specNorm A⁻¹ ≤ κ) (hb : ‖b‖ = 1)
    (hUH : IsHermBlockUnitary b₀ UH ((((alphaH κ)⁻¹ : ℝ) : ℂ) • auxH κ A)) :
    ∃ β' : ℝ,
      act (kerP κ A)
          (projZeroA t b₀
            (act (U.mat (prepWorkSB κ ŝ b₀) UH (reflAbout (inputE b))) (zeroA t b₀ (inputE b)))) =
        (β' : ℂ) • targetU κ A b := by
  set H := auxH κ A with hH_def
  have hH : H.IsHermitian := auxH_herm κ A hA
  set e := inputE b with he_def
  set e₀ : Fin 4 × ι → ℂ := WithLp.ofLp e with he₀
  have hUU : UH * UH = 1 := by
    have h1 := Matrix.mem_unitaryGroup_iff.mp hUH.1
    rwa [Matrix.star_eq_conjTranspose, hUH.2.1.eq] at h1
  have hblk : ∀ g g', UH (b₀, g) (b₀, g') = (((alphaH κ)⁻¹ : ℝ) : ℂ) * H g g' := by
    intro g g'
    rw [hUH.2.2 g g', Matrix.smul_apply, smul_eq_mul]
  -- the invariant holds initially
  have h0 : Inv H e₀ UH b₀ (WithLp.ofLp (zeroA t b₀ e)) := by
    intro τ s
    constructor
    · intro hs
      have : (fun q : β × (Fin 4 × ι) => WithLp.ofLp (zeroA t b₀ e) (((s, q.1), τ), q.2)) = 0 := by
        funext q
        simp only [zeroA, Pi.zero_apply]
        rw [if_neg]
        intro h
        have := congrArg (fun p => p.1.1) h
        simp only at this
        rcases hs with rfl | rfl <;> exact absurd this (by decide)
      show (fun q : β × (Fin 4 × ι) => WithLp.ofLp (zeroA t b₀ e) (((s, q.1), τ), q.2)) ∈ _
      rw [this]; exact Submodule.zero_mem _
    · intro hs
      constructor
      · intro b' hb'
        funext g
        show WithLp.ofLp (zeroA t b₀ e) (((s, b'), τ), g) = 0
        simp only [zeroA]
        rw [if_neg]
        intro h
        exact hb' (congrArg (fun p => p.1.2) h)
      · show (fun g => WithLp.ofLp (zeroA t b₀ e) (((s, b₀), τ), g)) ∈ _
        by_cases hst : ((s, b₀), τ) = ((0, b₀), zeroBits t)
        · have : (fun g => WithLp.ofLp (zeroA t b₀ e) (((s, b₀), τ), g)) = e₀ := by
            funext g; simp only [zeroA]; rw [if_pos hst]
          rw [this]; exact e_mem H e₀
        · have : (fun g => WithLp.ofLp (zeroA t b₀ e) (((s, b₀), τ), g)) = 0 := by
            funext g; simp only [zeroA, Pi.zero_apply]; rw [if_neg hst]
          rw [this]; exact Submodule.zero_mem _
  have hfin := circuit_inv H e₀ UH b₀ hH hUU _ hblk κ ŝ e rfl U _ h0
  have hslice := ((hfin (zeroBits t)) 0).2 (by decide) |>.2
  obtain ⟨c, hc⟩ := P_mem H e₀ (kerP κ A) (kerProj_mul H hH) hslice
  refine ⟨c * ‖act (kerP κ A) e‖, ?_⟩
  have hL : act (kerP κ A) (projZeroA t b₀ (act (U.mat (prepWorkSB κ ŝ b₀) UH (reflAbout e)) (zeroA t b₀ e))) =
      (c : ℂ) • act (kerP κ A) e := by
    unfold act projZeroA
    rw [← WithLp.toLp_smul]
    congr 1
  rw [hL]
  unfold targetU normalizedVec
  rw [smul_smul]
  by_cases hz : act (kerP κ A) e = 0
  · rw [hz]; simp
  · have hn : ‖act (kerP κ A) e‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [← he_def]
    congr 1
    push_cast
    field_simp
    rw [mul_div_assoc, div_self (by exact_mod_cast hn), mul_one]
