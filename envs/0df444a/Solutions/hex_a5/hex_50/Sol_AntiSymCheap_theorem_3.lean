-- Prove2me | solution 1 for AntiSymCheap.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:44:12.918106+00:00
-- url     : https://prove2.me/submissions/5ab35604-3e6e-4f4f-8460-ffc3b179e06c

import Mathlib
import Definitions.hex_1b.hex_c4.Def_AntiSymCheap_Algorithms
import Theorems.hex_6a.hex_ad.Thm_AntiSymCheap_lemma_1

noncomputable section

open scoped Matrix BigOperators

open AntiSymCheap
open QAlgorithms QAlgorithms.Schur

set_option linter.unusedSectionVars false

section aux

variable {d n : ℕ}

private lemma permOp_apply' (σ : Equiv.Perm (Fin n)) (y x : Fin n → Fin d) :
    permOp d n σ y x = if y = x ∘ σ.symm then 1 else 0 := rfl

private lemma permOp_mul' (σ τ : Equiv.Perm (Fin n)) :
    permOp d n σ * permOp d n τ = permOp d n (σ * τ) := by
  ext y x
  rw [Matrix.mul_apply]
  simp only [permOp_apply']
  rw [Finset.sum_eq_single (x ∘ τ.symm)]
  · have e : (x ∘ ⇑τ.symm) ∘ ⇑σ.symm = x ∘ ⇑(σ * τ).symm := by
      funext a
      simp [Equiv.Perm.mul_def, Equiv.symm_trans_apply]
    simp only [if_true, mul_one, e]
  · intro z _ hz
    simp [hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma permOp_one' : permOp d n 1 = 1 := by
  ext y x
  rw [permOp_apply', Matrix.one_apply]
  have e : x ∘ ⇑(1 : Equiv.Perm (Fin n)).symm = x := by
    funext a
    rfl
  rw [e]

private lemma permOp_conjTranspose' (σ : Equiv.Perm (Fin n)) :
    (permOp d n σ)ᴴ = permOp d n σ⁻¹ := by
  ext y x
  rw [Matrix.conjTranspose_apply, permOp_apply', permOp_apply']
  have hiff : (x = y ∘ σ.symm) ↔ (y = x ∘ (σ⁻¹).symm) := by
    constructor
    · rintro rfl
      funext a
      simp [Equiv.Perm.inv_def]
    · rintro rfl
      funext a
      simp [Equiv.Perm.inv_def]
  by_cases h : x = y ∘ σ.symm
  · rw [if_pos h, if_pos (hiff.1 h)]
    simp
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]
    simp

private lemma mem_fix' {S : Finset (Fin n)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ fixingOutside S ↔ ∀ i, i ∉ S → σ i = i := by
  simp [fixingOutside]

private lemma fix_mul' {S : Finset (Fin n)} {σ τ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ fixingOutside S) (hτ : τ ∈ fixingOutside S) : σ * τ ∈ fixingOutside S := by
  rw [mem_fix'] at *
  intro i hi
  rw [Equiv.Perm.mul_apply, hτ i hi, hσ i hi]

private lemma fix_inv' {S : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ fixingOutside S) : σ⁻¹ ∈ fixingOutside S := by
  rw [mem_fix'] at *
  intro i hi
  rw [Equiv.Perm.inv_eq_iff_eq]
  exact (hσ i hi).symm

private lemma card_fix' (S : Finset (Fin n)) :
    (fixingOutside S).card = S.card.factorial := by
  classical
  have hset : fixingOutside S = Finset.univ.map
      ⟨(Equiv.Perm.ofSubtype : Equiv.Perm {x // x ∈ S} → Equiv.Perm (Fin n)),
        Equiv.Perm.ofSubtype_injective⟩ := by
    ext σ
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    rw [mem_fix']
    constructor
    · intro h
      have h1 : ∀ x, σ x ∈ S ↔ x ∈ S := by
        intro x
        by_cases hx : x ∈ S
        · simp only [hx, iff_true]
          by_contra hσx
          have e : σ x = x := σ.injective (h (σ x) hσx)
          rw [e] at hσx
          exact hσx hx
        · simp [h x hx, hx]
      refine ⟨σ.subtypePerm h1, ?_⟩
      exact Equiv.Perm.ofSubtype_subtypePerm h1
        (fun x hx => by
          by_contra hxS
          exact hx (h x hxS))
    · rintro ⟨f, rfl⟩ i hi
      exact Equiv.Perm.ofSubtype_apply_of_not_mem f hi
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_perm, Fintype.card_coe]

private lemma signC_mul' (σ τ : Equiv.Perm (Fin n)) : signC (σ * τ) = signC σ * signC τ := by
  simp [signC, Equiv.Perm.sign_mul]

private lemma signC_inv' (σ : Equiv.Perm (Fin n)) : signC σ⁻¹ = signC σ := by
  simp [signC, Equiv.Perm.sign_inv]

private lemma signC_mul_self' (σ : Equiv.Perm (Fin n)) : signC σ * signC σ = 1 := by
  unfold signC
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

private lemma signC_star' (σ : Equiv.Perm (Fin n)) : star (signC σ) = signC σ := by
  simp [signC]

private lemma permOp_mul_anti' (S : Finset (Fin n)) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ fixingOutside S) :
    permOp d n σ * antiProjOn d S = signC σ • antiProjOn d S := by
  unfold antiProjOn
  rw [Matrix.mul_smul, Finset.mul_sum, smul_comm]
  congr 1
  simp_rw [Matrix.mul_smul, permOp_mul']
  rw [Finset.smul_sum]
  apply Finset.sum_nbij' (fun τ => σ * τ) (fun τ => σ⁻¹ * τ)
  · intro τ hτ
    exact fix_mul' hσ hτ
  · intro τ hτ
    exact fix_mul' (fix_inv' hσ) hτ
  · intro τ _
    simp [← mul_assoc]
  · intro τ _
    simp [← mul_assoc]
  · intro τ _
    rw [signC_mul', smul_smul, ← mul_assoc, signC_mul_self', one_mul]

private lemma anti_mul_anti' {S S' : Finset (Fin n)} (h : S ⊆ S') :
    antiProjOn d S * antiProjOn d S' = antiProjOn d S' := by
  have e : antiProjOn d S = ((S.card.factorial : ℂ)⁻¹) •
      ∑ σ ∈ fixingOutside S, signC σ • permOp d n σ := rfl
  rw [e, Matrix.smul_mul, Finset.sum_mul]
  have hterm : ∀ σ ∈ fixingOutside S,
      signC σ • permOp d n σ * antiProjOn d S' = antiProjOn d S' := by
    intro σ hσ
    have hσ' : σ ∈ fixingOutside S' := by
      rw [mem_fix'] at hσ ⊢
      intro i hi
      exact hσ i (fun hiS => hi (h hiS))
    rw [Matrix.smul_mul, permOp_mul_anti' S' hσ', smul_smul, signC_mul_self', one_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_fix', ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_smul]

private lemma anti_conjTranspose' (S : Finset (Fin n)) :
    (antiProjOn d S)ᴴ = antiProjOn d S := by
  unfold antiProjOn
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp_rw [Matrix.conjTranspose_smul, permOp_conjTranspose']
  have hc : star ((S.card.factorial : ℂ)⁻¹) = (S.card.factorial : ℂ)⁻¹ := by simp
  rw [hc]
  congr 1
  apply Finset.sum_nbij' (fun σ => σ⁻¹) (fun σ => σ⁻¹)
  · intro σ hσ
    exact fix_inv' hσ
  · intro σ hσ
    exact fix_inv' hσ
  · intro σ _
    simp
  · intro σ _
    simp
  · intro σ _
    rw [signC_star', signC_inv']

end aux

theorem solution (d k : ℕ) (W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hW : IsUniformPrep k W) (ψ : Vec d (k + 1)) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hanti : antiProj d (k + 1) k *ᵥ ψ = ψ) :
    let P := antiProj d (k + 1) (k + 1)
    let s := growthSucc d W Fin.castSucc (Fin.last k) *ᵥ ψ
    (s = P *ᵥ ψ ∧ star s ⬝ᵥ s = star ψ ⬝ᵥ (P *ᵥ ψ) ∧ P *ᵥ s = s) ∧
      (∀ c, growthFail d W Fin.castSucc (Fin.last k) c *ᵥ ψ = W c 0 • ((1 - P) *ᵥ ψ)) ∧
      antiProj d (k + 1) k *ᵥ ((1 - P) *ᵥ ψ) = (1 - P) *ᵥ ψ  := by
  intro P s
  have hPP : P * P = P := anti_mul_anti' (subset_refl _)
  have hPH : Pᴴ = P := anti_conjTranspose' _
  have hsub : firstK (k + 1) k ⊆ firstK (k + 1) (k + 1) := by
    intro i hi
    simp only [firstK, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have hkP : antiProj d (k + 1) k * P = P := anti_mul_anti' hsub
  have hlast : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
  -- the weights `|W e 0|^2 = 1/(k+1)`
  have hw : ∀ e, star (W e 0) * W e 0 = ((k + 1 : ℕ) : ℂ)⁻¹ := by
    intro e
    rw [hW.2 e, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    ring
  -- the control blocks
  have hU0 : ctrlBlock d (Fin.castSucc : Fin k → Fin (k + 1)) (Fin.last k) 0 = 1 := by
    simp [ctrlBlock]
  have hUs : ∀ i : Fin k, ctrlBlock d (Fin.castSucc : Fin k → Fin (k + 1)) (Fin.last k) i.succ =
      -transOp d (k + 1) (Fin.castSucc i) (Fin.last k) := by
    intro i
    rw [ctrlBlock, dif_neg (by simp)]
    congr 3
  have hT : ∑ i ∈ firstK (k + 1) k, transOp d (k + 1) i ⟨k, by omega⟩ =
      ∑ i : Fin k, transOp d (k + 1) (Fin.castSucc i) (Fin.last k) := by
    rw [hlast, firstK, Finset.sum_filter, Fin.sum_univ_castSucc]
    simp
  have hsumU : ∑ e, ctrlBlock d (Fin.castSucc : Fin k → Fin (k + 1)) (Fin.last k) e =
      1 - ∑ i ∈ firstK (k + 1) k, transOp d (k + 1) i ⟨k, by omega⟩ := by
    rw [Fin.sum_univ_succ, hU0, hT]
    simp only [hUs, Finset.sum_neg_distrib]
    abel
  have hG : growthSucc d W Fin.castSucc (Fin.last k) =
      ((k + 1 : ℕ) : ℂ)⁻¹ • (1 - ∑ i ∈ firstK (k + 1) k, transOp d (k + 1) i ⟨k, by omega⟩) := by
    rw [← hsumU, Finset.smul_sum]
    unfold growthSucc growthBranch
    simp only [hw]
  have hGP : growthSucc d W Fin.castSucc (Fin.last k) * antiProj d (k + 1) k = P := by
    rw [hG, Matrix.smul_mul, (lemma_1 d (k + 1) k le_rfl).1, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)), one_smul]
  have hs : s = P *ᵥ ψ := by
    show growthSucc d W Fin.castSucc (Fin.last k) *ᵥ ψ = P *ᵥ ψ
    conv_lhs => rw [← hanti]
    rw [Matrix.mulVec_mulVec, hGP]
  -- control blocks square to one and fix `P`
  have hU2 : ∀ c, ctrlBlock d (Fin.castSucc : Fin k → Fin (k + 1)) (Fin.last k) c *
      ctrlBlock d (Fin.castSucc : Fin k → Fin (k + 1)) (Fin.last k) c = 1 := by
    intro c
    unfold ctrlBlock
    split_ifs with hc
    · simp
    · rw [neg_mul_neg, transOp, permOp_mul', Equiv.swap_mul_self, permOp_one']
  have hUP : ∀ c, ctrlBlock d (Fin.castSucc : Fin k → Fin (k + 1)) (Fin.last k) c * P = P := by
    intro c
    unfold ctrlBlock
    split_ifs with hc
    · simp
    · have hne : Fin.castSucc (⟨c.val - 1, by have := c.isLt; omega⟩ : Fin k) ≠ Fin.last k :=
        Fin.castSucc_ne_last _
      have hmem : Equiv.swap (Fin.castSucc (⟨c.val - 1, by have := c.isLt; omega⟩ : Fin k))
          (Fin.last k) ∈ fixingOutside (firstK (k + 1) (k + 1)) := by
        rw [mem_fix']
        intro i hi
        exfalso
        apply hi
        simp only [firstK, Finset.mem_filter, Finset.mem_univ, true_and]
        exact i.isLt
      rw [neg_mul, transOp]
      show -(permOp d (k + 1) _ * antiProjOn d (firstK (k + 1) (k + 1))) = P
      rw [permOp_mul_anti' _ hmem]
      have hsg : signC (Equiv.swap (Fin.castSucc (⟨c.val - 1, by have := c.isLt; omega⟩ : Fin k))
          (Fin.last k)) = -1 := by
        rw [signC, Equiv.Perm.sign_swap hne]
        simp
      rw [hsg, neg_smul, one_smul, neg_neg]
      rfl
  -- unitarity of `W`
  have hWW : W * star W = 1 := Matrix.mem_unitaryGroup_iff.1 hW.1
  have hsumW : ∀ c, ∑ b, W c b • growthBranch d W (Fin.castSucc : Fin k → Fin (k + 1))
      (Fin.last k) b = W c 0 • ctrlBlock d (Fin.castSucc : Fin k → Fin (k + 1)) (Fin.last k) c := by
    intro c
    simp only [growthBranch, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hterm : ∀ e, ∑ b, (W c b * (star (W e b) * W e 0)) •
        ctrlBlock d (Fin.castSucc : Fin k → Fin (k + 1)) (Fin.last k) e =
        ((W * star W) c e * W e 0) •
          ctrlBlock d (Fin.castSucc : Fin k → Fin (k + 1)) (Fin.last k) e := by
      intro e
      rw [← Finset.sum_smul]
      congr 1
      rw [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      rw [Matrix.star_apply]
      ring
    simp_rw [hterm, hWW, Matrix.one_apply, ite_mul, one_mul, zero_mul, ite_smul, zero_smul]
    simp
  have hfail : ∀ c, growthFail d W Fin.castSucc (Fin.last k) c =
      W c 0 • (1 - ctrlBlock d (Fin.castSucc : Fin k → Fin (k + 1)) (Fin.last k) c *
        growthSucc d W Fin.castSucc (Fin.last k)) := by
    intro c
    unfold growthFail
    rw [Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ _), hsumW c]
    unfold growthSucc
    rw [← smul_sub, Matrix.mul_smul, Matrix.mul_sub, hU2 c]
  refine ⟨⟨hs, ?_, ?_⟩, ?_, ?_⟩
  · rw [hs, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hPH, hPP]
  · rw [hs, Matrix.mulVec_mulVec, hPP]
  · intro c
    have hs' : growthSucc d W Fin.castSucc (Fin.last k) *ᵥ ψ = P *ᵥ ψ := hs
    rw [hfail c, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hs', Matrix.mulVec_mulVec, hUP c, Matrix.sub_mulVec,
      Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hkP, Matrix.sub_mulVec, hanti,
      Matrix.sub_mulVec, Matrix.one_mulVec]
