-- Prove2me | solution 1 for MayersQKD.rhoPrefix_entry
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:14:01.969436+00:00
-- url     : https://prove2.me/submissions/ced2ae14-cc4b-4a1e-bd55-49d054d2b92d

import Mathlib
import Definitions.hex_ad.hex_32.Def_MayersQKD_rhoX

open MayersBC MayersQKD

namespace P2M_6cf0a9b0

noncomputable def chi (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [chi, show (1 + 1 : ZMod 2) = 0 from rfl]

lemma chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

lemma neg_one_pow_val (v : ZMod 2) : (-1 : ℂ) ^ v.val = chi v := by
  rcases zmod2_cases v with rfl | rfl
  · simp [chi]
  · simp [chi, show (1 : ZMod 2).val = 1 from rfl]

lemma univ_zmod2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

lemma amp_overlap (t t' : Bool) (h : t ≠ t') (a b : ZMod 2) :
    ∑ x : ZMod 2, bb84Amp t' b x * (starRingEnd ℂ) (bb84Amp t a x) =
      chi (a * b) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [univ_zmod2, Finset.sum_pair zero_ne_one]
  cases t <;> cases t' <;> simp at h <;>
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [bb84Amp, neg_one_pow_val, chi, Complex.conj_ofReal, neg_div, one_div]

lemma overlap {N : ℕ} (θ₁ θ₂ : Bases N) (h : ∀ i, θ₁ i ≠ θ₂ i) (a b : Bits N) :
    inner ℂ (bb84State θ₁ a) (bb84State θ₂ b) =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ N * chi (a ⬝ᵥ b) := by
  simp only [PiLp.inner_apply, bb84State, RCLike.inner_apply, map_prod]
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (y : ZMod 2) =>
    bb84Amp (θ₂ i) (b i) y * (starRingEnd ℂ) (bb84Amp (θ₁ i) (a i) y))]
  simp only [amp_overlap _ _ (h _), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, dotProduct, chi_sum]
  ring

open Classical in
lemma chi_sum_sub {N : ℕ} (C : Submodule (ZMod 2) (Bits N)) [DecidablePred (· ∈ C)]
    (z : Bits N) :
    ∑ β ∈ Finset.univ.filter (fun β => β ∈ C), chi (z ⬝ᵥ β) =
      if (∀ β ∈ C, z ⬝ᵥ β = 0) then ((Finset.univ.filter (fun β => β ∈ C)).card : ℂ) else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro β hβ
    rw [h β (by simpa using hβ)]
    simp [chi]
  · push Not at h
    obtain ⟨w, hw, hzw⟩ := h
    set S := ∑ β ∈ Finset.univ.filter (fun β => β ∈ C), chi (z ⬝ᵥ β) with hSdef
    have hS : S = chi (z ⬝ᵥ w) * S := by
      calc S = ∑ β ∈ Finset.univ.filter (fun β => β ∈ C), chi (z ⬝ᵥ (β + w)) := by
            apply Finset.sum_nbij' (fun β => β - w) (fun β => β + w)
            · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
              exact C.sub_mem ha hw
            · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
              exact C.add_mem ha hw
            · intro a _; simp
            · intro a _; simp
            · intro a _; simp
        _ = ∑ β ∈ Finset.univ.filter (fun β => β ∈ C), chi (z ⬝ᵥ w) * chi (z ⬝ᵥ β) := by
            apply Finset.sum_congr rfl
            intro β _
            rw [dotProduct_add, chi_add, mul_comm]
        _ = chi (z ⬝ᵥ w) * S := by rw [hSdef, Finset.mul_sum]
    have hchi : chi (z ⬝ᵥ w) = -1 := by simp [chi, hzw]
    rw [hchi] at hS
    have h2 : (2 : ℂ) * S = 0 := by linear_combination hS
    rcases mul_eq_zero.mp h2 with h3 | h3
    · norm_num at h3
    · exact h3

end P2M_6cf0a9b0

open Classical in
open P2M_6cf0a9b0 in
theorem solution {N k : ℕ} (θ θhat : Bases N) (hθ : ∀ i, θhat i ≠ θ i)
    (bs : Fin k → Bits N) (hbs : LinearIndependent (ZMod 2) bs) (j : ℕ) (hj : j ≤ k)
    (α α' : Bits N) :
    matEntry θhat (rhoPrefix bs θ j) α α' =
      (1 / 2 : ℂ) ^ N * (if α + α' ∈ dualCode (prefixSpan bs j) then 1 else 0) := by
  set C := prefixSpan bs j with hC
  have h1 : matEntry θhat (rhoPrefix bs θ j) α α' = (1 / 2 : ℂ) ^ j *
      ∑ β ∈ Finset.univ.filter (fun β => β ∈ C),
        (inner ℂ (bb84State θ β) (bb84State θhat α') *
          inner ℂ (bb84State θhat α) (bb84State θ β)) := by
    simp only [matEntry, rhoPrefix, stateSum, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, InnerProductSpace.rankOne_apply, inner_smul_right, inner_sum,
      hC]
  rw [h1]
  simp only [overlap θ θhat (fun i => (hθ i).symm), overlap θhat θ hθ]
  set c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hc
  have hterm : ∀ β : Bits N, (c ^ N * chi (β ⬝ᵥ α')) * (c ^ N * chi (α ⬝ᵥ β)) =
      (c ^ N * c ^ N) * chi ((α + α') ⬝ᵥ β) := by
    intro β
    rw [add_dotProduct, chi_add, dotProduct_comm β α']
    ring
  simp only [hterm, ← Finset.mul_sum]
  rw [chi_sum_sub C (α + α')]
  have hcc : c ^ N * c ^ N = (1 / 2 : ℂ) ^ N := by
    rw [← mul_pow, hc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have hcard : ((Finset.univ.filter (fun β => β ∈ C)).card : ℂ) = 2 ^ j := by
    have e : ↥{i : Fin k | i.val < j} ≃ Fin j :=
      { toFun := fun i => ⟨i.1.val, i.2⟩
        invFun := fun a => ⟨⟨a.val, lt_of_lt_of_le a.2 hj⟩, a.2⟩
        left_inv := fun i => Subtype.ext (Fin.ext rfl)
        right_inv := fun a => Fin.ext rfl }
    have hli : LinearIndependent (ZMod 2) (fun i : ↥{i : Fin k | i.val < j} => bs i.1) :=
      hbs.comp (fun i : ↥{i : Fin k | i.val < j} => i.1) Subtype.val_injective
    have hspan : C = Submodule.span (ZMod 2)
        (Set.range (fun i : ↥{i : Fin k | i.val < j} => bs i.1)) := by
      rw [hC, prefixSpan, Set.image_eq_range]
    have hfin : Module.finrank (ZMod 2) C = j := by
      rw [hspan, finrank_span_eq_card hli, Fintype.card_congr e, Fintype.card_fin]
    have h2 : (Finset.univ.filter (fun β => β ∈ C)).card = Fintype.card C := by
      rw [Fintype.card_subtype]
    have h3 : Fintype.card C = 2 ^ Module.finrank (ZMod 2) C := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    rw [h2, h3, hfin]
    push_cast
    ring
  have hdual : (α + α' ∈ dualCode C) ↔ (∀ β ∈ C, (α + α') ⬝ᵥ β = 0) := Iff.rfl
  by_cases hP : ∀ β ∈ C, (α + α') ⬝ᵥ β = 0
  · rw [if_pos hP, if_pos (hdual.mpr hP), hcard, hcc]
    have h2j : (1 / 2 : ℂ) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((1 / 2 : ℂ) ^ N) * h2j
  · rw [if_neg hP, if_neg (fun h' => hP (hdual.mp h'))]
    simp
