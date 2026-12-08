-- Prove2me | solution 1 for MaskingHardness.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:30:52.059049+00:00
-- url     : https://prove2.me/submissions/5d5becbe-c61f-4bc4-870c-1e8874566919

import Mathlib
import Definitions.hex_84.hex_fd.Def_MaskingHardness_IsConvConcConj
import Definitions.hex_56.hex_1d.Def_MaskingHardness_centered
import Definitions.hex_f7.hex_fc.Def_MaskingHardness_shiftH

set_option autoImplicit false

namespace MHA1
open MaskingHardness

lemma sub_add (x : EReal) (c : ℝ) : x - (c : EReal) + (c : EReal) = x := by
  induction x using EReal.rec with
  | bot => simp
  | coe r => norm_cast; ring
  | top => simp

lemma add_sub (x : EReal) (c : ℝ) : x + (c : EReal) - (c : EReal) = x := by
  induction x using EReal.rec with
  | bot => simp
  | coe r => norm_cast; ring
  | top => simp

lemma sub_ne_top (x : EReal) (c : ℝ) (hx : x ≠ ⊤) : x - (c : EReal) ≠ ⊤ := by
  induction x using EReal.rec with
  | bot => simp
  | coe r => norm_cast; exact EReal.coe_ne_top _
  | top => exact absurd rfl hx

lemma sub_add' (x : EReal) (m y : ℝ) :
    x - ((-m : ℝ) : EReal) + ((y - m : ℝ) : EReal) = x + (y : EReal) := by
  induction x using EReal.rec with
  | bot => simp
  | coe r => norm_cast; ring
  | top => simp only [EReal.top_sub_coe, EReal.top_add_coe]

lemma sub_sub' (x : EReal) (p q : ℝ) :
    x - ((p + q : ℝ) : EReal) = x - (p : EReal) - (q : EReal) := by
  induction x using EReal.rec with
  | bot => simp
  | coe r => norm_cast; ring
  | top => simp only [EReal.top_sub_coe]

lemma iSup_sub {ι : Type*} (t : ι → EReal) (c : ℝ) :
    (⨆ w, t w) - (c : EReal) = ⨆ w, (t w - (c : EReal)) := by
  apply le_antisymm
  · have h1 : (⨆ w, t w) ≤ (⨆ w, (t w - (c : EReal))) + (c : EReal) := by
      refine iSup_le fun w => ?_
      calc t w = t w - (c : EReal) + (c : EReal) := (sub_add _ _).symm
        _ ≤ (⨆ w, (t w - (c : EReal))) + (c : EReal) :=
            add_le_add (le_iSup (fun w => t w - (c : EReal)) w) le_rfl
    calc (⨆ w, t w) - (c : EReal) ≤ (⨆ w, (t w - (c : EReal))) + (c : EReal) - (c : EReal) :=
          EReal.sub_le_sub h1 le_rfl
      _ = _ := add_sub _ _
  · exact iSup_le fun w => EReal.sub_le_sub (le_iSup t w) le_rfl


section main
variable {k : ℕ}

lemma dot_add_const (a w : Fin k → ℝ) (c : ℝ) (hw : ∑ i, w i = 1) :
    (fun i => a i + c) ⬝ᵥ w = a ⬝ᵥ w + c := by
  simp only [dotProduct, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hw, mul_one]

lemma centered_eq (a : Fin k → ℝ) : centered a = fun i => a i + -((∑ j, a j) / k) := by
  funext i
  simp [centered, sub_eq_add_neg]

lemma dot_centered (a w : Fin k → ℝ) (hw : ∑ i, w i = 1) :
    centered a ⬝ᵥ w = a ⬝ᵥ w - (∑ j, a j) / k := by
  rw [centered_eq, dot_add_const a w _ hw]; ring

lemma dot_shift (hk : 0 < k) (a b : Fin k → ℝ) :
    a ⬝ᵥ b = a ⬝ᵥ (b + fun _ => (k : ℝ)⁻¹) - (∑ j, a j) / k := by
  simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

lemma sum_shift (hk : 0 < k) (b : Fin k → ℝ) :
    ∑ i, (b + fun _ => (k : ℝ)⁻¹ : Fin k → ℝ) i = ∑ i, b i + 1 := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_inv_cancel₀ hk']

open Classical in
lemma main (hk : 0 < k) (g : (Fin k → ℝ) → ℝ) (H : (Fin k → ℝ) → EReal)
    (hdom : ∀ z, z ∉ stdSimplex ℝ (Fin k) → H z = ⊥)
    (hgh : IsConvConcConj (fun a => ((g a : ℝ) : EReal)) H) :
    IsConvConcConj (fun a => ((g (centered a) : ℝ) : EReal))
      (fun b => if (b + fun _ => (k : ℝ)⁻¹) ∈ stdSimplex ℝ (Fin k) then
        H (b + fun _ => (k : ℝ)⁻¹) else ⊥) := by
  classical
  obtain ⟨hG0, hH0, -, -, hHtop, hHex⟩ := hgh
  have hG : ∀ a : Fin k → ℝ, ((g a : ℝ) : EReal) = ⨆ b, H b - ((a ⬝ᵥ b : ℝ) : EReal) := hG0
  have hH : ∀ b : Fin k → ℝ, H b = ⨅ a, ((g a : ℝ) : EReal) + ((a ⬝ᵥ b : ℝ) : EReal) := hH0
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  -- shift invariance of g
  have shift : ∀ (a : Fin k → ℝ) (c : ℝ), g (fun i => a i + c) = g a - c := by
    intro a c
    have h1 := hG (fun i => a i + c)
    have h2 : ∀ w, H w - (((fun i => a i + c) ⬝ᵥ w : ℝ) : EReal) =
        H w - ((a ⬝ᵥ w : ℝ) : EReal) - (c : EReal) := by
      intro w
      by_cases hw : w ∈ stdSimplex ℝ (Fin k)
      · rw [dot_add_const a w c hw.2, sub_sub']
      · rw [hdom w hw]; simp
    simp only [h2] at h1
    rw [← iSup_sub, ← hG a] at h1
    have h3 : ((g (fun i => a i + c) : ℝ) : EReal) = ((g a : ℝ) : EReal) - (c : EReal) := h1
    exact_mod_cast h3
  have gc : ∀ a : Fin k → ℝ, g (centered a) = g a + (∑ j, a j) / k := by
    intro a
    rw [centered_eq, shift]; ring
  refine ⟨?_, ?_, fun a => EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩, ?_, ?_⟩
  · -- g₁ = sup
    intro a
    show ((g (centered a) : ℝ) : EReal) = ⨆ b, (if (b + fun _ => (k : ℝ)⁻¹) ∈ stdSimplex ℝ (Fin k)
      then H (b + fun _ => (k : ℝ)⁻¹) else ⊥) - ((a ⬝ᵥ b : ℝ) : EReal)
    rw [hG (centered a)]
    apply le_antisymm
    · refine iSup_le fun w => ?_
      by_cases hw : w ∈ stdSimplex ℝ (Fin k)
      · have e : (w - fun _ => (k : ℝ)⁻¹) + (fun _ => (k : ℝ)⁻¹) = w := by
          funext i; simp
        refine le_trans (le_of_eq ?_) (le_iSup _ (w - fun _ => (k : ℝ)⁻¹))
        simp only [e, if_pos hw]
        rw [dot_centered a w hw.2, dot_shift hk a (w - fun _ => (k : ℝ)⁻¹), e]
      · rw [hdom w hw]; simp
    · refine iSup_le fun b => ?_
      by_cases hz : (b + fun _ => (k : ℝ)⁻¹) ∈ stdSimplex ℝ (Fin k)
      · simp only [if_pos hz]
        refine le_trans (le_of_eq ?_) (le_iSup _ (b + fun _ => (k : ℝ)⁻¹))
        rw [dot_centered a _ hz.2, dot_shift hk a b]
      · simp only [if_neg hz]; simp
  · -- h₁ = inf
    intro b
    by_cases hs : ∑ i, (b + fun _ => (k : ℝ)⁻¹ : Fin k → ℝ) i = 1
    · -- the infimum equals `H z`
      have hval : (if (b + fun _ => (k : ℝ)⁻¹) ∈ stdSimplex ℝ (Fin k) then
          H (b + fun _ => (k : ℝ)⁻¹) else ⊥) = H (b + fun _ => (k : ℝ)⁻¹) := by
        split_ifs with hz
        · rfl
        · exact (hdom _ hz).symm
      show (if (b + fun _ => (k : ℝ)⁻¹) ∈ stdSimplex ℝ (Fin k) then
          H (b + fun _ => (k : ℝ)⁻¹) else ⊥) =
        ⨅ a, ((g (centered a) : ℝ) : EReal) + ((a ⬝ᵥ b : ℝ) : EReal)
      rw [hval, hH]
      apply le_antisymm
      · refine le_iInf fun a => ?_
        refine le_trans (iInf_le _ (centered a)) (le_of_eq ?_)
        rw [dot_centered a _ hs, ← dot_shift hk a b]
      · refine le_iInf fun a => ?_
        refine le_trans (iInf_le _ a) (le_of_eq ?_)
        show ((g (centered a) : ℝ) : EReal) + ((a ⬝ᵥ b : ℝ) : EReal) = _
        rw [gc a, dot_shift hk a b]
        norm_cast
        ring
    · -- the infimum is `⊥`
      have hz : (b + fun _ => (k : ℝ)⁻¹) ∉ stdSimplex ℝ (Fin k) := fun hz => hs hz.2
      show (if (b + fun _ => (k : ℝ)⁻¹) ∈ stdSimplex ℝ (Fin k) then
          H (b + fun _ => (k : ℝ)⁻¹) else ⊥) =
        ⨅ a, ((g (centered a) : ℝ) : EReal) + ((a ⬝ᵥ b : ℝ) : EReal)
      rw [if_neg hz]
      symm
      rw [EReal.eq_bot_iff_forall_lt]
      intro y
      have hsb : ∑ i, b i ≠ 0 := by
        intro h0
        apply hs
        rw [sum_shift hk, h0, zero_add]
      set t : ℝ := (y - 1 - g (centered 0)) / ∑ i, b i with ht
      refine lt_of_le_of_lt (iInf_le _ (fun _ => t)) ?_
      have hc : centered (fun _ : Fin k => t) = centered 0 := by
        funext i
        simp only [centered, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Pi.zero_apply, Finset.sum_const_zero, zero_div, sub_zero]
        field_simp
        ring
      have hd : (fun _ : Fin k => t) ⬝ᵥ b = y - 1 - g (centered 0) := by
        simp only [dotProduct, ← Finset.mul_sum]
        rw [ht, div_mul_cancel₀ _ hsb]
      show ((g (centered fun _ => t) : ℝ) : EReal) + (((fun _ : Fin k => t) ⬝ᵥ b : ℝ) : EReal) < _
      rw [hc, hd]
      norm_cast
      linarith
  · intro b
    show (if (b + fun _ => (k : ℝ)⁻¹) ∈ stdSimplex ℝ (Fin k) then
        H (b + fun _ => (k : ℝ)⁻¹) else ⊥) ≠ ⊤
    split_ifs
    · exact hHtop _
    · exact bot_ne_top
  · obtain ⟨z, hz⟩ := hHex
    have hzΔ : z ∈ stdSimplex ℝ (Fin k) := by
      by_contra hcon
      exact hz (hdom z hcon)
    refine ⟨z - fun _ => (k : ℝ)⁻¹, ?_⟩
    have e : (z - fun _ => (k : ℝ)⁻¹) + (fun _ => (k : ℝ)⁻¹) = z := by
      funext i; simp
    show (if ((z - fun _ => (k : ℝ)⁻¹) + fun _ => (k : ℝ)⁻¹) ∈ stdSimplex ℝ (Fin k) then
        H ((z - fun _ => (k : ℝ)⁻¹) + fun _ => (k : ℝ)⁻¹) else ⊥) ≠ ⊥
    rw [e, if_pos hzΔ]
    exact hz

end main
end MHA1

open MaskingHardness in
theorem solution {k : ℕ} (g : Fin k → (Fin k → ℝ) → ℝ) (h : Fin k → (Fin k → ℝ) → EReal)
    (hdom : ∀ y z, z ∉ stdSimplex ℝ (Fin k) → h y z = ⊥)
    (hgh : ∀ y, IsConvConcConj (fun a => ((g y a : ℝ) : EReal)) (h y)) :
    ∀ y, IsConvConcConj (fun a => ((g y (centered a) : ℝ) : EReal)) (shiftH h y) := by
  intro y
  have hk : 0 < k := Fin.pos y
  have := MHA1.main hk (g y) (h y) (hdom y) (hgh y)
  convert this using 2
  unfold shiftH
  congr
