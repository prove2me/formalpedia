-- Prove2me | solution 1 for GaussRepeaterNoGo.capacity_le_of_record_filter_simulations
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T07:34:23.967353+00:00
-- url     : https://prove2.me/submissions/84dba45d-3ca1-412f-b340-78c03d0e875c

import Mathlib
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity
import Theorems.hex_0f.hex_9d.Thm_GaussRepeaterNoGo_forward_record_overlap

open MeasureTheory
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)
open scoped ENNReal NNReal

namespace GaussRepeaterNoGo
theorem capacity_le_of_code_transfer {N K L : ℕ}
    (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (S : (Fin L → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (transfer : ∀ ε > 0, ∃ δ > 0, ∀ n d, IsCode R n d δ → IsCode S n d ε) :
    quantumCapacity R ≤ quantumCapacity S := by
  unfold quantumCapacity
  apply iSup_le
  intro q
  apply iSup_le
  intro hq
  have hs : IsAchievableRate S q := by
    intro ε hε α hα
    obtain ⟨δ,hδ,htransfer⟩ := transfer ε hε
    obtain ⟨n₀,hn₀⟩ := hq δ hδ α hα
    refine ⟨n₀,fun n hn => ?_⟩
    obtain ⟨d,hr, hc⟩ := hn₀ n hn
    exact ⟨d,hr,htransfer n d hc⟩
  exact le_iSup_of_le q (le_iSup_of_le hs le_rfl)


end GaussRepeaterNoGo

open MeasureTheory
open scoped ENNReal NNReal
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

namespace GaussRepeaterNoGo

private theorem code_dim_pos {N K n d : ℕ} {δ : ℝ}
    {R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N)}
    (hδ : δ < 1) (h : IsCode R n d δ) : 0 < d := by
  by_contra! hd
  have hz : d = 0 := Nat.eq_zero_of_le_zero hd
  subst d
  obtain ⟨E,P,D,_,_,_,_,hf⟩ := h
  simp [entFidelity] at hf
  linarith

/-- Conditional polar-filter simulations of arbitrary block codes suffice for the unassisted capacity bound.
The simulation hypotheses concern only individual records. The postselected encoder maps need no
joint measurable choice once the original record probability and fidelity are measurable. -/
theorem _root_.solution {N K L : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (S : (Fin L → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (simulate : ∀ n d δ, 0 < d → 0 < δ → δ < 1 → IsCode R n d δ →
      ∃ (p f : (Fin n → Fin K → ℝ) → ℝ)
        (a : (Fin n → Fin K → ℝ) → Fin d → E) (h : (Fin n → Fin K → ℝ) → Fin d → ℝ),
        Integrable p ∧ Integrable f ∧ (∫ x, p x) = 1 ∧ 1 - δ ≤ ∫ x, f x ∧
        (∀ᵐ x, 0 ≤ p x ∧ (p x = 0 → f x ≤ 0)) ∧
        (∀ᵐ x, (∀ i, ‖a x i‖ ≤ 1) ∧ (∀ i, 0 ≤ h x i) ∧ (∑ i, (h x i)^2 = (d : ℝ)) ∧
          f x ≤ p x * (‖∑ i, h x i • a x i‖ / d)^2) ∧
        (∀ x, 0 < p x → ∀ ε > 0, (1 - ε) * (d : ℝ)^2 ≤ ‖∑ i, a x i‖^2 → IsCode S n d ε)) :
    quantumCapacity R ≤ quantumCapacity S := by
  apply capacity_le_of_code_transfer R S
  intro ε hε
  let e := min ε 1
  have he₀ : 0 < e := lt_min hε zero_lt_one
  have he₁ : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  let δ := e^2 / 100
  have hδ₀ : 0 < δ := div_pos (sq_pos_of_pos he₀) (by norm_num)
  have heSq : e^2 ≤ e := by nlinarith only [mul_nonneg he₀.le (sub_nonneg.mpr he₁)]
  have hδe : δ ≤ e / 100 := div_le_div_of_nonneg_right heSq (by norm_num)
  have hδ₁ : δ < 1 := by linarith only [hδe,he₁]
  refine ⟨δ,hδ₀,?_⟩
  intro n d hc
  have hd := code_dim_pos hδ₁ hc
  obtain ⟨p,f,a,h,hp,hf,hProb,hAvg,hBranch,hData,hDecode⟩ := simulate n d δ hd hδ₀ hδ₁ hc
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hData' : ∀ᵐ x, (∀ i, ‖a x i‖ ≤ 1) ∧ (∀ i, 0 ≤ h x i) ∧
      (∑ i, h x i ^ 2 = (Fintype.card (Fin d) : ℝ)) ∧
      f x ≤ p x * (‖∑ i, h x i • a x i‖ / (Fintype.card (Fin d) : ℝ)) ^ 2 := by
    simpa only [Fintype.card_fin] using hData
  have h2δ : 2 * δ ≤ 1 := by linarith only [hδe,he₁]
  have havg : 1 - 2 * δ < ∫ x, f x := by linarith only [hAvg,hδ₀]
  obtain ⟨x,hpx,hOver⟩ := forward_record_overlap (2 * δ) (by positivity) h2δ p f a h hp hf hProb havg hBranch hData'
  have HS : Real.sqrt (2 * (2 * δ)) = e / 5 := by
    have heForm : 2 * (2 * δ) = (e / 5)^2 := by dsimp [δ]; ring
    rw [heForm, Real.sqrt_sq (by positivity)]
  simp only [Fintype.card_fin, HS] at hOver
  have hh : 1 - e / 2 ≤ 1 - 2 * δ - e / 5 := by linarith only [hδe,he₀]
  have hAmp : (1 - e / 2) * (d : ℝ) ≤ ‖∑ i, a x i‖ :=
    (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg d)).trans hOver
  have hAmp₀ : 0 ≤ (1 - e / 2) * (d : ℝ) := mul_nonneg (by linarith only [he₁]) (Nat.cast_nonneg d)
  have hSq := (sq_le_sq₀ hAmp₀ (norm_nonneg _)).mpr hAmp
  rw [mul_pow] at hSq
  have hErr : 1 - ε ≤ (1 - e / 2)^2 := by nlinarith only [sq_nonneg (e/2),heε]
  exact hDecode x hpx ε hε ((mul_le_mul_of_nonneg_right hErr (sq_nonneg _)).trans hSq)

end GaussRepeaterNoGo

