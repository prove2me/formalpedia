-- Prove2me | solution 1 for FluidGreedyMatching.CliqueBomb.fl_limDrift_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:02:08.33175+00:00
-- url     : https://prove2.me/submissions/6a0b71eb-2873-4703-8733-e4d24af0952e

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

open FluidGreedyMatching.CliqueBomb

namespace FLHelp_lipschitz

/-- Lipschitz with some constant and bounded on the box. -/
def LBx (e : ℝ) (f : Vec 8 → ℝ) : Prop :=
  ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧
    (∀ z z', inBox e z → inBox e z' → |f z - f z'| ≤ L * ‖z - z'‖) ∧
    ∀ z, inBox e z → |f z| ≤ M

variable {e : ℝ}

theorem lbx_coord (i : Fin 8) : LBx e (fun z => z i) := by
  refine ⟨1, 3, zero_le_one, by norm_num, fun z z' _ _ => ?_, fun z hz => ?_⟩
  · rw [one_mul]
    have := norm_le_pi_norm (z - z') i
    simpa [Real.norm_eq_abs] using this
  · have := hz.1 i
    rw [abs_le]; constructor <;> linarith [this.1, this.2]

theorem lbx_const (c : ℝ) : LBx e (fun _ => c) :=
  ⟨0, |c|, le_refl _, abs_nonneg _, fun _ _ _ _ => by simp, fun _ _ => le_refl _⟩

theorem lbx_add {f g : Vec 8 → ℝ} (hf : LBx e f) (hg : LBx e g) :
    LBx e (fun z => f z + g z) := by
  obtain ⟨L1, M1, hL1, hM1, h1, b1⟩ := hf
  obtain ⟨L2, M2, hL2, hM2, h2, b2⟩ := hg
  refine ⟨L1 + L2, M1 + M2, by positivity, by positivity, fun z z' hz hz' => ?_, fun z hz => ?_⟩
  · have := h1 z z' hz hz'; have := h2 z z' hz hz'
    calc |f z + g z - (f z' + g z')| = |(f z - f z') + (g z - g z')| := by ring_nf
      _ ≤ |f z - f z'| + |g z - g z'| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  · calc |f z + g z| ≤ |f z| + |g z| := abs_add_le _ _
      _ ≤ _ := add_le_add (b1 z hz) (b2 z hz)

theorem lbx_neg {f : Vec 8 → ℝ} (hf : LBx e f) : LBx e (fun z => -f z) := by
  obtain ⟨L1, M1, hL1, hM1, h1, b1⟩ := hf
  refine ⟨L1, M1, hL1, hM1, fun z z' hz hz' => ?_, fun z hz => ?_⟩
  · have := h1 z z' hz hz'
    calc |-f z - -f z'| = |f z - f z'| := by rw [← abs_neg]; ring_nf
      _ ≤ _ := this
  · rw [abs_neg]; exact b1 z hz

theorem lbx_sub {f g : Vec 8 → ℝ} (hf : LBx e f) (hg : LBx e g) :
    LBx e (fun z => f z - g z) := by
  have := lbx_add hf (lbx_neg hg)
  simpa [sub_eq_add_neg] using this

theorem lbx_mul {f g : Vec 8 → ℝ} (hf : LBx e f) (hg : LBx e g) :
    LBx e (fun z => f z * g z) := by
  obtain ⟨L1, M1, hL1, hM1, h1, b1⟩ := hf
  obtain ⟨L2, M2, hL2, hM2, h2, b2⟩ := hg
  refine ⟨M1 * L2 + M2 * L1, M1 * M2, by positivity, by positivity,
    fun z z' hz hz' => ?_, fun z hz => ?_⟩
  · have e1 := h1 z z' hz hz'; have e2 := h2 z z' hz hz'
    have c1 := b1 z hz; have c2 := b2 z' hz'
    have hd : 0 ≤ ‖z - z'‖ := norm_nonneg _
    calc |f z * g z - f z' * g z'| = |f z * (g z - g z') + g z' * (f z - f z')| := by ring_nf
      _ ≤ |f z * (g z - g z')| + |g z' * (f z - f z')| := abs_add_le _ _
      _ = |f z| * |g z - g z'| + |g z'| * |f z - f z'| := by rw [abs_mul, abs_mul]
      _ ≤ M1 * (L2 * ‖z - z'‖) + M2 * (L1 * ‖z - z'‖) := by
          apply add_le_add
          · exact mul_le_mul c1 e2 (abs_nonneg _) hM1
          · exact mul_le_mul c2 e1 (abs_nonneg _) hM2
      _ = _ := by ring
  · rw [abs_mul]; exact mul_le_mul (b1 z hz) (b2 z hz) (abs_nonneg _) hM1

theorem lbx_sq {f : Vec 8 → ℝ} (hf : LBx e f) : LBx e (fun z => f z ^ 2) := by
  have := lbx_mul hf hf
  simpa [pow_two] using this

theorem lbx_inv {g : Vec 8 → ℝ} (hg : LBx e g) (hpos : ∃ m > 0, ∀ z, inBox e z → m ≤ g z) :
    LBx e (fun z => (g z)⁻¹) := by
  obtain ⟨L2, M2, hL2, hM2, h2, b2⟩ := hg
  obtain ⟨m, hm, hmg⟩ := hpos
  refine ⟨L2 / m ^ 2, 1 / m, by positivity, by positivity, fun z z' hz hz' => ?_, fun z hz => ?_⟩
  · have g1 := hmg z hz; have g2 := hmg z' hz'
    have p1 : 0 < g z := lt_of_lt_of_le hm g1
    have p2 : 0 < g z' := lt_of_lt_of_le hm g2
    have e2 := h2 z z' hz hz'
    have key : (g z)⁻¹ - (g z')⁻¹ = (g z' - g z) / (g z * g z') := by
      field_simp
    rw [key, abs_div, abs_of_pos (mul_pos p1 p2), abs_sub_comm]
    have hmm : m ^ 2 ≤ g z * g z' := by
      rw [pow_two]; exact mul_le_mul g1 g2 hm.le p1.le
    rw [div_le_iff₀ (mul_pos p1 p2)]
    calc |g z - g z'| ≤ L2 * ‖z - z'‖ := e2
      _ = L2 / m ^ 2 * ‖z - z'‖ * m ^ 2 := by field_simp
      _ ≤ L2 / m ^ 2 * ‖z - z'‖ * (g z * g z') :=
          mul_le_mul_of_nonneg_left hmm (by positivity)
  · have g1 := hmg z hz
    have p1 : 0 < g z := lt_of_lt_of_le hm g1
    rw [abs_of_pos (inv_pos.2 p1), one_div]
    exact inv_anti₀ hm g1

theorem lbx_div {f g : Vec 8 → ℝ} (hf : LBx e f) (hg : LBx e g)
    (hpos : ∃ m > 0, ∀ z, inBox e z → m ≤ g z) : LBx e (fun z => f z / g z) := by
  have := lbx_mul hf (lbx_inv hg hpos)
  simpa [div_eq_mul_inv] using this

end FLHelp_lipschitz

open FLHelp_lipschitz in
theorem solution (κ : Bool) (e : ℝ) (he : 0 < e) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z z' : Vec 8, inBox e z → inBox e z' →
      ∀ i, |limDrift κ z i - limDrift κ z' i| ≤ L * ‖z - z'‖ := by
  have hall : ∀ i : Fin 8, LBx e (fun z => limDrift κ z i) := by
    intro i
    cases κ <;> fin_cases i
    all_goals simp only [limDrift, activeMass, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue,
        Bool.false_eq_true, if_false, if_true, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    all_goals repeat' (first
        | exact lbx_const _
        | exact lbx_coord _
        | with_reducible apply lbx_div
        | with_reducible apply lbx_add
        | with_reducible apply lbx_sub
        | with_reducible apply lbx_mul
        | with_reducible apply lbx_neg
        | with_reducible apply lbx_sq)
    all_goals exact ⟨e, he, fun z hz => by
        obtain ⟨hb, h0, h1⟩ := hz
        have := (hb 0).1; have := (hb 1).1; have := (hb 2).1; have := (hb 3).1
        have := (hb 4).1; have := (hb 5).1; have := (hb 6).1
        linarith⟩
  choose L M hL _ hlip _ using hall
  refine ⟨∑ i, L i, Finset.sum_nonneg (fun i _ => hL i), fun z z' hz hz' i => ?_⟩
  calc |limDrift κ z i - limDrift κ z' i| ≤ L i * ‖z - z'‖ := hlip i z z' hz hz'
    _ ≤ (∑ j, L j) * ‖z - z'‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact Finset.single_le_sum (fun j _ => hL j) (Finset.mem_univ i)
