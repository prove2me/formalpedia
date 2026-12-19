-- Prove2me | solution 1 for AutobidInapprox.sbe_responsive_escape
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:05:19.176536+00:00
-- url     : https://prove2.me/submissions/5fcd18ec-4dc3-4be8-916f-b4785e877f2c

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_25.hex_d5.Thm_AutobidInapprox_sbe_msafe

noncomputable section
open Classical
open AutobidInapprox

namespace SBRE

def PI (ε : ℝ) : Instance (Fin 2) (Fin 2) :=
  { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }

theorem hho (ε : ℝ) (m : Fin 2 → ℝ) (i j : Fin 2) :
    (PI ε).highestOther m i j = max ((PI ε).bid m (1 - i) j) 0 := by
  unfold Instance.highestOther
  fin_cases i
  · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
      ext a; fin_cases a <;> simp
    show Finset.fold max 0 (fun i' => (PI ε).bid m i' j)
      (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
    rw [this, Finset.fold_singleton]; rfl
  · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = {0} := by
      ext a; fin_cases a <;> simp
    show Finset.fold max 0 (fun i' => (PI ε).bid m i' j)
      (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
    rw [this, Finset.fold_singleton]; rfl

/-- per-round value and payment of each bidder -/
theorem rowV0 (ε θ : ℝ) : ∑ j, (![![1, θ], ![0, 1 - θ]] : Fin 2 → Fin 2 → ℝ) 0 j * (PI ε).val 0 j =
    1 + θ * ε := by
  simp [Fin.sum_univ_two, PI]

theorem rowP0 (ε θ : ℝ) (hε : 0 < ε) :
    ∑ j, (![![1, θ], ![0, 1 - θ]] : Fin 2 → Fin 2 → ℝ) 0 j * (PI ε).highestOther ![1 / ε, 1] 0 j
      = θ := by
  simp only [Fin.sum_univ_two]
  rw [hho, hho]
  simp [Instance.bid, PI]

theorem rowV1 (ε θ : ℝ) : ∑ j, (![![1, θ], ![0, 1 - θ]] : Fin 2 → Fin 2 → ℝ) 1 j * (PI ε).val 1 j =
    1 - θ := by
  simp [Fin.sum_univ_two, PI]

theorem rowP1 (ε θ : ℝ) (hε : 0 < ε) :
    ∑ j, (![![1, θ], ![0, 1 - θ]] : Fin 2 → Fin 2 → ℝ) 1 j * (PI ε).highestOther ![1 / ε, 1] 1 j
      = 1 - θ := by
  simp only [Fin.sum_univ_two]
  rw [hho, hho]
  simp [Instance.bid, PI, hε.ne']

theorem sum_const_Icc (τ : ℕ) (a : ℝ) : ∑ _t ∈ Finset.Icc 1 τ, a = τ * a := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp

end SBRE

open SBRE

theorem solution (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (μ : ℝ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (T : ℕ) (hT : 1 ≤ T) (θ : ℝ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
    I.IsResponsive T α β μ (fun _ => ![1 / ε, 1]) (fun _ => ![![1, θ], ![0, 1 - θ]]) ∧
      I.seqWelfare T (fun _ => ![![1, θ], ![0, 1 - θ]]) = 2 - θ * (1 - ε) := by
  intro I
  obtain ⟨hms0, hms1, -⟩ := sbe_msafe ε hε hε1 μ
  change (PI ε).msafe μ 0 = (1 - μ) / ε at hms0
  change (PI ε).msafe μ 1 = 0 at hms1
  change (PI ε).IsResponsive T α β μ (fun _ => ![1 / ε, 1]) (fun _ => ![![1, θ], ![0, 1 - θ]]) ∧
      (PI ε).seqWelfare T (fun _ => ![![1, θ], ![0, 1 - θ]]) = 2 - θ * (1 - ε)
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have h1e : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have h12 : 1 / ε ≤ 2 / ε := div_le_div_of_nonneg_right (by norm_num) hε.le
  have hR1 : 1 < (1 + θ * ε) / θ := by rw [lt_div_iff₀ hθ0]; nlinarith
  set R : ℝ := (1 + θ * ε) / θ with hRdef
  set cc : ℝ := μ / ((1 - μ) * (R - 1)) with hccdef
  have hcc : 0 < cc := by
    rw [hccdef]; apply div_pos hμ0; apply mul_pos <;> linarith
  have hcc' : cc * (R - 1) * (1 - μ) = μ := by
    have : (1 - μ) * (R - 1) ≠ 0 := by apply ne_of_gt; apply mul_pos <;> linarith
    rw [hccdef, show μ / ((1 - μ) * (R - 1)) * (R - 1) * (1 - μ) =
      μ / ((1 - μ) * (R - 1)) * ((1 - μ) * (R - 1)) by ring, div_mul_cancel₀ _ this]
  refine ⟨⟨⟨hT, fun t _ => ⟨fun i => ?_, fun i j => ?_, fun i j hpos => ?_, fun j => ?_⟩,
    fun i => ?_⟩, fun i t _ => ?_, cc, hcc, fun s hs i t₁ ht₁ t₂ ht₂ hαt hr => ?_⟩, ?_⟩
  · fin_cases i
    · exact ⟨h1e, h12⟩
    · refine ⟨by simp, ?_⟩
      show (![1 / ε, 1] : Fin 2 → ℝ) 1 ≤ 2 / ε
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
  · fin_cases i <;> fin_cases j <;> simp <;> constructor <;> linarith
  · intro i'
    fin_cases i <;> fin_cases j <;> fin_cases i' <;>
      simp [Instance.bid, PI, hε.ne'] at hpos ⊢ <;> linarith
  · fin_cases j <;> simp [Fin.sum_univ_two]
  · -- RoS: per-round payment ≤ value
    have hrow : ∑ j, (![![1, θ], ![0, 1 - θ]] : Fin 2 → Fin 2 → ℝ) i j *
        (PI ε).highestOther ![1 / ε, 1] i j ≤
        ∑ j, (![![1, θ], ![0, 1 - θ]] : Fin 2 → Fin 2 → ℝ) i j * (PI ε).val i j := by
      fin_cases i
      · show ∑ j, (![![1, θ], ![0, 1 - θ]] : Fin 2 → Fin 2 → ℝ) 0 j *
          (PI ε).highestOther ![1 / ε, 1] 0 j ≤
          ∑ j, (![![1, θ], ![0, 1 - θ]] : Fin 2 → Fin 2 → ℝ) 0 j * (PI ε).val 0 j
        rw [rowP0 ε θ hε, rowV0]; nlinarith
      · show ∑ j, (![![1, θ], ![0, 1 - θ]] : Fin 2 → Fin 2 → ℝ) 1 j *
          (PI ε).highestOther ![1 / ε, 1] 1 j ≤
          ∑ j, (![![1, θ], ![0, 1 - θ]] : Fin 2 → Fin 2 → ℝ) 1 j * (PI ε).val 1 j
        rw [rowP1 ε θ hε, rowV1]
    have hs : ∑ t ∈ Finset.Icc 1 T, ∑ j, (![![1, θ], ![0, 1 - θ]] : Fin 2 → Fin 2 → ℝ) i j *
          (PI ε).highestOther ![1 / ε, 1] i j ≤
        ∑ t ∈ Finset.Icc 1 T, ∑ j, (![![1, θ], ![0, 1 - θ]] : Fin 2 → Fin 2 → ℝ) i j *
          (PI ε).val i j :=
      Finset.sum_le_sum fun _ _ => hrow
    have h1T : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hs h1T
    show _ ≥ _
    linarith
  · -- Item 2
    fin_cases i
    · show (PI ε).msafe μ 0 ≤ 1 / ε
      rw [hms0]; exact div_le_div_of_nonneg_right (by linarith) hε.le
    · show (PI ε).msafe μ 1 ≤ 1
      rw [hms1]; norm_num
  · -- Item 3
    have hlt : (t₁ : ℝ) < t₂ := by
      have : (0 : ℝ) ≤ α * T := by positivity
      linarith
    have hlt' : t₁ < t₂ := by exact_mod_cast hlt
    have hcard : ((Finset.Icc (t₁ + 1) t₂).card : ℝ) = (t₂ : ℝ) - t₁ := by
      rw [Nat.card_Icc]; push_cast [show t₂ + 1 - (t₁ + 1) = t₂ - t₁ by omega]
      rw [Nat.cast_sub hlt'.le]
    have havg : ∀ a : ℝ, (1 / ((t₂ : ℝ) - t₁)) * ∑ _τ ∈ Finset.Icc (t₁ + 1) t₂, a = a := by
      intro a
      have hne : (t₂ : ℝ) - t₁ ≠ 0 := by linarith
      rw [Finset.sum_const, nsmul_eq_mul, hcard, one_div, ← mul_assoc, inv_mul_cancel₀ hne,
        one_mul]
    fin_cases i
    · show min (PI ε).M ((1 + cc * s) * (PI ε).msafe μ 0) ≤
        (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, (![1 / ε, 1] : Fin 2 → ℝ) 0
      simp only [Matrix.cons_val_zero]
      rw [havg, hms0]
      apply min_le_of_right_le
      have ht1 : 1 ≤ t₁ := (Finset.mem_Icc.1 ht₁).1
      have hr1 := hr t₁ (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
      change ENNReal.ofReal (1 + s) ≤
        (PI ε).ratio (fun _ => ![1 / ε, 1]) (fun _ => ![![1, θ], ![0, 1 - θ]]) 0 t₁ at hr1
      have hrat : (PI ε).ratio (fun _ => ![1 / ε, 1]) (fun _ => ![![1, θ], ![0, 1 - θ]]) 0 t₁ =
          ENNReal.ofReal R := by
        unfold Instance.ratio Instance.cumValue Instance.cumPayment
        simp only [rowV0, rowP0 ε θ hε, sum_const_Icc]
        have ht1' : (1 : ℝ) ≤ t₁ := by exact_mod_cast ht1
        rw [← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        rw [hRdef]; field_simp
      rw [hrat, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hr1
      have hcs : cc * s ≤ cc * (R - 1) := mul_le_mul_of_nonneg_left (by linarith) hcc.le
      have h2 : (1 + cc * s) * (1 - μ) ≤ 1 := by nlinarith
      calc (1 + cc * s) * ((1 - μ) / ε) = ((1 + cc * s) * (1 - μ)) / ε := by ring
        _ ≤ 1 / ε := div_le_div_of_nonneg_right h2 hε.le
    · show min (PI ε).M ((1 + cc * s) * (PI ε).msafe μ 1) ≤
        (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, (![1 / ε, 1] : Fin 2 → ℝ) 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [havg, hms1, mul_zero]
      exact (min_le_right _ _).trans zero_le_one
  · unfold Instance.seqWelfare
    have hrow : ∑ i, ∑ j, (![![1, θ], ![0, 1 - θ]] : Fin 2 → Fin 2 → ℝ) i j * (PI ε).val i j =
        2 - θ * (1 - ε) := by
      simp [Fin.sum_univ_two, PI]; ring
    show (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
      ∑ i, ∑ j, (![![1, θ], ![0, 1 - θ]] : Fin 2 → Fin 2 → ℝ) i j * (PI ε).val i j = _
    rw [hrow, sum_const_Icc]
    field_simp
