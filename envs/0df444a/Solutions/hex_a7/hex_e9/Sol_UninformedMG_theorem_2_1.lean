-- Prove2me | solution 1 for UninformedMG.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:32:46.002494+00:00
-- url     : https://prove2.me/submissions/d0a2c022-a068-4159-ae52-9f793c88146a

import Mathlib
import Definitions.hex_d2.hex_d7.Def_UninformedMG_grid
import Definitions.hex_de.hex_7f.Def_UninformedMG_enr
import Definitions.hex_9b.hex_7b.Def_UninformedMG_Run
import Definitions.hex_12.hex_29.Def_UninformedMG_cDelta
import Theorems.hex_cf.hex_71.Thm_UninformedMG_pathwise_regret_bound
import Theorems.hex_cf.hex_b2.Thm_UninformedMG_lemma_B_3
import Theorems.hex_13.hex_12.Thm_UninformedMG_lemma_B_4

section
namespace UninformedMG

open MeasureTheory

namespace Dev.Main

variable {H : ℕ} {G : Game H}

lemma stage_bounds (i : Fin H) (x : G.Act i → ℝ) (y : G.Opp i → ℝ)
    (hx : x ∈ stdSimplex ℝ (G.Act i)) (hy : y ∈ stdSimplex ℝ (G.Opp i))
    (f : G.St i.succ → ℝ) (c : ℝ) (h0 : ∀ s, 0 ≤ f s) (h1 : ∀ s, f s ≤ c) (s : G.St i.castSucc) :
    0 ≤ stageVal G i x y f s ∧ stageVal G i x y f s ≤ 1 + c := by
  have hPV : ∀ a b, 0 ≤ PV G i f s a b ∧ PV G i f s a b ≤ c := by
    intro a b
    refine ⟨Finset.sum_nonneg (fun s' _ => mul_nonneg (G.trans_nonneg _ _ _ _ _) (h0 s')), ?_⟩
    unfold PV
    calc ∑ s', G.trans i s a b s' * f s' ≤ ∑ s', G.trans i s a b s' * c :=
          Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (h1 s') (G.trans_nonneg _ _ _ _ _))
      _ = c := by rw [← Finset.sum_mul, G.trans_sum, one_mul]
  unfold stageVal
  refine ⟨Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
    mul_nonneg (mul_nonneg (hx.1 a) (hy.1 b)) (add_nonneg (G.loss_nonneg _ _ _ _) (hPV a b).1))), ?_⟩
  have e : ∑ a, ∑ b, x a * y b * (1 + c) = 1 + c := by
    simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hy.2, one_mul, hx.2]
  rw [← e]
  refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ =>
    mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hx.1 a) (hy.1 b))))
  exact add_le_add (G.loss_le_one _ _ _ _) (hPV a b).2

lemma value_bounds (μ : LPolicy G) (ν : OPolicy G) (hμ : IsLPolicy G μ) (hν : IsOPolicy G ν)
    (h : Fin (H + 1)) (s : G.St h) : 0 ≤ value G μ ν h s ∧ value G μ ν h s ≤ (H:ℝ) - h.val := by
  induction h using Fin.reverseInduction with
  | last =>
    unfold value
    rw [Fin.reverseInduction_last, Fin.val_last, sub_self]
    exact ⟨le_rfl, le_rfl⟩
  | cast i ih =>
    have e : value G μ ν i.castSucc s
        = stageVal G i (μ i s) (ν i s) (value G μ ν i.succ) s := by
      conv_lhs => unfold value
      rw [Fin.reverseInduction_castSucc]
      rfl
    have := stage_bounds i _ _ (hμ i s) (hν i s) (value G μ ν i.succ) ((H:ℝ) - i.succ.val)
      (fun s' => (ih s').1) (fun s' => (ih s').2) s
    rw [e, Fin.val_castSucc]
    refine ⟨this.1, le_trans this.2 (le_of_eq ?_)⟩
    rw [Fin.val_succ]
    push_cast
    ring

lemma emp_nonneg {K : ℕ} (hK : 1 ≤ K) (ν : Fin K → OPolicy G) (hν : ∀ j, IsOPolicy G (ν j))
    (h : Fin (H + 1)) (s : G.St h) : 0 ≤ empValue G ν h s := by
  have hne : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  induction h using Fin.reverseInduction with
  | last =>
    unfold empValue
    rw [Fin.reverseInduction_last]
  | cast i ih =>
    have e : empValue G ν i.castSucc s = ⨅ x : stdSimplex ℝ (G.Act i),
        ⨆ j : Fin K, stageVal G i x.1 (ν j i s) (empValue G ν i.succ) s := by
      conv_lhs => unfold empValue
      rw [Fin.reverseInduction_castSucc]
      rfl
    have : Nonempty (stdSimplex ℝ (G.Act i)) := by
      obtain ⟨a⟩ := (inferInstance : Nonempty (G.Act i))
      exact ⟨⟨_, single_mem_stdSimplex ℝ a⟩⟩
    rw [e]
    refine le_ciInf (fun x => le_trans ?_ (le_ciSup (Finite.bddAbove_range
      (fun j : Fin K => stageVal G i x.1 (ν j i s) (empValue G ν i.succ) s)) ⟨0, hK⟩))
    -- the one-step value is nonnegative
    refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => mul_nonneg
      (mul_nonneg (x.2.1 a) ((hν _ i s).1 b)) (add_nonneg (G.loss_nonneg _ _ _ _) ?_)))
    exact Finset.sum_nonneg (fun s' _ => mul_nonneg (G.trans_nonneg _ _ _ _ _) (ih s'))

end Dev.Main

open Dev.Main in
theorem chk_theorem_2_1 {H K : ℕ} (hH : 2 ≤ H) (hK : 1 ≤ K) (G : Game H) (A : ℕ)
    (hA : ∀ h, Fintype.card (G.Act h) ≤ A)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (I : Interaction G K Ω P)
    (R : Run (grid G K) (lamThm H K G.numStates (Fintype.card (grid G K).C) A δ) I) :
    P {ω | (H : ℝ) - 1 + 2 * H * Real.sqrt (2 * ((A : ℝ) + 1) * G.numStates * K *
          cDelta H G.numStates (Fintype.card (grid G K).C) A δ) <
        enr G (fun k => I.lpol k ω) (fun k => I.opol k ω) (fun k => I.st k 0 ω)} ≤
      ENNReal.ofReal δ ∧
    Real.log (Fintype.card (grid G K).C) ≤ (G.numStates : ℝ) * Real.log ((H : ℝ) * K + 1) := by
  have hH0 : 0 < H := by omega
  have hHr : (0:ℝ) < H := by exact_mod_cast hH0
  have hH2 : (2:ℝ) ≤ H := by exact_mod_cast hH
  have hKr : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hS : 1 ≤ G.numStates := by
    unfold Game.numStates
    refine le_trans ?_ (Finset.single_le_sum (f := fun h : Fin H => Fintype.card (G.St h.castSucc))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, hH0⟩))
    exact Fintype.card_pos
  have hSr : (1:ℝ) ≤ G.numStates := by exact_mod_cast hS
  have hA1 : 1 ≤ A := le_trans (Fintype.card_pos (α := G.Act ⟨0, hH0⟩)) (hA _)
  have hAr : (1:ℝ) ≤ A := by exact_mod_cast hA1
  have hNr : (1:ℝ) ≤ Fintype.card (grid G K).C := by
    exact_mod_cast (Fintype.card_pos (α := (grid G K).C))
  constructor
  swap
  · have hcard : Fintype.card (grid G K).C ≤ (H * K + 1) ^ G.numStates := by
      have e : Fintype.card (grid G K).C
          = ∏ h : Fin (H + 1), (gridBound H K h + 1) ^ Fintype.card (G.St h) := by
        change Fintype.card (GridPt G K) = _
        unfold GridPt
        rw [Fintype.card_pi]
        refine Finset.prod_congr rfl (fun h _ => ?_)
        rw [Fintype.card_fun, Fintype.card_fin]
      have hlast : gridBound H K (Fin.last H) = 0 := by
        unfold gridBound
        simp
      rw [e, Fin.prod_univ_castSucc, hlast, zero_add, one_pow, mul_one]
      unfold Game.numStates
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun h _ => ?_)
      refine Nat.pow_le_pow_left (Nat.add_le_add_right ?_ 1) _
      unfold gridBound
      split_ifs
      · exact Nat.zero_le _
      · rw [Nat.mul_comm H K]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h1 : (Fintype.card (grid G K).C : ℝ) ≤ ((H:ℝ) * K + 1) ^ G.numStates := by
      exact_mod_cast hcard
    have := Real.log_le_log (by linarith) h1
    rwa [Real.log_pow] at this
  · set N := Fintype.card (grid G K).C with hN
    set C := cDelta H G.numStates N A δ with hC
    have hlog2 : 0 < Real.log (2 / δ) := by
      apply Real.log_pos
      rw [lt_div_iff₀ hδ0]
      linarith
    have hCpos : 0 < C := by
      rw [hC]
      unfold cDelta
      have h1 : 0 ≤ Real.log N := Real.log_nonneg hNr
      have h2 : 0 ≤ Real.log A := Real.log_nonneg hAr
      have h3 : 0 < ((H:ℝ) + 1) * Real.log (2 / δ) := mul_pos (by linarith) hlog2
      have h4 : 0 ≤ ((H:ℝ) + 1) * Real.log N := mul_nonneg (by linarith) h1
      have h5 : 0 ≤ 2 * (G.numStates:ℝ) * Real.log A := mul_nonneg (by linarith) h2
      linarith
    set a : ℝ := 2 * ((A : ℝ) + 1) * G.numStates with ha
    have hapos : 0 < a := by
      rw [ha]
      have : (0:ℝ) < G.numStates := by linarith
      positivity
    have hlamdef : lamThm H K G.numStates N A δ = min (1 / a) (Real.sqrt (C / (a * K))) := rfl
    set lam := lamThm H K G.numStates N A δ with hlamv
    have hlam0 : 0 < lam := by
      rw [hlamdef]
      exact lt_min (by positivity) (Real.sqrt_pos.2 (div_pos hCpos (mul_pos hapos hKr)))
    have hlam : lam ≤ 1 / (2 * (G.numStates : ℝ)) := by
      rw [hlamdef]
      refine le_trans (min_le_left _ _) ?_
      refine one_div_le_one_div_of_le (by linarith) ?_
      rw [ha]
      have := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ 2 * ((A:ℝ) + 1) by linarith)
        (show (0:ℝ) ≤ G.numStates by linarith)
      linarith
    have harg : 2 * ((A : ℝ) + 1) * G.numStates * K * C = a * K * C := rfl
    by_cases hcase : Real.sqrt (C / (a * K)) ≤ 1 / a
    · have hlt : lam = Real.sqrt (C / (a * K)) := by rw [hlamdef, min_eq_right hcase]
      have hsq : lam ^ 2 = C / (a * K) := by
        rw [hlt, Real.sq_sqrt (div_nonneg hCpos.le (mul_pos hapos hKr).le)]
      have hCe : C = a * K * lam ^ 2 := by
        rw [hsq]
        have := (mul_pos hapos hKr).ne'
        field_simp
      have hroot : Real.sqrt (a * K * C) = a * K * lam := by
        have : a * K * C = (a * K * lam) ^ 2 := by
          conv_lhs => rw [hCe]
          ring
        rw [this, Real.sqrt_sq (mul_nonneg (mul_pos hapos hKr).le hlam0.le)]
      have hsum : C / lam + a * lam * K = 2 * Real.sqrt (a * K * C) := by
        rw [hroot]
        conv_lhs => rw [hCe]
        field_simp
        ring
      have h3 := lemma_B_3 hH hK G A hA I lam hlam0 hlam R δ hδ0 hδ1
      have h4 := lemma_B_4 hH hK G A hA I lam hlam0 hlam R δ hδ0 hδ1
      refine le_trans (measure_mono ?_) (le_trans (measure_union_le _ _)
        (le_trans (add_le_add h3 h4) (le_of_eq ?_)))
      swap
      · rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
      intro ω hω
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      obtain ⟨n3, n4⟩ := hnot
      simp only [Set.mem_setOf_eq, not_exists, not_and, not_lt] at n3 n4
      have hp := pathwise_regret_bound hH hK G A hA I lam hlam0 hlam R δ hδ0 hδ1 ω
        (fun v x hx => n3 v x hx) (fun v x hx => n4 v x hx)
      rw [← hN, ← hC] at hp
      have hp' : enr G (fun k => I.lpol k ω) (fun k => I.opol k ω) (fun k => I.st k 0 ω) / (H : ℝ)
          ≤ ((H : ℝ) - 1) / H + 2 * Real.sqrt (a * K * C) := by
        rw [← hsum, ← add_assoc]
        exact hp
      rw [div_le_iff₀ hHr, add_mul, div_mul_cancel₀ _ hHr.ne'] at hp'
      simp only [Set.mem_setOf_eq] at hω
      rw [harg] at hω
      linarith
    · rw [not_le] at hcase
      have hK' : (K:ℝ) < a * C := by
        have h1 : (1 / a) ^ 2 < C / (a * K) := by
          have := Real.lt_sqrt (x := 1 / a) (y := C / (a * K)) (by positivity)
          exact this.1 hcase
        rw [div_pow, one_pow, div_lt_div_iff₀ (by positivity) (mul_pos hapos hKr), one_mul] at h1
        have h2 : a * (K:ℝ) < a * (a * C) := by
          have : C * a ^ 2 = a * (a * C) := by ring
          linarith
        exact lt_of_mul_lt_mul_left h2 hapos.le
      have hroot : (K:ℝ) ≤ Real.sqrt (a * K * C) := by
        apply Real.le_sqrt_of_sq_le
        have := mul_le_mul_of_nonneg_right hK'.le hKr.le
        nlinarith
      have hempty : {ω | (H : ℝ) - 1 + 2 * H * Real.sqrt (2 * ((A : ℝ) + 1) * G.numStates * K * C) <
          enr G (fun k => I.lpol k ω) (fun k => I.opol k ω) (fun k => I.st k 0 ω)} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro ω hω
        simp only [Set.mem_setOf_eq] at hω
        rw [harg] at hω
        have hbound : enr G (fun k => I.lpol k ω) (fun k => I.opol k ω) (fun k => I.st k 0 ω)
            ≤ (K:ℝ) * H := by
          have : ∀ k : Fin K, value G (I.lpol k ω) (I.opol k ω) 0 (I.st k 0 ω)
              - empValue G (fun k => I.opol k ω) 0 (I.st k 0 ω) ≤ (H:ℝ) := by
            intro k
            have h1 := (value_bounds _ _ (I.lpol_valid k ω) (I.opol_valid k ω) 0 (I.st k 0 ω)).2
            have h2 := emp_nonneg hK (fun k => I.opol k ω) (fun j => I.opol_valid j ω) 0
              (I.st k 0 ω)
            simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at h1
            linarith
          refine le_trans (Finset.sum_le_sum (fun k _ => this k)) (le_of_eq ?_)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h1 := mul_le_mul_of_nonneg_left hroot (show (0:ℝ) ≤ 2 * H by linarith)
        have h2 : 0 ≤ (H:ℝ) * K := mul_nonneg hHr.le hKr.le
        nlinarith
      rw [hempty]
      simp

end UninformedMG
end

theorem solution : type_of% @UninformedMG.chk_theorem_2_1 := @UninformedMG.chk_theorem_2_1
