-- Prove2me | solution 1 for OpenProblems.QEDM032.thin_prod_offline_algorithm_recursion
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-03T18:36:45.014004+00:00
-- url     : https://prove2.me/submissions/0c2900b6-e45f-48c2-9aa6-bbaa7d28397f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_2d.hex_ce.Def_QED_M032_Linker
import Definitions.hex_5c.hex_f2.Def_QED_M032_Recursion
import Theorems.hex_38.hex_de.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm_recursion_implementation
import Theorems.hex_af.hex_49.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm_recursion_work_bound

/-!
# QED-M032: the recursion child from its implementation and its operation count

This file proves `thin_prod_offline_algorithm_recursion` from two children:

* `thin_prod_offline_algorithm_recursion_implementation` supplies, for every entry-size exponent
  `K`, a well-formed word-RAM program that computes the requested entries within its own
  implementation-level operation count `recursionWork`;
* `thin_prod_offline_algorithm_recursion_work_bound` shows that `recursionWork` is dominated by a
  fixed constant multiple of the paper's profile `offlineCost`.

The only work here is the budget arithmetic: `recursionWork ≤ C₂ * offlineCost` turns a run within
`wrBudget C₁ recursionWork` into a run within `wrBudget (C₁ * C₂ + C₁) offlineCost`, using that
`offlineCost` is nonnegative and that a halted run stays within any larger budget.
-/

namespace OpenProblems.QEDM032

noncomputable section

lemma wrStep_halted' (prog : List WRInstr) (w : ℕ) (tape : ℕ → ℕ) (s : WRCfg)
    (hs : WRHalted prog s) : wrStep prog w tape s = s := by
  obtain ⟨pc, reg, mem, rc⟩ := s
  simp only [wrStep, WRHalted] at hs ⊢
  rw [List.getElem?_eq_none hs]

lemma iterate_halted' {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg}
    (hs : WRHalted prog s) (t : ℕ) :
    (wrStep prog w tape)^[t] s = s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, wrStep_halted' _ _ _ _ hs]

/-- A halted run stays within any larger budget. -/
lemma RunsWithin.mono' {prog : List WRInstr} {w : ℕ} {input : List ℕ} {t₁ t₂ : ℕ}
    {out : List ℕ} (h : RunsWithin prog w input t₁ out) (ht : t₁ ≤ t₂) :
    RunsWithin prog w input t₂ out := by
  obtain ⟨hhalt, hout⟩ := h
  have hstep : ∀ k, (wrStep prog w (fun _ => 0))^[k]
      ((wrStep prog w (fun _ => 0))^[t₁] (wrInit w input))
      = (wrStep prog w (fun _ => 0))^[t₁] (wrInit w input) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, wrStep_halted' prog w (fun _ => 0) _ hhalt]
  have hEq : (wrStep prog w (fun _ => 0))^[t₂] (wrInit w input)
      = (wrStep prog w (fun _ => 0))^[t₁] (wrInit w input) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht]
    rw [Function.iterate_add_apply, hstep]
  constructor
  · rw [hEq]; exact hhalt
  · rw [hEq]; exact hout

/-- Scaling a step budget: a run within `C₁ * T₁` steps is a run within
`(C₁ * C₂ + C₁) * T₂` steps whenever `T₁ ≤ C₂ * T₂` and `T₂ ≥ 0`. -/
lemma wrBudget_scale {C₁ C₂ T₁ T₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hT₂ : 0 ≤ T₂)
    (h : T₁ ≤ C₂ * T₂) :
    wrBudget C₁ T₁ ≤ wrBudget (C₁ * C₂ + C₁) T₂ := by
  unfold wrBudget
  apply Nat.floor_mono
  have h1 : C₁ * T₁ + C₁ ≤ C₁ * (C₂ * T₂) + C₁ := by nlinarith
  have h2 : C₁ * (C₂ * T₂) + C₁ ≤ (C₁ * C₂ + C₁) * T₂ + (C₁ * C₂ + C₁) := by
    nlinarith [mul_nonneg (le_of_lt hC₁) hT₂, mul_nonneg (le_of_lt hC₂) hT₂]
  linarith

end

end OpenProblems.QEDM032

open OpenProblems.QEDM032

theorem solution (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∀ K : ℕ, ∃ A : WRAlgo, ∃ C : ℝ, 0 < C ∧ WFProg A.prog ∧
      ∀ (x : ThinInst ε K), 2 ≤ x.D → ∀ (w : ℕ),
        WROK A.wc (x.enc) w →
        ∃ out : List ℕ,
          RunsWithin A.prog w (x.enc) (wrBudget C (offlineCost c y x.N x.D x.pairs.length)) out ∧
          (ThinProd ε K).Correct x out := by
  obtain ⟨C₂, hC₂pos, hC₂⟩ :=
    OpenProblems.QEDM032.thin_prod_offline_algorithm_recursion_work_bound c y hc hy0 hy1 hf hb
  intro K
  obtain ⟨A, C₁, hC₁pos, hWF, hA⟩ :=
    OpenProblems.QEDM032.thin_prod_offline_algorithm_recursion_implementation
      ε c y γ hε hc hy0 hy1 hf hb hγ hγg hγε K
  refine ⟨A, C₁ * C₂ + C₁, by positivity, hWF, ?_⟩
  intro x hD w hw
  obtain ⟨out, hrun, hcorr⟩ := hA x hD w hw
  -- `2 ≤ x.D` and `x.D ≤ x.N ^ ε` force `x.N ≥ 1`
  have hN : 1 ≤ x.N := by
    by_contra hlt
    have hzero : x.N = 0 := by omega
    have hz : (x.N : ℝ) ^ ε = 0 := by
      rw [hzero]
      simpa using Real.zero_rpow (ne_of_gt hε)
    have hle : (x.D : ℝ) ≤ 0 := by simpa [hz] using x.hD.2
    have hge : (2 : ℝ) ≤ (x.D : ℝ) := by exact_mod_cast hD
    linarith
  have hT₂ : 0 ≤ offlineCost c y x.N x.D x.pairs.length := by
    unfold offlineCost leafOps encodingOps setupOps
    positivity
  have hT₁ : recursionWork c y x.N x.D x.pairs.length
      ≤ C₂ * offlineCost c y x.N x.D x.pairs.length :=
    hC₂ x.N x.D x.pairs.length hN hD
  exact ⟨out,
    RunsWithin.mono' hrun (wrBudget_scale hC₁pos hC₂pos hT₂ hT₁), hcorr⟩
