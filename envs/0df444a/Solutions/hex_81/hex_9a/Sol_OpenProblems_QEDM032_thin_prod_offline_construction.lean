-- Prove2me | solution 1 for OpenProblems.QEDM032.thin_prod_offline_construction
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-02T22:23:09.668791+00:00
-- url     : https://prove2.me/submissions/df90b030-2073-482f-be8c-f10d127476c9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Theorems.hex_a4.hex_f2.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm
import Theorems.hex_b0.hex_19.Thm_OpenProblems_QEDM032_thin_prod_offline_leaf_analysis
import Theorems.hex_6a.hex_de.Thm_OpenProblems_QEDM032_thin_prod_offline_encoding_analysis

/-!
QED-M032: the constructive core of Tomar's offline thin-product theorem.

The reduction combines three inputs.

* `thin_prod_offline_algorithm`: the pruned five-term recursion of Tomar,
  Theorem 5.1, is a deterministic word-RAM algorithm which computes the requested
  entries and runs within `O (offlineCost c y N D |W|)` steps.
* `thin_prod_offline_leaf_analysis`: the number of operations of the pruned
  recursions is `O (N² / D^γ)`; this is Majdoddin's exact leaf count together with
  the entropy bounds for `f` and `b`.
* `thin_prod_offline_encoding_analysis`: the band encodings and the tiling cost
  `O (N² / D^γ)`; this is the bound for the exponent `A`.

The parent proof only adds the three operation bounds and absorbs the constants into
the word-RAM budget `⌊C T + C⌋`.
-/

namespace OpenProblems.QEDM032

noncomputable section

/-- A halted configuration is a fixed point of `wrStep`. -/
lemma wrStep_halted (prog : List WRInstr) (w : ℕ) (tape : ℕ → ℕ) (s : WRCfg)
    (hs : WRHalted prog s) : wrStep prog w tape s = s := by
  obtain ⟨pc, reg, mem, rc⟩ := s
  simp only [wrStep, WRHalted] at hs ⊢
  rw [List.getElem?_eq_none hs]

/-- `RunsWithin` is monotone in the step budget. -/
lemma RunsWithin.mono {prog : List WRInstr} {w : ℕ} {input : List ℕ} {t₁ t₂ : ℕ} {out : List ℕ}
    (h : RunsWithin prog w input t₁ out) (ht : t₁ ≤ t₂) :
    RunsWithin prog w input t₂ out := by
  obtain ⟨hhalt, hout⟩ := h
  have hstep : ∀ k, (wrStep prog w (fun _ => 0))^[k] ((wrStep prog w (fun _ => 0))^[t₁] (wrInit w input))
      = (wrStep prog w (fun _ => 0))^[t₁] (wrInit w input) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, wrStep_halted prog w (fun _ => 0) _ hhalt]
  have hEq : (wrStep prog w (fun _ => 0))^[t₂] (wrInit w input)
      = (wrStep prog w (fun _ => 0))^[t₁] (wrInit w input) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht]
    rw [Function.iterate_add_apply, hstep]
  constructor
  · rw [hEq]; exact hhalt
  · rw [hEq]; exact hout

/-- The operation profile is nonnegative. -/
lemma offlineCost_nonneg (c y : ℝ) (N D pairs : ℕ) : 0 ≤ offlineCost c y N D pairs := by
  unfold offlineCost leafOps encodingOps setupOps
  positivity

end

end OpenProblems.QEDM032

open OpenProblems.QEDM032

theorem solution (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    GoodWith ε γ := by
  refine ⟨hγ, fun K => ?_⟩
  obtain ⟨A, C₁, hC₁, hA⟩ :=
    thin_prod_offline_algorithm ε c y γ hε hc hy0 hy1 hf hb hγ hγg hγε K
  obtain ⟨C₂, hC₂nn, hC₂⟩ :=
    thin_prod_offline_leaf_analysis ε c y γ hε hc hy0 hy1 hf hb hγ hγg hγε
  obtain ⟨C₃, hC₃nn, hC₃⟩ :=
    thin_prod_offline_encoding_analysis ε c y γ hε hc hy0 hy1 hf hb hγ hγg hγε
  refine ⟨A, C₁ * (C₂ + C₃) + C₁, fun x w hw => ?_⟩
  obtain ⟨out, hrun, hcorr⟩ := hA x w hw
  refine ⟨out, RunsWithin.mono hrun ?_, hcorr⟩
  have hT : (0 : ℝ) ≤ (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ := by positivity
  have hcost : offlineCost c y x.N x.D x.pairs.length ≤
      (C₂ + C₃) * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ + 1) := by
    have h₂ := hC₂ K x
    have h₃ := hC₃ K x
    unfold offlineCost
    linarith
  have hnonneg : (0 : ℝ) ≤ offlineCost c y x.N x.D x.pairs.length :=
    offlineCost_nonneg c y x.N x.D x.pairs.length
  unfold wrBudget
  apply Nat.le_floor
  calc ((⌊C₁ * offlineCost c y x.N x.D x.pairs.length + C₁⌋₊ : ℕ) : ℝ)
      ≤ C₁ * offlineCost c y x.N x.D x.pairs.length + C₁ :=
        Nat.floor_le (by nlinarith)
    _ ≤ (C₁ * (C₂ + C₃) + C₁) * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) +
          (C₁ * (C₂ + C₃) + C₁) := by
        nlinarith [hcost, hT, le_of_lt hC₁, hC₂nn, hC₃nn]
