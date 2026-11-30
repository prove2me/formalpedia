-- Prove2me | solution 1 for InflMaxAdapt.footnote_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:12:55.702987+00:00
-- url     : https://prove2.me/submissions/1be620e9-1bdb-416b-8e42-362d5987c553

import Mathlib
import Definitions.hex_da.hex_1b.Def_InflMaxAdapt_FinBern
import Definitions.hex_e8.hex_c0.Def_InflMaxAdapt_Static
import Definitions.hex_80.hex_13.Def_InflMaxAdapt_Adaptive
import Definitions.hex_84.hex_8b.Def_InflMaxAdapt_edgeStatic
import Definitions.hex_0f.hex_4c.Def_InflMaxAdapt_edgeAdaptive
import Definitions.hex_a4.hex_b5.Def_InflMaxAdapt_symmToEdge
import Theorems.hex_bc.hex_30.Thm_InflMaxAdapt_cascade_law_eq
import Theorems.hex_e4.hex_80.Thm_InflMaxAdapt_arcDP_eq_edgeDP
import Theorems.hex_93.hex_07.Thm_InflMaxAdapt_arcValue_le_arcDP
import Theorems.hex_3e.hex_29.Thm_InflMaxAdapt_edgeValue_le_edgeDP
import Theorems.hex_d3.hex_22.Thm_InflMaxAdapt_arcDP_le_Adaptive
import Theorems.hex_c4.hex_cc.Thm_InflMaxAdapt_edgeDP_le_edgeAdaptive

open MeasureTheory

namespace IMAFn3
open InflMaxAdapt

variable {V : Type} [Fintype V] [DecidableEq V]

theorem arcDP_nonneg (p : V → V → ℝ) (hp : ∀ u v, 0 ≤ p u v ∧ p u v ≤ 1) (m : ℕ)
    (W : Finset V) : 0 ≤ arcDP p m W := by
  induction m generalizing W with
  | zero => simp [arcDP]
  | succ m ih =>
    simp only [arcDP]
    split_ifs with hne
    · obtain ⟨v, hv⟩ := hne
      refine le_trans ?_ (Finset.le_sup' _ hv)
      exact Finset.sum_nonneg fun A _ =>
        mul_nonneg (FinBern.pw_nonneg (r := fun a : V × V => p a.1 a.2) (fun a => hp a.1 a.2) A)
          (ih _)
    · positivity

theorem edgeDP_nonneg (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (m : ℕ)
    (W : Finset V) : 0 ≤ edgeDP q m W := by
  induction m generalizing W with
  | zero => simp [edgeDP]
  | succ m ih =>
    simp only [edgeDP]
    split_ifs with hne
    · obtain ⟨v, hv⟩ := hne
      refine le_trans ?_ (Finset.le_sup' _ hv)
      exact Finset.sum_nonneg fun A _ => mul_nonneg (FinBern.pw_nonneg (r := q) hq A) (ih _)
    · positivity

theorem adaptive_eq (p : V → V → ℝ) (hp : ∀ u v, 0 ≤ p u v ∧ p u v ≤ 1) (k : ℕ) :
    Adaptive p k = arcDP p k ∅ := by
  apply le_antisymm
  · unfold Adaptive
    refine Real.sSup_le ?_ (arcDP_nonneg p hp k ∅)
    rintro r ⟨Ω, _, μ, _, π, hπ, rfl⟩
    exact arcValue_le_arcDP p hp μ π hπ
  · exact arcDP_le_Adaptive p hp k

theorem edgeAdaptive_eq (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (k : ℕ) :
    edgeAdaptive q k = edgeDP q k ∅ := by
  apply le_antisymm
  · unfold edgeAdaptive
    refine Real.sSup_le ?_ (edgeDP_nonneg q hq k ∅)
    rintro r ⟨Ω, _, μ, _, π, hπ, rfl⟩
    exact edgeValue_le_edgeDP q hq μ π hπ
  · exact edgeDP_le_edgeAdaptive q hq k

end IMAFn3

open IMAFn3 InflMaxAdapt in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (p : V → V → ℝ)
    (hp : ∀ u v, 0 ≤ p u v ∧ p u v ≤ 1) (h : IsUndirected p) (k : ℕ) :
    Static p k = edgeStatic (symmToEdge p h) k ∧ Adaptive p k = edgeAdaptive (symmToEdge p h) k := by
  have hq : ∀ e, 0 ≤ symmToEdge p h e ∧ symmToEdge p h e ≤ 1 := by
    intro e
    induction e using Sym2.ind with
    | h a b => exact hp a b
  refine ⟨?_, ?_⟩
  · have hS : expInfluence p = edgeExpInfluence (symmToEdge p h) := by
      funext S
      unfold expInfluence edgeExpInfluence
      exact cascade_law_eq p hp h S (fun X => (X.card : ℝ))
    unfold Static edgeStatic
    rw [hS]
  · rw [adaptive_eq p hp k, edgeAdaptive_eq _ hq k, arcDP_eq_edgeDP p hp h]
