-- Prove2me | solution 1 for P2M_tendsto_le_liminf_of_le__cd1d8ae558d6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:08:54.903161+00:00
-- url     : https://prove2.me/submissions/1f1834ed-d6d0-40de-9dba-d396c4260859

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup
import Definitions.hex_cb.hex_11.Def_SLT_Dudley

set_option autoImplicit false
open Set Metric Real MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators ENNReal
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω]
variable {A : Type v} [PseudoMetricSpace A]
set_option maxHeartbeats 400000
theorem _root_.solution {u v : ℕ → ℝ} {L : ℝ}
    (hu : Filter.Tendsto u Filter.atTop (nhds L))
    (h : ∀ n, u n ≤ v n)
    (hv_bdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop v)
    (hv_liminf_ereal_ne_top : Filter.liminf (fun n => (v n : EReal)) Filter.atTop ≠ ⊤) :
    L ≤ Filter.liminf v Filter.atTop := by
  -- Use EReal for monotonicity, then convert back using the finite liminf assumption
  have h_liminf_ne_bot : Filter.liminf (fun n => (v n : EReal)) Filter.atTop ≠ ⊥ := by
    obtain ⟨M, hM⟩ := hv_bdd_below
    rw [Filter.eventually_map] at hM
    intro h_eq
    have h_le_M : (M : EReal) ≤ Filter.liminf (fun n => (v n : EReal)) Filter.atTop := by
      apply Filter.le_liminf_of_le
      · simp only [Filter.IsCoboundedUnder, Filter.IsCobounded]; use ⊤; intro a _; exact le_top
      · filter_upwards [hM] with n hn; exact EReal.coe_le_coe_iff.mpr hn
    rw [h_eq] at h_le_M; exact (EReal.bot_lt_coe M).not_ge h_le_M
  -- Now convert EReal liminf to Real liminf
  rw [Filter.liminf_eq]
  have h_bdd_above : BddAbove {a | ∀ᶠ n in Filter.atTop, a ≤ v n} := by
    use (Filter.liminf (fun n => (v n : EReal)) Filter.atTop).toReal + 1
    intro a ha; simp only [Set.mem_setOf_eq] at ha
    have h_a_le : (a : EReal) ≤ Filter.liminf (fun n => (v n : EReal)) Filter.atTop := by
      apply Filter.le_liminf_of_le
      · simp only [Filter.IsCoboundedUnder, Filter.IsCobounded]; use ⊤; intro b _; exact le_top
      · filter_upwards [ha] with n hn; exact EReal.coe_le_coe_iff.mpr hn
    have h_toReal_eq := EReal.coe_toReal hv_liminf_ereal_ne_top h_liminf_ne_bot
    rw [← h_toReal_eq] at h_a_le
    exact le_of_lt (lt_of_le_of_lt (EReal.coe_le_coe_iff.mp h_a_le) (by linarith))
  have h_dense : ∀ ε > 0, L - ε ≤ sSup {a | ∀ᶠ n in Filter.atTop, a ≤ v n} := by
    intro ε hε
    have h_L_eps_in : L - ε ∈ {a | ∀ᶠ n in Filter.atTop, a ≤ v n} := by
      simp only [Set.mem_setOf_eq]
      have h_ev : ∀ᶠ n in Filter.atTop, L - ε < u n :=
        hu.eventually (Ioi_mem_nhds (by linarith : L - ε < L))
      filter_upwards [h_ev] with n hn
      exact le_of_lt (lt_of_lt_of_le hn (h n))
    exact le_csSup h_bdd_above h_L_eps_in
  by_contra h_neg; push Not at h_neg
  specialize h_dense ((L - sSup {a | ∀ᶠ n in Filter.atTop, a ≤ v n}) / 2) (by linarith)
  linarith
