-- Prove2me | solution 1 for PositivityTheory.ThKEst.Sq.square_integrable_integral_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:07:36.22163+00:00
-- url     : https://prove2.me/submissions/cc17806f-10b4-4032-baaa-117125bab74d

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_d5.hex_f6.Def_ReciprocityTheory_ThetaSummability_TailSumEstimates_ConeExp
import Definitions.hex_8e.hex_dc.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_SquareIntegrableIntegralHolds
import Theorems.hex_93.hex_d1.Thm_ReciprocityTheory_ThetaSummability_Est_integrableOn_exp_logCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.Sq
open scoped ENNReal
open MeasureTheory Finset PositivityTheory.ThKEst

theorem cone_exponent_bound_holds : ConeExp := by
  intro r c hc
  have h1 := ReciprocityTheory.ThetaSummability.Est.integrableOn_exp_logCone (0 : ℝ) (s := c) fun k => by
    have := hc (k.val + 1) (by omega) k.isLt
    unfold psum at this
    unfold ReciprocityTheory.ThetaSummability.Est.partialSum
    rw [Finset.sum_filter]
    simpa only [Nat.lt_succ_iff, Fin.le_def] using this
  have h2 : Cone r ⊆ ReciprocityTheory.ThetaSummability.Est.logCone r 0 := fun t ht k => by
    unfold ReciprocityTheory.ThetaSummability.Est.gap
    split_ifs with h
    · exact sub_nonneg.2 (ht.1 (by simp [Fin.le_def]))
    · simpa using ht.2 k
  refine (lintegral_mono_set h2).trans_lt ?_
  have h3 := h1.2
  rwa [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)] at h3


theorem sum_cut {q N : ℕ} (hN : q ≤ N) (g : ℕ → ℝ) :
    ∑ j : Fin q, g j = ∑ j ∈ range N, if j < q then g j else 0 := by
  rw [Fin.sum_univ_eq_sum_range g, ← Finset.sum_filter]
  congr 1
  ext j
  simp only [mem_range, mem_filter]
  omega

theorem coneAff (r : ℕ) (a b : ℝ) (h : ∀ k : ℕ, 1 ≤ k → k ≤ r → a + b * ((k : ℝ) - 1) / 2 < 0) :
    ∫⁻ t in Cone r, ENNReal.ofReal (Real.exp (∑ i : Fin r, (a + b * (i.val : ℝ)) * t i)) < ⊤ := by
  refine cone_exponent_bound_holds r _ fun k hk hkr => ?_
  have e : psum (fun i : Fin r => a + b * (i.val : ℝ)) k = k * (a + b * ((k : ℝ) - 1) / 2) := by
    unfold psum
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then a + b * (j : ℝ) else 0), ← sum_cut hkr (fun j => a + b * (j : ℝ)),
      Fin.sum_univ_eq_sum_range (fun j => a + b * (j : ℝ))]
    clear h hk hkr
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [e]
  exact mul_neg_of_pos_of_neg (by exact_mod_cast hk) (h k hk hkr)

theorem solution : ConeIntegralsFinite  := by
  intro n d q y D hD h1 h2
  constructor
  · refine lt_of_eq_of_lt (lintegral_congr fun s => ?_) (coneAff q (D * (d / 2 - n + 1)) (2 * D) fun k hk hkq => ?_)
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      simp only [rho2, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rcases h1 with h1 | h1
      · omega
      · have a1 : (d : ℝ) + 2 * k < 2 * n := by exact_mod_cast (by omega : d + 2 * k < 2 * n)
        nlinarith
  · refine lt_of_eq_of_lt (lintegral_congr fun s => ?_) (coneAff y (D * (n - d + 1)) (2 * D) fun k hk hkq => ?_)
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      simp only [rho2, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rcases h2 with h2 | h2
      · omega
      · have a1 : (n : ℝ) + k < d := by exact_mod_cast (by omega : n + k < d)
        nlinarith
