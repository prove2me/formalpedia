-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P63.varyingReference
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T04:34:36.068308+00:00
-- url     : https://prove2.me/submissions/bac091a6-c5e7-4739-81cc-fa55a329d09c

import Theorems.hex_8f.hex_3e.Thm_QAlgorithms_Papers_Independent_Information100_P63_concentrationControlsDefect
import Definitions.hex_25.hex_7e.Def_QAlgorithms_Papers_Independent_Information100_P63
noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder

open Filter MeasureTheory

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P63

attribute [local instance] Classical.propDecidable Classical.decEq

open Real
private lemma positiveBound (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1) :
    0 ≤ x * log (log (exp 1 / x)) ∧
    x * log (log (exp 1 / x)) ≤ x + negMulLog x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  rw [log_div (exp_pos _).ne' hx.ne',log_exp]
  have hi : 1 ≤ 1 - log x := by linarith [log_nonpos hx.le h]
  refine ⟨mul_nonneg hx.le (log_nonneg hi),?_⟩
  have b := mul_le_mul_of_nonneg_left (log_le_self (show 0 ≤ 1 - log x by linarith)) hx.le
  unfold negMulLog
  linarith


theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ → ℕ), (∀ n, 0 < D n) →
      ∀ (X Y : (n : ℕ) → Mat (Fin (D n))),
      (∀ n, IsDensityMatrix (X n)) → (∀ n, IsDensityMatrix (Y n)) →
      (∀ n, ∀ t : ℝ, 0 < t → logDet t (Y n) ≤ logDet t (X n)) →
      Tendsto (fun n => concentration (Y n)) atTop (nhds 0) →
      (∃ n0 : ℕ, ∀ n ≥ n0, |defect (X n) (Y n)| ≤
        C * (concentration (Y n) * (1 + Real.log (Real.log (Real.exp 1 / concentration (Y n)))))) ∧
      Tendsto (fun n => defect (X n) (Y n)) atTop (nhds 0) := by
  refine ⟨3,by norm_num,?_⟩
  intro D hD X Y hX hY hord hc
  let c := fun n => concentration (Y n)
  have hc0 (n : ℕ) : 0 ≤ c n := by
    have hn : ∀ a, 0 ≤ intervalMass (Y n) a := by
      intro a
      apply Finset.sum_nonneg
      intro i _
      split_ifs with h
      · exact h.1.le
      · exact le_rfl
    exact Real.sSup_nonneg (by rintro _ ⟨a,rfl⟩; exact hn a)
  have hb (n : ℕ) : 0 ≤ defect (X n) (Y n) := by
    have h := le_csSup (Set.finite_range (fun k : Fin (Fintype.card (Fin (D n)) + 1) =>
      lorenz (X n) k.val - lorenz (Y n) k.val)).bddAbove (Set.mem_range_self (0 : Fin (Fintype.card (Fin (D n)) + 1)))
    simpa [defect,lorenz] using h
  have he : ∀ᶠ n in atTop, c n ≤ 1 := hc.eventually (ge_mem_nhds zero_lt_one)
  have hu (n : ℕ) (hn : c n ≤ 1) :
      |defect (X n) (Y n)| ≤ 3 * (c n * (1 + log (log (exp 1 / c n)))) := by
    rw [abs_of_nonneg (hb n)]
    refine (concentrationControlsDefect _ (hD n) _ _ (hX n) (hY n) (hord n)).trans ?_
    change c n * (3 + 2 * log (log (exp 1 / c n))) ≤ _
    linarith [(positiveBound _ (hc0 n) hn).1]
  refine ⟨eventually_atTop.1 (he.mono hu),?_⟩
  have hc' : Tendsto c atTop (nhds 0) := hc
  have hg : Tendsto (fun n => 6 * c n + 3 * negMulLog (c n)) atTop (nhds 0) := by
    simpa using (hc'.const_mul 6).add ((continuous_negMulLog.continuousAt.tendsto.comp hc').const_mul 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg (Eventually.of_forall hb) ?_
  filter_upwards [he] with n hn
  have b := hu n hn
  rw [abs_of_nonneg (hb n)] at b
  linarith [(positiveBound _ (hc0 n) hn).2]

end
