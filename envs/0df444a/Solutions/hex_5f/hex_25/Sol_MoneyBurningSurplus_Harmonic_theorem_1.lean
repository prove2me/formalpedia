-- Prove2me | solution 1 for MoneyBurningSurplus.Harmonic.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:27:16.392544+00:00
-- url     : https://prove2.me/submissions/29e832c7-19ed-4891-ba0a-dad79b349a70

import Mathlib
import Theorems.hex_db.hex_86.Thm_MoneyBurningSurplus_Harmonic_equation_1
import Theorems.hex_a2.hex_9d.Thm_MoneyBurningSurplus_Harmonic_vcg_utility_eq

namespace MBThm1Aux
open MoneyBurningSurplus.Harmonic Finset

/-- reports inside R determine outcome and payments on R -/
theorem welfare_congr {n : ℕ} {O : Type*} [Fintype O] [Nonempty O] [DecidableEq O]
    (v w : Fin n → O → ℝ) (T : Finset (Fin n)) (h : ∀ j ∈ T, v j = w j) :
    welfare v T = welfare w T := by
  unfold welfare
  congr 1
  funext o
  exact Finset.sum_congr rfl (fun j hj => by rw [h j hj])

theorem maximizers_congr {n : ℕ} {O : Type*} [Fintype O] [Nonempty O] [DecidableEq O]
    (v w : Fin n → O → ℝ) (T : Finset (Fin n)) (h : ∀ j ∈ T, v j = w j) :
    maximizers v T = maximizers w T := by
  unfold maximizers
  rw [welfare_congr v w T h]
  congr 1
  funext o
  rw [Finset.sum_congr rfl (fun j hj => by rw [h j hj])]

theorem outcome_congr {n : ℕ} {O : Type*} [Fintype O] [Nonempty O] [DecidableEq O]
    (tb : Finset O → O) (v w : Fin n → O → ℝ) (T : Finset (Fin n)) (h : ∀ j ∈ T, v j = w j) :
    vcgOutcome tb T v = vcgOutcome tb T w := by
  unfold vcgOutcome
  rw [maximizers_congr v w T h]

theorem sum_le_welfare {n : ℕ} {O : Type*} [Fintype O] [Nonempty O] [DecidableEq O]
    (v : Fin n → O → ℝ) (T : Finset (Fin n)) (o : O) :
    (∑ j ∈ T, v j o) ≤ welfare v T :=
  Finset.le_sup' (fun o => ∑ j ∈ T, v j o) (Finset.mem_univ o)

theorem welfare_erase_le {n : ℕ} {O : Type*} [Fintype O] [Nonempty O] [DecidableEq O]
    (v : Fin n → O → ℝ) (hv : AGT.IsValProfile valuationDomain v)
    (R : Finset (Fin n)) (i : Fin n) (hi : i ∈ R) :
    welfare v (R.erase i) ≤ welfare v R := by
  obtain ⟨o, _, ho⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset O).Nonempty)
      (fun o => ∑ j ∈ R.erase i, v j o)
  have e : welfare v (R.erase i) = ∑ j ∈ R.erase i, v j o := ho
  rw [e]
  have hsum := Finset.add_sum_erase R (fun j => v j o) hi
  have := sum_le_welfare v R o
  have hvi : 0 ≤ v i o := hv i o
  linarith

end MBThm1Aux

open MoneyBurningSurplus.Harmonic Finset MBThm1Aux

theorem solution
    {n : ℕ} (hn : 2 ≤ n) {O : Type*} [Fintype O] [Nonempty O] [DecidableEq O]
    (tb : Finset O → O) (htb : IsTieBreak tb) :
    (∀ k ∈ Finset.Icc 1 n,
      ∀ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        AGT.MechIncentiveCompatible valuationDomain (vcgOutcome tb R) (hasmPay tb R) ∧
        AGT.IndividuallyRational valuationDomain (vcgOutcome tb R) (hasmPay tb R) ∧
        AGT.NoPositiveTransfers valuationDomain (vcgOutcome tb R) (hasmPay tb R)) ∧
    (∀ v : Fin n → O → ℝ, AGT.IsValProfile valuationDomain v →
      welfare v Finset.univ / (harmonic n : ℝ) ≤ expectedResidualSurplus tb v) := by
  refine ⟨fun k _ R _ => ⟨?_, ?_, ?_⟩, ?_⟩
  · -- incentive compatibility
    intro v hv i v' hv'
    by_cases hi : i ∈ R
    · rw [vcg_utility_eq hn tb htb v hv R i hi]
      set w := Function.update v i v'
      have hpay : hasmPay tb R i w = welfare v (R.erase i) -
          ∑ j ∈ R.erase i, v j (vcgOutcome tb R w) := by
        simp only [hasmPay, hi, ↓reduceIte]
        rw [welfare_congr w v (R.erase i) (fun j hj => by
          simp [w, Function.update_of_ne (Finset.ne_of_mem_erase hj)])]
        congr 1
        exact Finset.sum_congr rfl (fun j hj => by
          simp [w, Function.update_of_ne (Finset.ne_of_mem_erase hj)])
      rw [hpay]
      have hsum := Finset.add_sum_erase R (fun j => v j (vcgOutcome tb R w)) hi
      have := sum_le_welfare v R (vcgOutcome tb R w)
      linarith
    · have hc : ∀ j ∈ R, Function.update v i v' j = v j := fun j hj => by
        exact Function.update_of_ne (by rintro rfl; exact hi hj) _ _
      rw [outcome_congr tb _ v R hc]
      simp [hasmPay, hi]
  · -- individual rationality
    intro v hv i
    by_cases hi : i ∈ R
    · rw [vcg_utility_eq hn tb htb v hv R i hi]
      linarith [welfare_erase_le v hv R i hi]
    · simp only [hasmPay, hi, ↓reduceIte, sub_zero]
      exact hv i _
  · -- no positive transfers
    intro v hv i
    by_cases hi : i ∈ R
    · simp only [hasmPay, hi, ↓reduceIte, sub_nonneg]
      exact sum_le_welfare v _ _
    · simp [hasmPay, hi]
  · intro v hv
    rw [← equation_1 hn tb htb v hv]
    unfold expectedResidualSurplus sampledUtility
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hk' := Finset.mem_Icc.1 hk
    have hp : 0 ≤ hasmProb n k := by
      unfold hasmProb
      have : (0 : ℝ) ≤ (harmonic n : ℝ) := by exact_mod_cast (harmonic_pos (by omega)).le
      positivity
    refine mul_le_mul_of_nonneg_left ?_ hp
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum (fun R _ => ?_)
    rw [← Finset.sum_add_sum_compl R]
    have : 0 ≤ ∑ i ∈ Rᶜ, (v i (vcgOutcome tb R v) - hasmPay tb R i v) := by
      refine Finset.sum_nonneg (fun i hi => ?_)
      have hi' : i ∉ R := Finset.mem_compl.1 hi
      simp only [hasmPay, hi', ↓reduceIte, sub_zero]
      exact hv i _
    linarith

