-- Prove2me | solution 1 for Mata2024.Bridges.switchEpochDiscountGeometric
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:14:55.809622+00:00
-- url     : https://prove2.me/submissions/d1abcfae-07c4-4e0d-ba71-01adbcc96757

import Theorems.hex_f8.hex_de.Thm_Mata2024_Bridges_exponentialDiscountStrict
import Theorems.hex_26.hex_91.Thm_Mata2024_Bridges_finiteStateIntegralPartition
import Theorems.hex_12.hex_e6.Thm_Mata2024_Bridges_weightedHoldTransform
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (a : ℝ) (ha : 0 < a) :
    ∃ ρ : ℝ≥0∞, ρ < 1 ∧ ∀ n : ℕ,
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ))) ∂S.Pmap i) ≤ ρ^n := by
  classical
  let P := S.Pmap i
  letI : IsProbabilityMeasure P := (hS.2.2.1 i).2.1
  letI : Nonempty E := hS.1
  let U (n : ℕ) (ω : Ω) := ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))
  let I (n : ℕ) := ∫⁻ ω,U n ω ∂P
  let B (n : ℕ) (j : E) := {ω | S.state n ω = j}
  let l (j : E) := ∫⁻ t, ENNReal.ofReal (Real.exp (-a*t)) ∂expMeasure (exitRate S j)
  let c (j k : E) := ENNReal.ofReal (S.rate j k / exitRate S j)
  let ρ := sSup (Set.range l)
  have he (j : E) : 0 < exitRate S j := (hS.2.2.1 j).2.2.2.1
  have hr (j : E) : l j < 1 := Mata2024.Bridges.exponentialDiscountStrict a _ ha (he j)
  have hR : ρ < 1 := by
    obtain ⟨j,h⟩ := (Set.range_nonempty l).csSup_mem (Set.finite_range l)
    change sSup (Set.range l) < 1
    rw [← h]
    exact hr j
  have hK (j : E) : l j ≤ ρ := le_sSup (mem_range_self j)
  have hB (n : ℕ) (j : E) : MeasurableSet (B n j) :=
    ((hS.2.1 {j}).preimage ((hS.2.2.2.1 n).1))
  have hSum (j : E) : ∑ k ∈ Finset.univ.filter (fun k : E => k ≠ j), c j k = 1 := by
    have H (k : E) (hk : k ∈ Finset.univ.filter (fun k : E => k ≠ j)) :
        0 ≤ S.rate j k / exitRate S j :=
      div_nonneg (((hS.2.2.1 j).2.2.2.2 k (Finset.mem_filter.mp hk).2.symm).1) (he j).le
    dsimp [c]
    rw [← ENNReal.ofReal_sum_of_nonneg H,← Finset.sum_div]
    change ENNReal.ofReal (exitRate S j / exitRate S j) = 1
    rw [div_self (ne_of_gt (he j)),ENNReal.ofReal_one]
  have hI0 : I 0 = 1 := by simp [I,U,epoch]
  have hStep (n : ℕ) : I (n+1) ≤ ρ*I n := by
    have hP (m : ℕ) : (∫⁻ ω,U m ω ∂P) = ∑ j : E, ∫⁻ ω in B n j,U m ω ∂P :=
      Mata2024.Bridges.finiteStateIntegralPartition P (S.state n) (hB n) (U m)
    have hP' (j : E) :
        (∫⁻ ω in B n j,U (n+1) ω ∂P) =
          ∑ k ∈ Finset.univ.filter (fun k : E => k ≠ j), ∫⁻ ω in B n j ∩ B (n+1) k,U (n+1) ω ∂P := by
      have H := Mata2024.Bridges.finiteStateIntegralPartition (P.restrict (B n j)) (S.state (n+1))
        (hB (n+1)) (U (n+1))
      change _ = ∑ k : E, ∫⁻ ω in B (n+1) k,U (n+1) ω ∂P.restrict (B n j) at H
      simp_rw [Measure.restrict_restrict (hB (n+1) _),inter_comm (B (n+1) _)] at H
      rw [H]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk hk'
      have hkj : k = j := by
        by_contra hn
        exact hk' (Finset.mem_filter.mpr ⟨hk,hn⟩)
      subst k
      have hnull : P (B n j ∩ B (n+1) j) = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hS.2.2.2.2.2.2.1 i] with ω ho
        intro h
        exact (ho.2.1 n).2 (h.2.trans h.1.symm)
      rw [Measure.restrict_eq_zero.mpr hnull,lintegral_zero_measure]
    change (∫⁻ ω,U (n+1) ω ∂P) ≤ ρ*(∫⁻ ω,U n ω ∂P)
    rw [hP (n+1),hP n,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [hP' j]
    let z := ∫⁻ ω in B n j,U n ω ∂P
    have hC (k : E) (hk : k ∈ Finset.univ.filter (fun k : E => k ≠ j)) :
        (∫⁻ ω in B n j ∩ B (n+1) k,U (n+1) ω ∂P) = c j k*z*l j :=
      Mata2024.Bridges.weightedHoldTransform S hS i j k (Finset.mem_filter.mp hk).2.symm n a
    calc
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k : E => k ≠ j), c j k*z*ρ := by
        exact Finset.sum_le_sum (fun k hk => (hC k hk).le.trans (by gcongr; exact hK j))
      _ = ρ*z := by rw [← Finset.sum_mul,← Finset.sum_mul,hSum,one_mul,mul_comm]
  refine ⟨ρ,hR,?_⟩
  intro n
  change I n ≤ ρ^n
  induction n with
  | zero => rw [hI0,pow_zero]
  | succ n ih =>
    exact (hStep n).trans (by rw [pow_succ']; gcongr)
