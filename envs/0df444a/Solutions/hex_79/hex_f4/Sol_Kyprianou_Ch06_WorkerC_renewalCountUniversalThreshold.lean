-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.renewalCountUniversalThreshold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:39:12.650345+00:00
-- url     : https://prove2.me/submissions/ae849cd6-e5d1-4e0d-9fd9-7008ddb8bcdb

import Theorems.hex_86.hex_8a.Thm_AvramDividend_Classical_avram_a06_uniform_driver_on_real_sequence_product
import Theorems.hex_9a.hex_47.Thm_levy_foundations_compoundDriverArrivalDiverges
import Mathlib.Probability.Independence.InfinitePi
open MeasureTheory Measure ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Arbitrary iid exponential waits have finite renewal counts and exact
arrival thresholds on a common conull event. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (W : Nat → Omega → Real) (hW : ∀ n, Measurable (W n))
    (hI : iIndepFun W P) (hLaw : ∀ n, HasLaw (W n) (expMeasure 1) P)
    (hpos : ∀ᵐ w ∂P, ∀ n, 0 < W n w) :
    ∀ᵐ w ∂P, ∀ u : Real, ∀ k : Nat,
      k < LevyFoundations.jumpCount (fun n => LevyFoundations.arrival W n w) u ↔
        (∑ i ∈ Finset.range (k+1), W i w) ≤ u := by
  classical
  obtain ⟨Q,U,V,hQ,hDriver⟩ :=
    AvramDividend.Classical.avram_a06_uniform_driver_on_real_sequence_product
  letI := hQ
  let a : Omega → Nat → Real := fun w j => W j w
  let b : ((Nat → Real) × (Nat → Real)) → Nat → Real := fun w j => U j w
  have ha : Measurable a := measurable_pi_lambda _ hW
  have hb : Measurable b := measurable_pi_lambda _ hDriver.measurable_interarrival
  have hUI : iIndepFun U Q := by
    change iIndepFun (fun j : Nat => Sum.elim U V (Sum.inl j)) Q
    have hi : iIndepFun (fun j : Nat ⊕ Nat => Sum.elim U V j) Q := hDriver.indep
    exact iIndepFun.precomp (g := fun j : Nat => (Sum.inl j : Nat ⊕ Nat)) Sum.inl_injective hi
  have he : P.map a = Q.map b := by
    rw [hI.map_fun_eq_infinitePi_map hW,hUI.map_fun_eq_infinitePi_map hDriver.measurable_interarrival]
    congr 1
    funext j
    exact (hLaw j).map_eq.trans (hDriver.law_interarrival j).map_eq.symm
  let E : Set (Nat → Real) := {z | ∀ m : Nat, ∃ n : Nat,
    (m : Real) < ∑ j ∈ Finset.range (n+1), z j}
  have hE : MeasurableSet E := by
    rw [show E = ⋂ m : Nat, ⋃ n : Nat,
      {z : Nat → Real | (m : Real) < ∑ j ∈ Finset.range (n+1), z j} from by
        ext z; simp [E]]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
  have hdiv := levy_foundations_compoundDriverArrivalDiverges hDriver
    (show (0 : NNReal) < 1 from zero_lt_one)
  have hQB : ∀ᵐ w ∂Q, b w ∈ E := by
    filter_upwards [hdiv] with w hw
    intro m
    obtain ⟨n,hn⟩ := (eventually_atTop.1 ((tendsto_atTop.1 hw) ((m : Real)+1)))
    exact ⟨n,lt_of_lt_of_le (by linarith) (hn n le_rfl)⟩
  have hPA : ∀ᵐ w ∂P, a w ∈ E := by
    apply (mem_ae_iff_prob_eq_one (ha hE)).2
    rw [← Measure.map_apply ha hE,he,Measure.map_apply hb hE]
    exact (mem_ae_iff_prob_eq_one (hb hE)).1 hQB
  filter_upwards [hpos,hPA] with w hp hd
  intro u k
  let S : Nat → Real := fun n => ∑ j ∈ Finset.range (n+1), W j w
  let A : Set Nat := {n | u < S n}
  have hA : A.Nonempty := by
    obtain ⟨m,hm⟩ := exists_nat_gt u
    obtain ⟨n,hn⟩ := hd m
    exact ⟨n,hm.trans hn⟩
  have hm : Monotone S := by
    intro i j hij
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (Nat.succ_le_succ hij)) (fun n _ _ => (hp n).le)
  change k < sInf A ↔ S k ≤ u
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge (Nat.sInf_le (show k ∈ A from hn))) h
  · intro h
    by_contra! hn
    have hs := Nat.sInf_mem hA
    exact (not_lt_of_ge ( (hm hn).trans h)) hs
