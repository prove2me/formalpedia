-- Prove2me | solution 1 for NullConeFixedAreaComparison.regular_occupation_cutoffs_stabilize
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T20:12:17.00051+00:00
-- url     : https://prove2.me/submissions/12d4c34b-3b26-4a2b-9621-bebe5b8f3483

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

open Filter
open scoped Topology BigOperators

namespace NullConeFixedAreaComparison

noncomputable section

variable {Mode : Type*}

/-- Dimensionless regular radiative energy of a finitely supported occupation. -/
def energy (frequency : Mode → ℝ) (occupation : Mode →₀ ℕ) : ℝ :=
  occupation.sum fun i n => frequency i * (n : ℝ)

def admitted (frequency : Mode → ℝ) (budget : ℝ) : Set (Mode →₀ ℕ) :=
  {occupation | energy frequency occupation ≤ budget}

def retained (frequency : Mode → ℝ) (budget : ℝ) (radial angular : Finset Mode) :
    Set (Mode →₀ ℕ) :=
  {occupation | occupation ∈ admitted frequency budget ∧
    ∀ i ∈ occupation.support, i ∈ radial ∧ i ∈ angular}

theorem vacuum_admitted (frequency : Mode → ℝ) {budget : ℝ} (h : 0 ≤ budget) :
    (0 : Mode →₀ ℕ) ∈ admitted frequency budget := by
  simpa [admitted, energy] using h

theorem occupied_frequency_le_energy (frequency : Mode → ℝ)
    (nonneg : ∀ i, 0 ≤ frequency i) (h : Mode →₀ ℕ) {i : Mode} (hi : i ∈ h.support) :
    frequency i ≤ energy frequency h := by
  have hn : (1 : ℝ) ≤ (h i : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  unfold energy Finsupp.sum
  calc
    frequency i = frequency i * 1 := by simp
    _ ≤ frequency i * (h i : ℝ) := mul_le_mul_of_nonneg_left hn (nonneg i)
    _ ≤ ∑ j ∈ h.support, frequency j * (h j : ℝ) :=
      Finset.single_le_sum (f := fun j => frequency j * (h j : ℝ))
        (fun j _ => mul_nonneg (nonneg j) (Nat.cast_nonneg _)) hi

/-- Positive gap and finite one-particle sublevels imply finiteness of the
complete occupation sublevel, without choosing angular or radial cutoffs. -/
theorem finite_admitted (frequency : Mode → ℝ) {budget gap : ℝ}
    (hbudget : 0 ≤ budget) (hgap : 0 < gap)
    (gap_le : ∀ i, gap ≤ frequency i)
    (low_finite : {i | frequency i ≤ budget}.Finite) :
    (admitted frequency budget).Finite := by
  classical
  let Low := {i : Mode // frequency i ≤ budget}
  have : Finite Low := Set.finite_coe_iff.mpr low_finite
  obtain ⟨K, hK⟩ := exists_nat_gt (budget / gap)
  have occup_bound (n : admitted frequency budget) (i : Mode) : n.1 i < K := by
    have weighted : (n.1 i : ℝ) * gap ≤ budget := by
      by_cases hi : i ∈ n.1.support
      · calc
          (n.1 i : ℝ) * gap ≤ (n.1 i : ℝ) * frequency i :=
            mul_le_mul_of_nonneg_left (gap_le i) (Nat.cast_nonneg _)
          _ = frequency i * (n.1 i : ℝ) := mul_comm _ _
          _ ≤ energy frequency n.1 := by
            unfold energy Finsupp.sum
            exact Finset.single_le_sum
              (fun j _ => mul_nonneg (hgap.le.trans (gap_le j)) (Nat.cast_nonneg _)) hi
          _ ≤ budget := n.2
      · have hz : n.1 i = 0 := by
          by_contra hn
          exact hi (Finsupp.mem_support_iff.mpr hn)
        simpa [hz] using hbudget
    have hreal : (n.1 i : ℝ) < (K : ℝ) := ((le_div_iff₀ hgap).2 weighted).trans_lt hK
    exact_mod_cast hreal
  let encode (n : admitted frequency budget) (i : Low) : Fin K :=
    ⟨n.1 i.1, occup_bound n i.1⟩
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective encode ?_
  intro a b hab
  apply Subtype.ext
  ext i
  by_cases hi : frequency i ≤ budget
  · exact congrArg Fin.val (congrFun hab ⟨i, hi⟩)
  · have vanish (n : admitted frequency budget) : n.1 i = 0 := by
      by_contra hni
      exact hi ((occupied_frequency_le_energy frequency
        (fun j => hgap.le.trans (gap_le j)) n.1 (Finsupp.mem_support_iff.mpr hni)).trans n.2)
    exact (vanish a).trans (vanish b).symm

/-- Both cutoffs can be removed jointly: once they contain the finite union of
supports, the admitted set is exactly the full finite sublevel. -/
theorem eventually_remove_both_cutoffs {Cut : Type*} {f : Filter Cut}
    (frequency : Mode → ℝ) (budget : ℝ) (radial angular : Cut → Finset Mode)
    (hfinite : (admitted frequency budget).Finite)
    (hr : ∀ i, ∀ᶠ c in f, i ∈ radial c)
    (ha : ∀ i, ∀ᶠ c in f, i ∈ angular c) :
    ∀ᶠ c in f, retained frequency budget (radial c) (angular c) = admitted frequency budget := by
  classical
  let support := hfinite.toFinset.biUnion Finsupp.support
  have covers : ∀ᶠ c in f, ∀ i ∈ support, i ∈ radial c ∧ i ∈ angular c :=
    (eventually_all_finset support).2 (fun i _ => (hr i).and (ha i))
  filter_upwards [covers] with c hc
  ext n
  constructor
  · exact fun hn => hn.1
  · intro hn
    refine ⟨hn, fun i hi => hc i ?_⟩
    exact Finset.mem_biUnion.mpr ⟨n, hfinite.mem_toFinset.mpr hn, hi⟩


end
end NullConeFixedAreaComparison

theorem solution {Mode Cut : Type*} {f : Filter Cut}
    (frequency : Mode → ℝ) {budget gap : ℝ} (radial angular : Cut → Finset Mode)
    (hbudget : 0 ≤ budget) (hgap : 0 < gap) (gap_le : ∀ i, gap ≤ frequency i)
    (low_finite : {i | frequency i ≤ budget}.Finite)
    (hr : ∀ i, ∀ᶠ c in f, i ∈ radial c)
    (ha : ∀ i, ∀ᶠ c in f, i ∈ angular c) :
    let full : Set (Mode →₀ ℕ) :=
      {n | n.sum (fun i k => frequency i * (k : ℝ)) ≤ budget}
    full.Finite ∧
      ∀ᶠ c in f, {n | n ∈ full ∧ ∀ i ∈ n.support, i ∈ radial c ∧ i ∈ angular c} = full := by
  have finite := NullConeFixedAreaComparison.finite_admitted frequency hbudget hgap gap_le low_finite
  exact ⟨finite, NullConeFixedAreaComparison.eventually_remove_both_cutoffs
    frequency budget radial angular finite hr ha⟩
