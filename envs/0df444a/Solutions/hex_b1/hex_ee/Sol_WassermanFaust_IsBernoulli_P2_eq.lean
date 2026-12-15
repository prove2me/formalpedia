-- Prove2me | solution 1 for WassermanFaust.IsBernoulli.P2_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:10:38.307802+00:00
-- url     : https://prove2.me/submissions/dafc060e-50ce-4e3a-a8d5-76dc4ec64518

import Mathlib
import Definitions.hex_36.hex_3e.Def_WF_Bernoulli
import Theorems.hex_51.hex_df.Thm_WassermanFaust_subgraphClass_pair
import Theorems.hex_56.hex_81.Thm_WassermanFaust_IsBernoulli_prob_dyad

section
open Finset MeasureTheory ProbabilityTheory HollandLeinhardt

namespace WassermanFaust

section Homogeneous

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

end Homogeneous

variable {g : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}

omit [IsProbabilityMeasure μ] in
lemma IsBernoulli.measurable_arcs (hX : IsBernoulli μ X p) (x) : Measurable (arcs X x) :=
  hX.measurable _ _

/-- Every `2`-subset is a pair `{a, b}` with `a ≠ b`. -/
lemma exists_pair {K : Finset (Fin g)} (hK : K ∈ subsets (Fin g) 2) :
    ∃ a b, a ≠ b ∧ K = {a, b} :=
  card_eq_two.mp (mem_powersetCard.mp hK).2

lemma IsBernoulli.P_eq (hX : IsBernoulli μ X p) {K : Finset (Fin g)} (hK : K ∈ subsets (Fin g) 2)
    (u : IsoClass 2) : P μ (subgraphClass 2 X) K u = dyadProb p u := by
  obtain ⟨a, b, hab, rfl⟩ := exists_pair hK
  simp only [P, subgraphClass_pair X _ hab]
  exact hX.prob_dyad hab u

end WassermanFaust
end

open Finset MeasureTheory ProbabilityTheory HollandLeinhardt
open WassermanFaust
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}
theorem solution (hX : IsBernoulli μ X p) {K L : Finset (Fin g)}
    (hK : K ∈ subsets (Fin g) 2) (hL : L ∈ subsets (Fin g) 2) (hKL : K ≠ L) (u v : IsoClass 2) :
    P2 μ (subgraphClass 2 X) K L u v = dyadProb p u * dyadProb p v := by
  obtain ⟨a, b, hab, rfl⟩ := exists_pair hK
  obtain ⟨c, d, hcd, rfl⟩ := exists_pair hL
  rw [← hX.P_eq hK u, ← hX.P_eq hL v]
  let I := {x : Fin g × Fin g // x.1 ≠ x.2}
  let S : Finset I := {⟨(a, b), hab⟩, ⟨(b, a), hab.symm⟩}
  let T : Finset I := {⟨(c, d), hcd⟩, ⟨(d, c), hcd.symm⟩}
  have hST : Disjoint S T := by
    rw [disjoint_left]
    intro x hxS hxT
    simp only [S, T, mem_insert, mem_singleton] at hxS hxT
    apply hKL
    rcases hxS with rfl | rfl <;> rcases hxT with h | h <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val h)
    all_goals first | rfl | exact pair_comm _ _
  have hind := hX.indep.indepFun_finset S T hST hX.measurable_arcs
  have hab' : (⟨(a, b), hab⟩ : I) ∈ S := by simp [S]
  have hba' : (⟨(b, a), hab.symm⟩ : I) ∈ S := by simp [S]
  have hcd' : (⟨(c, d), hcd⟩ : I) ∈ T := by simp [T]
  have hdc' : (⟨(d, c), hcd.symm⟩ : I) ∈ T := by simp [T]
  have hEK : {ω | subgraphClass 2 X ω {a, b} = u} = (fun ω (i : S) => arcs X i ω) ⁻¹'
      {t | dyadOf (t ⟨_, hab'⟩) (t ⟨_, hba'⟩) = u} := by
    ext ω; simp [subgraphClass_pair X ω hab, arcs]
  have hEL : {ω | subgraphClass 2 X ω {c, d} = v} = (fun ω (i : T) => arcs X i ω) ⁻¹'
      {t | dyadOf (t ⟨_, hcd'⟩) (t ⟨_, hdc'⟩) = v} := by
    ext ω; simp [subgraphClass_pair X ω hcd, arcs]
  simp only [P2, P]
  rw [show {ω | subgraphClass 2 X ω {a, b} = u ∧ subgraphClass 2 X ω {c, d} = v} =
      {ω | subgraphClass 2 X ω {a, b} = u} ∩ {ω | subgraphClass 2 X ω {c, d} = v} from rfl,
    hEK, hEL, measureReal_def, hind.measure_inter_preimage_eq_mul _ _
      (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet, ENNReal.toReal_mul]
  rfl
