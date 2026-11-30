-- Prove2me | solution 1 for NullConeCap.signed_limit_of_regulated_cap
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:24:35.972181+00:00
-- url     : https://prove2.me/submissions/a58dcf90-a489-4492-a5be-aad777d64244

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Filter
open scoped Topology


namespace NullConeCut
theorem finite_labels_of_bounded_weight {ι : Type*} (weight : ι → ℝ) {m B : ℝ}
    (positive : 0 < m) (floor : ∀ i, m ≤ weight i)
    (bounded : ∀ P : Finset ι, ∑ i ∈ P, weight i ≤ B) : Finite ι := by
  classical
  by_contra h
  let : Infinite ι := not_finite_iff_infinite.mp h
  obtain ⟨n, hn⟩ := exists_nat_gt (B / m)
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq ι n
  apply ((div_lt_iff₀ positive).mp hn).not_ge
  calc
    (n : ℝ) * m = ∑ _i ∈ P, m := by simp [hP]
    _ ≤ ∑ i ∈ P, weight i := Finset.sum_le_sum (fun i _ => floor i)
    _ ≤ B := bounded P
end NullConeCut

namespace NullConeCap
open Filter
open scoped Topology
noncomputable section

variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [InnerProductSpace ℂ E] in
/-- Only fixed-label convergence and one uniform bound on regulated finite tests
are used to pass the inequality to the exact cap. -/
theorem finite_test_bound_of_regulators {F : Filter κ} [F.NeBot]
    (column : κ → ι → E) (exactColumn : ι → E) (B : ℝ)
    (fixed : ∀ i, Tendsto (fun a => column a i) F (𝓝 (exactColumn i)))
    (bounded : ∀ᶠ a in F, ∀ P : Finset ι, ∑ i ∈ P, ‖column a i‖ ^ 2 ≤ B)
    (P : Finset ι) : ∑ i ∈ P, ‖exactColumn i‖ ^ 2 ≤ B := by
  have h := tendsto_finsetSum P (fun i _ => (fixed i).norm.pow 2)
  exact le_of_tendsto h (bounded.mono fun a ha => ha P)

/-- In the doubled finite cut (D.22), distinct reflected right labels make the
columns orthogonal even when their outgoing cap vectors overlap. -/
theorem reflected_norm (v : ι → E) (orth : ∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0)
    (S : Finset ι) : ‖∑ i ∈ S, v i‖ ^ 2 = ∑ i ∈ S, ‖v i‖ ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hz : inner ℂ (v i) (∑ j ∈ S, v j) = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun j hj => orth i j (fun h => hi (h.symm ▸ hj))
    simp only [Finset.sum_insert hi]
    rw [@norm_add_sq ℂ, hz, ih]
    simp

theorem test_le_reflected_norm (v : ι → E) (S : Finset ι)
    (orth : ∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0)
    (outside : ∀ i, i ∉ S → v i = 0) (P : Finset ι) :
    ∑ i ∈ P, ‖v i‖ ^ 2 ≤ ‖∑ i ∈ S, v i‖ ^ 2 := by
  classical
  rw [reflected_norm v orth]
  calc
    _ ≤ ∑ i ∈ P ∪ S, ‖v i‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
      Finset.subset_union_left (fun i _ _ => sq_nonneg _)
    _ = _ := (Finset.sum_subset Finset.subset_union_right (fun i _ hi => by simp [outside i hi])).symm


theorem covered_by_cycles {Cycle : Type*} (owner : ι → Cycle)
    (cut : Finset Cycle → Finset ι) (members : ∀ P i, i ∈ cut P ↔ owner i ∈ P)
    (i : ι) : ∀ᶠ P in (atTop : Filter (Finset Cycle)), i ∈ cut P := by
  classical
  filter_upwards [eventually_ge_atTop ({owner i} : Finset Cycle)] with P h
  exact (members P i).2 (h (Finset.mem_singleton_self _))

def amplitude (X : E →L[ℂ] E) (v : E) : ℝ := (inner ℂ v (X v)).re

/-- Closed sewing for a bounded insertion from an independently regulated geometric
amplitude. Each regulated state is assembled from its finitely many physical
columns. This excludes an extra component invisible to all one-boundary tests.
Finite dimension and convergence of the physical cut net are both conclusions. -/
theorem checked_signed_limit_of_regulated_cap {F : Filter κ} [F.NeBot]
    {Cycle : Type*} (owner : ι → Cycle) (cut : Finset Cycle → Finset ι)
    (members : ∀ P i, i ∈ cut P ↔ owner i ∈ P)
    (column : κ → ι → E) (exactColumn : ι → E)
    (support : κ → Finset ι) (state : κ → E) (X : E →L[ℂ] E) (Z B m : ℝ)
    (hm : 0 < m) (floor : ∀ i, m ≤ ‖exactColumn i‖ ^ 2)
    (fixed : ∀ i, Tendsto (fun a => column a i) F (𝓝 (exactColumn i)))
    (bounded : ∀ᶠ a in F, ‖state a‖ ^ 2 ≤ B)
    (orth : ∀ a i j, i ≠ j → inner ℂ (column a i) (column a j) = 0)
    (outside : ∀ a i, i ∉ support a → column a i = 0)
    (assemble : ∀ a, state a = ∑ i ∈ support a, column a i)
    (geometry : Tendsto (fun a => amplitude X (state a)) F (𝓝 Z)) :
    Finite ι ∧ Tendsto (fun P => amplitude X (∑ i ∈ cut P, exactColumn i)) atTop (𝓝 Z) := by
  classical
  have tests : ∀ᶠ a in F, ∀ P : Finset ι, ∑ i ∈ P, ‖column a i‖ ^ 2 ≤ B := by
    filter_upwards [bounded] with a ha P
    rw [assemble a] at ha
    exact (test_le_reflected_norm (column a) (support a) (orth a) (outside a) P).trans ha
  have finite := NullConeCut.finite_labels_of_bounded_weight (fun i => ‖exactColumn i‖ ^ 2) hm floor
    (finite_test_bound_of_regulators column exactColumn B fixed tests)
  refine ⟨finite, ?_⟩
  let : Finite ι := finite
  let := Fintype.ofFinite ι
  have allCols (a : κ) : state a = ∑ i, column a i := by
    rw [assemble]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => outside a i hi)
  have hv : Tendsto state F (𝓝 (∑ i, exactColumn i)) := by
    simpa only [funext allCols] using (tendsto_finsetSum Finset.univ (fun i _ => fixed i))
  have hx : Tendsto (fun a => amplitude X (state a)) F (𝓝 (amplitude X (∑ i, exactColumn i))) :=
    (Complex.continuous_re.tendsto _).comp (hv.inner ((X.continuous.tendsto _).comp hv))
  have value : amplitude X (∑ i, exactColumn i) = Z := tendsto_nhds_unique hx geometry
  have net_all : ∀ᶠ P in (atTop : Filter (Finset Cycle)), cut P = Finset.univ := by
    have h := (Filter.eventually_all).2 (covered_by_cycles owner cut members)
    exact h.mono fun P hP => Finset.eq_univ_of_forall hP
  apply tendsto_const_nhds.congr'
  filter_upwards [net_all] with P hP
  rw [hP, value]

end
end NullConeCap


theorem solution {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]  {F : Filter κ} [F.NeBot]
    {Cycle : Type*} (owner : ι → Cycle) (cut : Finset Cycle → Finset ι)
    (members : ∀ P i, i ∈ cut P ↔ owner i ∈ P)
    (column : κ → ι → E) (exactColumn : ι → E)
    (support : κ → Finset ι) (state : κ → E) (X : E →L[ℂ] E) (Z B m : ℝ)
    (hm : 0 < m) (floor : ∀ i, m ≤ ‖exactColumn i‖ ^ 2)
    (fixed : ∀ i, Tendsto (fun a => column a i) F (𝓝 (exactColumn i)))
    (bounded : ∀ᶠ a in F, ‖state a‖ ^ 2 ≤ B)
    (orth : ∀ a i j, i ≠ j → inner ℂ (column a i) (column a j) = 0)
    (outside : ∀ a i, i ∉ support a → column a i = 0)
    (assemble : ∀ a, state a = ∑ i ∈ support a, column a i)
    (geometry : Tendsto (fun a => (inner ℂ (state a) (X (state a))).re) F (𝓝 Z)) :
    Finite ι ∧ Tendsto (fun P => let v := ∑ i ∈ cut P, exactColumn i; (inner ℂ v (X v)).re) atTop (𝓝 Z) := by
  exact NullConeCap.checked_signed_limit_of_regulated_cap owner cut members column exactColumn support state X Z B m hm floor fixed bounded orth outside assemble geometry
