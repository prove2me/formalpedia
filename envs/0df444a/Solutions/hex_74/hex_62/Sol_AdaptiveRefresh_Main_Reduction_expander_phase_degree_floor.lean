-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.expander_phase_degree_floor
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-12T02:03:52.198593+00:00
-- url     : https://prove2.me/submissions/4d0a8527-c00f-46ce-a751-02097c68f732

import Definitions.hex_33.hex_9f.Def_AdaptiveRefresh_Main_ReductionSpecification
import Definitions.hex_d2.hex_d6.Def_AdaptiveRefresh_Main_RefreshProcess


namespace AdaptiveRefresh.Main

theorem pairWeights_sum_eq_incident_weight (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v) (u : Fin n) :
    (∑ v : Fin n, pairWeights n L u v) = ((incident L u.val).map Edge.weight).sum := by
  induction L with
  | nil =>
    simp [pairWeights, incident]
  | cons e es ih =>
    have he := hL e (by simp)
    have hes : ∀ f ∈ es, f.u < n ∧ f.v < n ∧ f.u ≠ f.v :=
      fun f hf => hL f (by simp [hf])
    have ih' := ih hes
    simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih' ⊢
    rw [ih']
    simp only [incident, List.filter_cons]
    have hstep :
        (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0) =
          if e.u = u.val ∨ e.v = u.val then e.weight else 0 := by
      rcases he with ⟨hu_lt, hv_lt, huv⟩
      by_cases h1 : e.u = u.val
      · have h2 : e.v ≠ u.val := fun h => huv (h1.trans h.symm)
        have hiff : ∀ v : Fin n,
            ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.v, hv_lt⟩ := by
          intro v
          simp [h1, h2, Fin.ext_iff, eq_comm]
        simp only [h1, true_or, ↓reduceIte]
        trans ∑ v : Fin n, if v = ⟨e.v, hv_lt⟩ then e.weight else 0
        · refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v.val = e.v
          · have hv' : v = ⟨e.v, hv_lt⟩ := Fin.ext hv
            simp [hv', h2]
          · have hv' : v ≠ ⟨e.v, hv_lt⟩ := fun h => hv (congrArg Fin.val h)
            simp [hv, hv', h2, eq_comm]
        · simp
      · by_cases h2 : e.v = u.val
        · have hiff : ∀ v : Fin n,
              ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.u, hu_lt⟩ := by
            intro v
            simp [h1, h2, Fin.ext_iff, eq_comm]
          simp only [h2, or_true, ↓reduceIte]
          trans ∑ v : Fin n, if v = ⟨e.u, hu_lt⟩ then e.weight else 0
          · refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v.val = e.u
            · have hv' : v = ⟨e.u, hu_lt⟩ := Fin.ext hv
              simp [hv', h1]
            · have hv' : v ≠ ⟨e.u, hu_lt⟩ := fun h => hv (congrArg Fin.val h)
              simp [hv, hv', h1, eq_comm]
          · simp
        · simp [h1, h2]
    rw [hstep]
    by_cases hcond : e.u = u.val ∨ e.v = u.val
    · simp [hcond, add_comm]
    · simp [hcond]

theorem degree_eq_incident_weight (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v) (u : Fin n) :
    degree n L u = ((incident L u.val).map Edge.weight).sum := by
  exact pairWeights_sum_eq_incident_weight n L hL u

end AdaptiveRefresh.Main

set_option autoImplicit false

open SpectralSparsify.Sampling

namespace AdaptiveRefresh.Main.Reduction

/-- Over a phase with at least half of its starting edges, comparing the two
degree sums converts the two degree-ratio promises to a lifetime lower bound. -/
private theorem phaseDegreeFloor {V : Type*} [Fintype V] (vertices : Finset V)
    (birth current : V → ℝ) (rho delta : ℝ) (v : V)
    (hrho : 0 < rho) (hvertices : vertices.Nonempty)
    (hBirth : ∀ u ∈ vertices, delta ≤ rho * birth u)
    (hCurrent : ∀ u ∈ vertices, current u ≤ rho * current v)
    (hRetention : (∑ u ∈ vertices, birth u) ≤ 2 * (∑ u ∈ vertices, current u)) :
    delta / (2 * rho ^ 2) ≤ current v := by
  have hLower := Finset.sum_le_sum hBirth
  have hUpper := Finset.sum_le_sum hCurrent
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hLower hUpper
  have hcard : 0 < (vertices.card : ℝ) := by exact_mod_cast hvertices.card_pos
  have hTotal : (vertices.card : ℝ) * delta ≤ (vertices.card : ℝ) * (current v * (2 * rho ^ 2)) := by
    calc
      _ ≤ rho * ∑ u ∈ vertices, birth u := hLower
      _ ≤ rho * (2 * ∑ u ∈ vertices, current u) := mul_le_mul_of_nonneg_left hRetention hrho.le
      _ ≤ 2 * rho * ((vertices.card : ℝ) * (rho * current v)) := by
        rw [mul_left_comm rho 2, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hUpper (by positivity)
      _ = _ := by ring
  exact (div_le_iff₀ (by positivity : 0 < 2 * rho ^ 2)).mpr
    ((mul_le_mul_iff_right₀ hcard).mp hTotal)

private theorem degree_cons {n : ℕ} (e : Edge) (G : Graph) (u : Fin n) :
    degree n (e :: G) u = degree n G u +
      ∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)
        then e.weight else 0 := by
  simp only [degree, wDegree, pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
  exact add_comm (_ : ℝ) _

private theorem sum_degree_eq_twice_edges {n : ℕ} (G : Graph)
    (hValid : ∀ e ∈ G, e.u < n ∧ e.v < n ∧ e.u ≠ e.v)
    (hUnit : ∀ e ∈ G, e.weight = 1) :
    (∑ u : Fin n, degree n G u) = 2 * G.length := by
  induction G with
  | nil => simp [degree, wDegree, pairWeights]
  | cons e G ih =>
      obtain ⟨hu, hv, hne⟩ := hValid e List.mem_cons_self
      let u : Fin n := ⟨e.u, hu⟩
      let v : Fin n := ⟨e.v, hv⟩
      have hUV : u ≠ v := fun h => hne (congrArg Fin.val h)
      have hSum : (∑ x : Fin n, ∑ y : Fin n,
          if (e.u = x.val ∧ e.v = y.val) ∨ (e.v = x.val ∧ e.u = y.val)
          then e.weight else 0) = 2 * e.weight := by
        calc
          _ = ∑ x : Fin n, ∑ y : Fin n,
              ((if x = u ∧ y = v then e.weight else 0) +
               (if x = v ∧ y = u then e.weight else 0)) := by
            apply Finset.sum_congr rfl
            intro x _
            apply Finset.sum_congr rfl
            intro y _
            have hx : (e.u = x.val) ↔ x = u := by
              simp only [Fin.ext_iff, u]
              exact eq_comm
            have hy : (e.v = y.val) ↔ y = v := by
              simp only [Fin.ext_iff, v]
              exact eq_comm
            have hx' : (e.v = x.val) ↔ x = v := by
              simp only [Fin.ext_iff, v]
              exact eq_comm
            have hy' : (e.u = y.val) ↔ y = u := by
              simp only [Fin.ext_iff, u]
              exact eq_comm
            simp only [hx, hy, hx', hy']
            by_cases first : x = u ∧ y = v
            · rcases first with ⟨rfl, rfl⟩
              simp [hUV]
            · simp [first]
          _ = _ := by
            simp [Finset.sum_add_distrib, ite_and, two_mul]
      simp only [degree_cons, Finset.sum_add_distrib]
      rw [ih (fun f hf => hValid f (List.mem_cons_of_mem _ hf))
        (fun f hf => hUnit f (List.mem_cons_of_mem _ hf)), hSum, hUnit e List.mem_cons_self]
      push_cast [List.length_cons]
      ring

private theorem degree_eq_incident_count {n : ℕ} {G : Graph}
    (hG : ValidGraph n G) (hUnit : UnweightedInput G) (u : Fin n) :
    degree n G u = ((incident G u.val).length : ℝ) := by
  rw [degree_eq_incident_weight n G (fun e he =>
    ⟨(hG.2 e he).1, (hG.2 e he).2.1, (hG.2 e he).2.2.1⟩)]
  calc
    _ = ((incident G u.val).map fun _ => (1 : ℝ)).sum := by
      congr 1
      apply List.map_congr_left
      exact fun e he => hUnit e (List.mem_filter.mp he).1
    _ = _ := by simp

private theorem foldl_max_le_of_all (xs : List ℝ) (initial bound : ℝ)
    (hInitial : initial ≤ bound) (hEntries : ∀ x ∈ xs, x ≤ bound) :
    xs.foldl max initial ≤ bound := by
  induction xs generalizing initial with
  | nil => exact hInitial
  | cons x xs ih =>
      exact ih (max initial x) (max_le hInitial (hEntries x List.mem_cons_self))
        (fun z hz => hEntries z (List.mem_cons_of_mem _ hz))

/-- A retained phase of a decremental run keeps positive degrees within
`2 * rho^2` of the phase's initial maximum. -/
theorem _root_.solution {n : ℕ} {G₀ G : Graph} {φ rho : ℝ}
    (hrho : 0 < rho) (hG₀ : ValidGraph n G₀) (hG : ValidGraph n G)
    (hBirth : ExpanderInputs n φ rho G₀) (hCurrent : ExpanderInputs n φ rho G)
    (hSublist : G.Sublist G₀) (hRetain : G₀.length ≤ 2 * G.length)
    (v : Fin n) (hv : 0 < degree n G v) :
    initialMaxDegree n G₀ / (2 * rho ^ 2) ≤ degree n G v := by
  classical
  let vertices := Finset.univ.filter fun u : Fin n => 0 < degree n G₀ u
  have hn₀ (u : Fin n) : 0 ≤ degree n G₀ u := by
    rw [degree_eq_incident_count hG₀ hBirth.1]
    positivity
  have hn (u : Fin n) : 0 ≤ degree n G u := by
    rw [degree_eq_incident_count hG hCurrent.1]
    positivity
  have hMono (u : Fin n) : degree n G u ≤ degree n G₀ u := by
    rw [degree_eq_incident_count hG hCurrent.1, degree_eq_incident_count hG₀ hBirth.1]
    exact_mod_cast (hSublist.filter _).length_le
  have hPositive (u : Fin n) (hu : u ∉ vertices) : degree n G₀ u = 0 :=
    le_antisymm (le_of_not_gt (fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩))) (hn₀ u)
  have hSum (L : Graph) (hZero : ∀ u ∉ vertices, degree n L u = 0) :
      (∑ u ∈ vertices, degree n L u) = ∑ u : Fin n, degree n L u := by
    exact Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hZero u hu)
  refine phaseDegreeFloor vertices (degree n G₀) (degree n G) rho (initialMaxDegree n G₀)
    v hrho ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.trans_le (hMono v)⟩⟩ ?_ ?_ ?_
  · intro u hu
    have hp := (Finset.mem_filter.mp hu).2
    unfold initialMaxDegree
    apply foldl_max_le_of_all _ _ _ (mul_nonneg hrho.le hp.le)
    intro x hx
    obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hx
    exact hBirth.2.2 z u hp
  · exact fun z _ => hCurrent.2.2 z v hv
  · rw [hSum G₀ hPositive, hSum G (fun u hu => le_antisymm
      ((hMono u).trans_eq (hPositive u hu)) (hn u))]
    have hLabels {L : Graph} (hL : ValidGraph n L) (e : Edge) (he : e ∈ L) :
        e.u < n ∧ e.v < n ∧ e.u ≠ e.v :=
      ⟨(hL.2 e he).1, (hL.2 e he).2.1, (hL.2 e he).2.2.1⟩
    rw [sum_degree_eq_twice_edges G₀ (hLabels hG₀) hBirth.1,
      sum_degree_eq_twice_edges G (hLabels hG) hCurrent.1]
    have hReal : (G₀.length : ℝ) ≤ 2 * (G.length : ℝ) := by exact_mod_cast hRetain
    linarith

end AdaptiveRefresh.Main.Reduction
