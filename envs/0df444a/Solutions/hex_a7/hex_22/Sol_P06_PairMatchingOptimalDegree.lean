-- Prove2me | solution 1 for P06_PairMatchingOptimalDegree
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T07:15:44.777483+00:00
-- url     : https://prove2.me/submissions/a2745a6c-1daa-4c89-9171-12f76e0496aa

import Definitions.hex_4e.hex_d2.Def_P06_PairMatchingModel
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Bounds


namespace P06PairMatching

open MvPolynomial

variable {V E : Type*} (G : PairEdgeSystem V E)

local notation "π₂" => Int.castRingHom (ZMod 2)

private theorem map_source_subst :
    MvPolynomial.map π₂ ∘ pairIPSSourceSubst G = pairIPSSourceSubstF2 G := by
  funext x
  cases x <;> simp [pairIPSSourceSubst, pairIPSSourceSubstF2]

/-- The finite expansion is taken in F₂ itself. Cancellations can remove
contributions but cannot create a nonzero coefficient from all zeros. -/
private theorem nonzero_contribution_F2 (p : MvPolynomial (PairIPSVar V E) (ZMod 2))
    (t : V →₀ ℕ) (hc : coeff t (eval₂ C (pairIPSSourceSubstF2 G) p) ≠ 0) :
    ∃ m ∈ p.support, coeff t (eval₂ C (pairIPSSourceSubstF2 G)
      (monomial m (coeff m p))) ≠ 0 := by
  have hs := congrArg (eval₂ C (pairIPSSourceSubstF2 G)) (as_sum p)
  rw [eval₂_sum] at hs
  rw [hs, coeff_sum] at hc
  by_contra! h
  exact hc (Finset.sum_eq_zero h)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Only the coefficient-free monomial image is compared across rings.
The support inclusion is one-way; no lift of a binary certificate is needed. -/
private theorem monomial_support_F2 (m : PairIPSVar V E →₀ ℕ) (c : ZMod 2)
    (t : V →₀ ℕ) (hc : coeff t (eval₂ C (pairIPSSourceSubstF2 G) (monomial m c)) ≠ 0) :
    t ∈ (pairIPSMonomialImage G m).support := by
  have himage := congrArg (MvPolynomial.map π₂) (pairIPSEval_monomial G m 1)
  rw [map_eval₂, map_source_subst, map_monomial, map_one π₂] at himage
  simp only [eval₂_monomial, map_one, one_mul] at himage
  rw [eval₂_monomial, himage, coeff_C_mul] at hc
  apply support_map_subset π₂
  apply mem_support_iff.mpr
  intro hz
  exact hc (by rw [hz, mul_zero])

/-- Direct binary coefficient lower bound, valid even without a zero-slot
condition. A surviving F₂ source term determines feasible pair multiplicities. -/
theorem minMatching_lower_bound_coeff_F2 (a : V → ℕ)
    (p : MvPolynomial (PairIPSVar V E) (ZMod 2))
    (hc : coeff (pairIPSTargetExponent a) (eval₂ C (pairIPSSourceSubstF2 G) p) ≠ 0) :
    (∑ v, a v) + minGadgetMatchingCost G a ≤ 2 * p.totalDegree := by
  obtain ⟨m, hm, hterm⟩ := nonzero_contribution_F2 G p _ hc
  have hs := monomial_support_F2 G m _ _ hterm
  have bounds (v : V) := pairIPSMonomialImage_support_coordinate_bounds G m v _ hs
  simp only [pairIPSTargetExponent_apply] at bounds
  have hd := pairIPS_monomial_source_degree_lower_bound G a m
    (fun v => (bounds v).1) (fun v => (bounds v).2)
  have hcap (v : V) : pairIPSSelectedDegree G (fun e => m (.z e)) v ≤ a v := by
    rw [← pairIPSIncidenceExponent_apply]
    exact (bounds v).1
  obtain ⟨S, hS, heq⟩ := pairIPS_mod_two_selection G a _ hcap
  rw [minGadgetMatchingCost_eq_minSelectedCost]
  calc
    _ ≤ (∑ v, a v) + selectedResidualCost G a S :=
      Nat.add_le_add_left (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hS)) _
    _ = _ := heq
    _ ≤ _ := Nat.mul_le_mul_left 2 (hd.trans (le_totalDegree hm))

theorem minMatching_lower_bound_actual_F2 (a : V → ℕ)
    (p : MvPolynomial (PairIPSVar V E) (ZMod 2))
    (heval : eval₂ C (pairIPSSourceSubstF2 G) p = ∏ v, (X v : MvPolynomial V (ZMod 2)) ^ a v) :
    (∑ v, a v) + minGadgetMatchingCost G a ≤ 2 * p.totalDegree := by
  apply minMatching_lower_bound_coeff_F2 G a p
  have ht := congrArg (MvPolynomial.map π₂) (pairIPSTargetMonomial_eq a)
  rw [map_monomial, map_one, map_prod] at ht
  simp only [map_pow, map_X] at ht
  rw [heval, ← ht]
  simp

noncomputable def pairIPSCertF2 (a : V → ℕ) (beta : E → ℕ) :=
  MvPolynomial.map π₂ (pairIPSCert G a beta)

/-- Reduction modulo two gives the upper bound only. The independent
binary lower bound forces equality for a minimum matching. -/
theorem minMatching_exact_certificate_F2 (a : V → ℕ) (hne : Nonempty E)
    (hpositive : ∀ v, 1 ≤ a v) (m : P06GadgetVertex G a → P06GadgetVertex G a)
    (hm : IsGadgetPerfectMatching G m) (hmin : GadgetMatchingCost m = minGadgetMatchingCost G a) :
    ∃ beta : E → ℕ, (∀ v, pairIPSSelectedDegree G beta v ≤ a v) ∧
      (∃ e, beta e ≠ 0) ∧
      eval₂ C pairIPSZeroSubstF2 (pairIPSCertF2 G a beta) = 0 ∧
      eval₂ C (pairIPSSourceSubstF2 G) (pairIPSCertF2 G a beta) =
        (∏ v, (X v : MvPolynomial V (ZMod 2)) ^ a v) ∧
      2 * (pairIPSCertF2 G a beta).totalDegree = (∑ v, a v) + minGadgetMatchingCost G a := by
  obtain ⟨b, hb, hn, hz, he, hd⟩ := minMatching_exact_certificate G a hne hpositive m hm hmin
  have ht := congrArg (MvPolynomial.map π₂) he
  rw [map_eval₂, map_source_subst, map_prod] at ht
  simp only [map_pow, map_X] at ht
  refine ⟨b, hb, hn, ?_, ht, ?_⟩
  · have hz' := congrArg (MvPolynomial.map π₂) hz
    rw [map_eval₂, map_zero] at hz'
    have hzero : MvPolynomial.map π₂ ∘ (fun slot : PairIPSVar V E => match slot with
        | .q v => (X v : MvPolynomial V ℤ)
        | .z _ => 0
        | .w _ => 0) = pairIPSZeroSubstF2 := by
      funext slot
      cases slot <;> simp [pairIPSZeroSubstF2]
    rw [← hzero]
    exact hz'
  · apply Nat.le_antisymm
    · rw [hmin] at hd
      rw [← hd]
      apply Nat.mul_le_mul_left
      apply Finset.sup_le
      intro d h
      exact le_totalDegree (support_map_subset π₂ (pairIPSCert G a b) h)
    · exact minMatching_lower_bound_actual_F2 G a _ ht

/-- The minimum is over binary polynomials satisfying both source identities,
not merely over multiplicity vectors or the constructed certificates. -/
theorem pairIPS_exact_minimum_F2 (a : V → ℕ) (hne : Nonempty E)
    (hpositive : ∀ v, 1 ≤ a v) :
    IsLeast {d : ℕ | ∃ p : MvPolynomial (PairIPSVar V E) (ZMod 2),
      eval₂ C pairIPSZeroSubstF2 p = 0 ∧
      eval₂ C (pairIPSSourceSubstF2 G) p = (∏ v, (X v : MvPolynomial V (ZMod 2)) ^ a v) ∧
      p.totalDegree = d}
      (((∑ v, a v) + minGadgetMatchingCost G a) / 2) := by
  constructor
  · obtain ⟨m, hm, hmin⟩ := minGadgetMatchingCost_attained G a
    obtain ⟨b, _, _, hz, he, hd⟩ := minMatching_exact_certificate_F2 G a hne hpositive m hm hmin
    exact ⟨pairIPSCertF2 G a b, hz, he, by omega⟩
  · rintro d ⟨p, _, he, rfl⟩
    have := minMatching_lower_bound_actual_F2 G a p he
    omega


omit [Fintype V] [DecidableEq E] in
theorem gadgetExponent_spec (a : V → ℕ) (v : V) :
    gadgetExponent G a v ≤ G.degree v + 1 ∧
    min (gadgetExponent G a v) (G.degree v) = min (a v) (G.degree v) ∧
    (gadgetExponent G a v - min (gadgetExponent G a v) (G.degree v)) % 2 =
      (a v - min (a v) (G.degree v)) % 2 ∧
    gadgetExponent G a v % 2 = a v % 2 := by
  unfold gadgetExponent
  omega

omit [DecidableEq E] in
theorem gadgetExponent_extra (a : V → ℕ) :
    optionalTokenCount (gadgetExponent G a) = optionalTokenCount a ∧ optionalTokenCount a ≤ 1 := by
  have hp : (∑ v, gadgetExponent G a v) % 2 = (∑ v, a v) % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod Finset.univ 2 a]
    exact congrArg (· % 2) (Finset.sum_congr rfl fun v _ => (gadgetExponent_spec G a v).2.2.2)
  unfold optionalTokenCount
  omega

omit [Fintype V] in
private theorem degree_indicator_le (S : Finset E) (v : V) :
    pairIPSSelectedDegree G (fun e => if e ∈ S then 1 else 0) v ≤ G.degree v := by
  rw [← selectedIncidencesAt_card_eq_selectedDegree]
  exact selectedIncidencesAt_card_le_degree G S v

/-- Truncation preserves the optimum, not just the number of gadget vertices. -/
theorem minGadgetMatchingCost_truncated (a : V → ℕ) :
    minGadgetMatchingCost G (gadgetExponent G a) = minGadgetMatchingCost G a := by
  have hsets : feasibleEdgeSets G (gadgetExponent G a) = feasibleEdgeSets G a := by
    ext S
    simp only [feasibleEdgeSets, Finset.mem_filter, Finset.mem_univ, true_and]
    apply forall_congr'
    intro v
    have := degree_indicator_le G S v
    have := (gadgetExponent_spec G a v).2.1
    omega
  have himage : (feasibleEdgeSets G (gadgetExponent G a)).image
      (selectedResidualCost G (gadgetExponent G a)) =
      (feasibleEdgeSets G a).image (selectedResidualCost G a) := by
    rw [hsets]
    apply Finset.image_congr
    intro S hS
    apply Finset.sum_congr rfl
    intro v _
    have hc := (Finset.mem_filter.mp hS).2 v
    have := degree_indicator_le G S v
    have := gadgetExponent_spec G a v
    omega
  rw [minGadgetMatchingCost_eq_minSelectedCost, minGadgetMatchingCost_eq_minSelectedCost]
  unfold minSelectedCost
  simp only [himage]

theorem gadget_size_bounds (a : V → ℕ) (hne : Nonempty E) :
    Fintype.card (P06GadgetVertex G a) ≤ 4 * (Fintype.card V + Fintype.card E) ∧
    gadgetEdgeCount G a ≤ 16 * (Fintype.card V + Fintype.card E) ^ 2 := by
  classical
  let H : SimpleGraph (P06GadgetVertex G a) := P06GadgetGraph G
  have hv : Fintype.card (P06GadgetVertex G a) ≤ 4 * (Fintype.card V + Fintype.card E) := by
    obtain ⟨e⟩ := hne
    have := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨G.left e⟩)
    have := gadget_vertex_card_le_linear G a
    omega
  refine ⟨hv, ?_⟩
  change Nat.card H.edgeSet ≤ _
  rw [Nat.card_eq_fintype_card, ← H.edgeFinset_card]
  calc
    _ ≤ (Fintype.card (P06GadgetVertex G a)).choose 2 := H.card_edgeFinset_le_card_choose_two
    _ ≤ Fintype.card (P06GadgetVertex G a) ^ 2 := Nat.choose_le_pow _ _
    _ ≤ (4 * (Fintype.card V + Fintype.card E)) ^ 2 := Nat.pow_le_pow_left hv _
    _ = _ := by rw [mul_pow]; rfl

/-- Exact binary certificate degree and the size of its truncated weighted
matching instance. Polynomial-time minimum-weight perfect matching (e.g.
Blossom) is an external algorithmic result, not a runtime claim of this theorem.
See Kolmogorov, Blossom V, §1: https://pub.ista.ac.at/~vnk/papers/blossom5.pdf -/
theorem pairIPS_matching_reduction_F2 (a : V → ℕ) (hne : Nonempty E)
    (hpositive : ∀ v, 1 ≤ a v) :
    IsLeast {d : ℕ | ∃ p : MvPolynomial (PairIPSVar V E) (ZMod 2),
      eval₂ C pairIPSZeroSubstF2 p = 0 ∧
      eval₂ C (pairIPSSourceSubstF2 G) p = (∏ v, (X v : MvPolynomial V (ZMod 2)) ^ a v) ∧
      p.totalDegree = d}
      (((∑ v, a v) + minGadgetMatchingCost G (gadgetExponent G a)) / 2) ∧
    (∀ v, gadgetExponent G a v ≤ G.degree v + 1) ∧
    optionalTokenCount (gadgetExponent G a) ≤ 1 ∧
    Fintype.card (P06GadgetVertex G (gadgetExponent G a)) ≤
      4 * (Fintype.card V + Fintype.card E) ∧
    gadgetEdgeCount G (gadgetExponent G a) ≤ 16 * (Fintype.card V + Fintype.card E) ^ 2 := by
  rw [minGadgetMatchingCost_truncated]
  obtain ⟨heq, hle⟩ := gadgetExponent_extra G a
  exact ⟨pairIPS_exact_minimum_F2 G a hne hpositive, fun v => (gadgetExponent_spec G a v).1,
    heq.le.trans hle, gadget_size_bounds G _ hne⟩


end P06PairMatching

open P06PairMatching

theorem solution {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : PairEdgeSystem V E) (a : V → ℕ) (hne : Nonempty E) (hpositive : ∀ v, 1 ≤ a v) :
    PairMatchingF2Statement G a := by
  exact pairIPS_matching_reduction_F2 G a hne hpositive

#print axioms solution
