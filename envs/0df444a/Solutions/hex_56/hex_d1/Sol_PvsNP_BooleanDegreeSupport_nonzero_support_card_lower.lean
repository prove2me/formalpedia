-- Prove2me | solution 1 for PvsNP.BooleanDegreeSupport.nonzero_support_card_lower
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T06:32:49.815448+00:00
-- url     : https://prove2.me/submissions/97971bb5-9845-4b6f-a59f-286a5fda8033

import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace BooleanSupportProof.BooleanCoefficientProbe

variable {Index : Type} [DecidableEq Index]

/-- Evaluation of a squarefree Boolean monomial on an indicator assignment. -/
private def bit (vars point : Finset Index) : ZMod 2 :=
  if vars ⊆ point then 1 else 0

/-- Parity over the Boolean subcube supported by the probe selects the
same monomial and annihilates all others. -/
theorem monomial_probe (vars probe : Finset Index) :
    (∑ point ∈ probe.powerset, bit vars point) = if vars = probe then 1 else 0 := by
  classical
  unfold bit
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.Icc_eq_filter_powerset]
  by_cases subset : vars ⊆ probe
  · rw [Finset.card_Icc_finset subset]
    by_cases same : vars = probe
    · subst vars
      simp
    · have strict : vars.card < probe.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset, same⟩)
      have degree : 0 < probe.card - vars.card := Nat.sub_pos_of_lt strict
      simp only [if_neg same, Nat.cast_pow]
      rw [ZMod.natCast_self 2, zero_pow degree.ne']
  · have unequal : vars ≠ probe := fun eq => subset (eq ▸ Finset.Subset.rfl)
    have absent : Finset.Icc vars probe = ∅ := by
      ext point
      constructor
      · intro member
        obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp member
        exact False.elim (subset (lo.trans hi))
      · intro member
        simp at member
    rw [absent, Finset.card_empty, Nat.cast_zero, if_neg unequal]

/-- Coefficient extraction from evaluations on all subsets of the monomial
probe. Missing terms of a sparse expansion have coefficient zero. -/
theorem extract_coefficient (support : Finset (Finset Index))
    (coeff : Finset Index → ZMod 2) (probe : Finset Index) :
    (∑ point ∈ probe.powerset, ∑ vars ∈ support, coeff vars * bit vars point) =
      if probe ∈ support then coeff probe else 0 := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, monomial_probe, mul_ite, mul_one, mul_zero]
  simp

/-- In characteristic two the Boolean prefix-subset summation is its own
inverse. Thus the same parity formula reconstructs evaluation values from
the multilinear coefficient table and extracts that table from values. -/
theorem subset_sum_involution (f : Finset Index → ZMod 2) (probe : Finset Index) :
    (∑ middle ∈ probe.powerset, ∑ point ∈ middle.powerset, f point) = f probe := by
  classical
  have extend (middle : Finset Index) (inside : middle ∈ probe.powerset) :
      (∑ point ∈ middle.powerset, f point) =
        ∑ point ∈ probe.powerset, f point * bit point middle := by
    unfold bit
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1
    ext point
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun sub => ⟨sub.trans (Finset.mem_powerset.mp inside), sub⟩, And.right⟩
  rw [Finset.sum_congr rfl extend]
  simpa only [Finset.mem_powerset_self, if_pos] using
    extract_coefficient (probe.powerset) f probe

end BooleanSupportProof.BooleanCoefficientProbe

namespace BooleanSupportProof.SliceTopCoefficient

variable {Index : Type*} [DecidableEq Index]

/-- The coefficient indexed by a set with one newly inserted coordinate
is the sum of the coefficients of the two slices on the old set. -/
theorem subset_sum_insert {Value : Type*} [AddCommMonoid Value]
    (values : Finset Index → Value) (coordinate : Index) (term : Finset Index)
    (fresh : coordinate ∉ term) :
    (∑ point ∈ (insert coordinate term).powerset, values point) =
      (∑ point ∈ term.powerset, values point) +
        ∑ point ∈ term.powerset, values (insert coordinate point) := by
  have separated : Disjoint term.powerset (term.powerset.image (insert coordinate)) := by
    rw [Finset.disjoint_left]
    intro point left right
    obtain ⟨prior, _, eq⟩ := Finset.mem_image.mp right
    have inPoint : coordinate ∈ point := eq ▸ Finset.mem_insert_self coordinate prior
    exact fresh (Finset.mem_powerset.mp left inPoint)
  rw [Finset.powerset_insert, Finset.sum_union separated, Finset.sum_image]
  intro first firstMem second secondMem equal
  have recover (point : Finset Index) (mem : point ∈ term.powerset) :
      (insert coordinate point).erase coordinate = point :=
    Finset.erase_insert (Finset.notMem_of_mem_powerset_of_notMem mem fresh)
  simpa only [recover first firstMem, recover second secondMem] using
    congrArg (fun point : Finset Index => point.erase coordinate) equal

/-- In characteristic two, the two slices of a degree-bounded
Boolean table agree on every coefficient at the degree limit. -/
theorem top_coefficients_agree_across_slices
    (values : Finset Index → ZMod 2) (coordinate : Index) (term : Finset Index)
    (fresh : coordinate ∉ term) (degree : ℕ) (top : term.card = degree)
    (degreeBound : ∀ support : Finset Index, degree < support.card →
      (∑ point ∈ support.powerset, values point) = 0) :
    (∑ point ∈ term.powerset, values point) =
      ∑ point ∈ term.powerset, values (insert coordinate point) := by
  have larger : degree < (insert coordinate term).card := by
    rw [Finset.card_insert_of_notMem fresh, top]
    omega
  have zero := (subset_sum_insert values coordinate term fresh).symm.trans
    (degreeBound (insert coordinate term) larger)
  simpa only [ZMod.neg_eq_self_mod_two] using (eq_neg_iff_add_eq_zero.mpr zero)

end BooleanSupportProof.SliceTopCoefficient

namespace BooleanSupportProof

open scoped BigOperators

/-- The multilinear coefficient of a Boolean function, via subset parity. -/
def coefficient {I : Type} [DecidableEq I] (f : Finset I → ZMod 2)
    (term : Finset I) : ZMod 2 :=
  ∑ point ∈ term.powerset, f point

/-- Fixing any assignment outside a term of maximal possible degree leaves
    the coefficient of that term unchanged. -/
private theorem top_coefficient_on_slice {I : Type} [DecidableEq I]
    (f : Finset I → ZMod 2) (degree : ℕ)
    (degreeBound : ∀ term, degree < term.card → coefficient f term = 0)
    (outside : Finset I) :
    ∀ term, Disjoint outside term → degree ≤ term.card →
      (∑ point ∈ term.powerset, f (outside ∪ point)) = coefficient f term := by
  induction outside using Finset.induction_on with
  | empty =>
    intro term _ _
    simp [coefficient]
  | @insert coordinate rest fresh ih =>
    intro term apart large
    have freshTerm : coordinate ∉ term :=
      fun member => Finset.disjoint_left.mp apart (Finset.mem_insert_self coordinate rest) member
    have restTerm : Disjoint rest term := apart.mono_left (Finset.subset_insert _ _)
    have restLarger : Disjoint rest (insert coordinate term) := by
      rw [Finset.disjoint_left]
      intro index inRest inLarger
      rcases Finset.mem_insert.mp inLarger with h | h
      · exact fresh (h ▸ inRest)
      · exact Finset.disjoint_left.mp restTerm inRest h
    have strictlyLarger : degree < (insert coordinate term).card := by
      rw [Finset.card_insert_of_notMem freshTerm]
      exact Nat.lt_succ_of_le large
    have vanishes : (∑ point ∈ (insert coordinate term).powerset, f (rest ∪ point)) = 0 :=
      (ih (insert coordinate term) restLarger strictlyLarger.le).trans
        (degreeBound (insert coordinate term) strictlyLarger)
    rw [SliceTopCoefficient.subset_sum_insert _ _ _ freshTerm] at vanishes
    have slicesAgree :
        (∑ point ∈ term.powerset, f (rest ∪ point)) =
          ∑ point ∈ term.powerset, f (rest ∪ insert coordinate point) := by
      simpa only [ZMod.neg_eq_self_mod_two] using (eq_neg_iff_add_eq_zero.mpr vanishes)
    calc
      _ = ∑ point ∈ term.powerset, f (rest ∪ insert coordinate point) := by
        apply Finset.sum_congr rfl
        intro point _
        congr 1
        ext index
        simp
      _ = ∑ point ∈ term.powerset, f (rest ∪ point) := slicesAgree.symm
      _ = coefficient f term := ih term restTerm large

/-- The binary Reed–Muller minimum-weight bound, with degree stated by
    vanishing of the Boolean multilinear coefficients above the threshold. -/
theorem nonzero_support_card_lower {I : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → ZMod 2) (degree : ℕ)
    (degreeBound : ∀ term, degree < term.card → coefficient f term = 0)
    (nonzero : ∃ point, f point ≠ 0) :
    2 ^ (Fintype.card I - degree) ≤
      (Finset.univ.filter fun point => f point ≠ 0).card := by
  classical
  let present := Finset.univ.filter fun term : Finset I => coefficient f term ≠ 0
  have presentNonempty : present.Nonempty := by
    obtain ⟨point, value⟩ := nonzero
    by_contra absent
    have vanishes : (∑ term ∈ point.powerset, coefficient f term) = 0 := by
      apply Finset.sum_eq_zero
      intro term _
      by_contra h
      exact absent ⟨term, by simp [present, h]⟩
    exact value ((BooleanCoefficientProbe.subset_sum_involution f point).symm.trans vanishes)
  obtain ⟨term, termPresent, maximal⟩ :=
    Finset.exists_max_image present Finset.card presentNonempty
  have termCoefficient : coefficient f term ≠ 0 := (Finset.mem_filter.mp termPresent).2
  have termLe : term.card ≤ degree := Nat.le_of_not_gt
    (fun greater => termCoefficient (degreeBound term greater))
  have topDegree : ∀ larger, term.card < larger.card → coefficient f larger = 0 := by
    intro larger greater
    by_contra h
    exact (Nat.not_le_of_gt greater) (maximal larger (by simp [present, h]))
  let outsideSets := (Finset.univ \ term).powerset
  have outsideApart {outside : Finset I} (here : outside ∈ outsideSets) :
      Disjoint outside term := by
    refine Finset.disjoint_left.mpr ?_
    intro index inOutside inTerm
    exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp here inOutside)).2 inTerm
  have each (outside : Finset I) (here : outside ∈ outsideSets) :
      ∃ inside ∈ term.powerset, f (outside ∪ inside) ≠ 0 := by
    by_contra missing
    have zeroSum : (∑ inside ∈ term.powerset, f (outside ∪ inside)) = 0 := by
      apply Finset.sum_eq_zero
      intro inside insideTerm
      by_contra nonzeroHere
      exact missing ⟨inside, insideTerm, nonzeroHere⟩
    exact termCoefficient ((top_coefficient_on_slice f term.card topDegree outside
      term (outsideApart here) le_rfl).symm.trans zeroSum)
  let pick (outside : Finset I) : Finset I :=
    if here : outside ∈ outsideSets then outside ∪ Classical.choose (each outside here) else ∅
  have recover {outside : Finset I} (here : outside ∈ outsideSets) :
      pick outside \ term = outside := by
    simp only [pick, dif_pos here]
    have insideTerm : Classical.choose (each outside here) ⊆ term :=
      Finset.mem_powerset.mp (Classical.choose_spec (each outside here)).1
    ext index
    simp only [Finset.mem_sdiff, Finset.mem_union]
    refine ⟨?_, fun h => ⟨Or.inl h, Finset.disjoint_left.mp (outsideApart here) h⟩⟩
    rintro ⟨h | h, notInTerm⟩
    · exact h
    · exact False.elim (notInTerm (insideTerm h))
  have many : outsideSets.card ≤ (Finset.univ.filter fun point => f point ≠ 0).card := by
    apply Finset.card_le_card_of_injOn pick
    · intro outside here
      have member : outside ∈ outsideSets := here
      have picked : pick outside = outside ∪ Classical.choose (each outside member) :=
        dif_pos member
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [picked]
      exact (Classical.choose_spec (each outside member)).2
    · intro left leftHere right rightHere equal
      rw [← recover leftHere, ← recover rightHere, equal]
  calc
    2 ^ (Fintype.card I - degree) ≤ 2 ^ (Fintype.card I - term.card) :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left termLe _)
    _ = outsideSets.card := by
      simp [outsideSets, Finset.card_sdiff_of_subset (Finset.subset_univ term)]
    _ ≤ _ := many

/-- The same bound in the form used for a block of directions: a nonempty
    common fibre whose indicator has low degree contains many assignments. -/
theorem fiber_card_lower_of_indicator_degree {I : Type} [Fintype I] [DecidableEq I]
    (inFiber : Finset I → Prop) [DecidablePred inFiber] (degree : ℕ)
    (degreeBound : ∀ term, degree < term.card →
      coefficient (fun point => if inFiber point then 1 else 0) term = 0)
    (nonempty : ∃ point, inFiber point) :
    2 ^ (Fintype.card I - degree) ≤ (Finset.univ.filter inFiber).card := by
  obtain ⟨point, present⟩ := nonempty
  have nonzero : ∃ point, (if inFiber point then 1 else 0 : ZMod 2) ≠ 0 :=
    ⟨point, by simp [present]⟩
  simpa using nonzero_support_card_lower
    (fun point => if inFiber point then 1 else 0) degree degreeBound nonzero

end BooleanSupportProof

theorem solution {I : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → ZMod 2) (degree : ℕ)
    (degreeBound : ∀ term : Finset I, degree < term.card → (∑ point ∈ term.powerset, f point) = 0)
    (nonzero : ∃ point, f point ≠ 0) :
    2 ^ (Fintype.card I - degree) ≤
      (Finset.univ.filter fun point => f point ≠ 0).card := by
  exact BooleanSupportProof.nonzero_support_card_lower f degree degreeBound nonzero
