-- Prove2me | solution 1 for P06_TwoSatPathFirstFailureIPS
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T14:40:43.629421+00:00
-- url     : https://prove2.me/submissions/d17211ec-7b3b-4727-9664-c49f64bd1193

import Definitions.hex_44.hex_93.Def_P06_TwoSatPathFirstFailureIPSClaim

set_option autoImplicit false

open TwoSatImplicationPaths

namespace TwoSatImplicationPaths

theorem impEdge_dual {n : Nat} {F : Formula n} {s t : Literal n}
    (h : ImpEdge F s t) : ImpEdge F (opposite t) (opposite s) := by
  rcases h with ⟨c, hc, hcase | hcase⟩
  · refine ⟨c, hc, Or.inl ⟨?_, ?_⟩⟩
    · simpa [hcase.2, opposite_involutive] using hcase.1
    · simpa [opposite_involutive] using hcase.2.symm
  · refine ⟨c, hc, Or.inr ?_⟩
    rw [hcase]
    ext l
    simp [opposite, opposite_involutive, or_comm, or_left_comm, or_assoc]

theorem impPath_dual {n : Nat} {F : Formula n} {s t : Literal n}
    (h : ImpPath F s t) : ImpPath F (opposite t) (opposite s) := by
  induction h with
  | refl s => simpa using ImpPath.refl (F := F) (opposite s)
  | edge h => exact ImpPath.edge (impEdge_dual h)
  | trans _ _ ih₁ ih₂ => exact ImpPath.trans ih₂ ih₁

/-- Boundary regression: opposite unit clauses force both implication
directions and have no satisfying Boolean assignment. -/
theorem opposite_unit_clauses_regression {n : Nat} (v : Fin n) :
    let F : Formula n :=
      [({positive v} : Finset (Literal n)), {negative v}]
    (¬ ∃ a : Fin n → Bool, IsSatisfying F a) ∧
      ImpPath F (positive v) (negative v) ∧
      ImpPath F (negative v) (positive v) := by
  dsimp
  constructor
  · intro ⟨a, hsat⟩
    have hpos : a v = true := by
      obtain ⟨l, hl, hval⟩ := hsat {positive v} (by simp)
      have : l = positive v := Finset.mem_singleton.mp hl
      subst l
      simpa [positive] using hval
    have hneg : a v = false := by
      obtain ⟨l, hl, hval⟩ := hsat {negative v} (by simp)
      have : l = negative v := Finset.mem_singleton.mp hl
      subst l
      simpa [negative] using hval
    rw [hpos] at hneg
    contradiction
  · constructor
    · exact ImpPath.edge
        (unit_clause_edge (F := [({positive v} : Finset (Literal n)), {negative v}])
          (t := negative v) (by simp))
    · exact ImpPath.edge
        (unit_clause_edge (F := [({positive v} : Finset (Literal n)), {negative v}])
          (t := positive v) (by simp))

theorem reachSet_pathClosed {n : Nat} {F : Formula n} (start : Literal n) :
    PathClosed F (reachSet F start) := by
  intro s t hs hpath
  exact (mem_reachSet F start t).2
    (ImpPath.trans ((mem_reachSet F start s).1 hs) hpath)

theorem noBad_literal_cycle {n : Nat} {F : Formula n}
    (hno : ¬ HasContradictorySCC F) (l : Literal n) :
    ¬ (ImpPath F l (opposite l) ∧ ImpPath F (opposite l) l) := by
  intro h
  rcases l with ⟨v, b⟩
  cases b
  · apply hno
    exact ⟨v, by simpa [positive, negative, opposite] using h.2,
      by simpa [positive, negative, opposite] using h.1⟩
  · apply hno
    exact ⟨v, by simpa [positive, negative, opposite] using h.1,
      by simpa [positive, negative, opposite] using h.2⟩

theorem reach_conflict_path {n : Nat} {F : Formula n}
    (l : Literal n) (hbad : ¬ SetConsistent (reachSet F l)) :
    ImpPath F l (opposite l) := by
  by_contra hnot
  apply hbad
  intro q hq hqop
  have hqpath := (mem_reachSet F l q).1 hq
  have hqoppPath := (mem_reachSet F l (opposite q)).1 hqop
  have hdual := impPath_dual hqpath
  exact hnot (ImpPath.trans hqoppPath hdual)

theorem reachSet_opposite_consistent {n : Nat} {F : Formula n}
    (hno : ¬ HasContradictorySCC F) (v : Fin n)
    (hposbad : ¬ SetConsistent (reachSet F (positive v))) :
    SetConsistent (reachSet F (negative v)) := by
  by_contra hnegbad
  have hposneg := reach_conflict_path (positive v) hposbad
  have hnegpos := reach_conflict_path (negative v) hnegbad
  apply hno
  exact ⟨v, by simpa [positive, negative, opposite] using hposneg,
    by simpa [positive, negative, opposite] using hnegpos⟩

theorem good_union_reachSet {n : Nat} {F : Formula n}
    {S : Finset (Literal n)} (hgood : Good F S)
    (start : Literal n) (hstartOpp : opposite start ∉ S)
    (hreachesGood : SetConsistent (reachSet F start)) :
    Good F (S ∪ reachSet F start) := by
  rcases hgood with ⟨hcons, hclosed⟩
  constructor
  · intro l hl hlopp
    rcases Finset.mem_union.mp hl with hlS | hlR
    · rcases Finset.mem_union.mp hlopp with hoS | hoR
      · exact hcons l hlS hoS
      · have hpath := (mem_reachSet F start (opposite l)).1 hoR
        have hdual := impPath_dual hpath
        have hdual' : ImpPath F l (opposite start) := by
          simpa only [opposite_involutive] using hdual
        have hstartIn : opposite start ∈ S := hclosed hlS hdual'
        exact hstartOpp hstartIn
    · rcases Finset.mem_union.mp hlopp with hoS | hoR
      · have hpath := (mem_reachSet F start l).1 hlR
        have hdual := impPath_dual hpath
        have hdual' : ImpPath F (opposite l) (opposite start) := by
          simpa only [opposite_involutive] using hdual
        have hstartIn : opposite start ∈ S := hclosed hoS hdual'
        exact hstartOpp hstartIn
      · exact hreachesGood l hlR hoR
  · intro s t hs hpath
    rcases Finset.mem_union.mp hs with hsS | hsR
    · exact Finset.mem_union_left _ (hclosed hsS hpath)
    · exact Finset.mem_union_right _ (reachSet_pathClosed start hsR hpath)

theorem subset_extendAt {n : Nat} (F : Formula n)
    (S : Finset (Literal n)) (v : Fin n) :
    S ⊆ extendAt F S v := by
  classical
  intro l hl
  unfold extendAt
  split_ifs <;> simp_all

theorem assigned_extendAt {n : Nat} (F : Formula n)
    (S : Finset (Literal n)) (v : Fin n) :
    positive v ∈ extendAt F S v ∨ negative v ∈ extendAt F S v := by
  classical
  by_cases hp : positive v ∈ S
  · exact Or.inl (by simp [extendAt, hp])
  · by_cases hn : negative v ∈ S
    · exact Or.inr (by simp [extendAt, hp, hn])
    · by_cases hpos : SetConsistent (reachSet F (positive v))
      · have hmem : positive v ∈ reachSet F (positive v) :=
          (mem_reachSet F (positive v) (positive v)).2 (ImpPath.refl _)
        exact Or.inl (by simpa [extendAt, hp, hn, hpos] using
          (Finset.mem_union_right S hmem))
      · have hmem : negative v ∈ reachSet F (negative v) :=
          (mem_reachSet F (negative v) (negative v)).2 (ImpPath.refl _)
        exact Or.inr (by simpa [extendAt, hp, hn, hpos] using
          (Finset.mem_union_right S hmem))

theorem extendAt_good {n : Nat} {F : Formula n}
    (hno : ¬ HasContradictorySCC F) (S : Finset (Literal n))
    (v : Fin n) (hgood : Good F S) :
    Good F (extendAt F S v) := by
  classical
  by_cases hp : positive v ∈ S
  · simpa [extendAt, hp] using hgood
  · by_cases hn : negative v ∈ S
    · simpa [extendAt, hp, hn] using hgood
    · by_cases hpos : SetConsistent (reachSet F (positive v))
      · have hopp : opposite (positive v) ∉ S := by
          simpa [opposite, positive, negative] using hn
        have hu := good_union_reachSet hgood (positive v) hopp hpos
        simpa [extendAt, hp, hn, hpos] using hu
      · have hneg : SetConsistent (reachSet F (negative v)) :=
          reachSet_opposite_consistent hno v hpos
        have hnotNeg : negative v ∉ S := hn
        have hnotNegOpp : opposite (negative v) ∉ S := by
          simpa [opposite, positive, negative] using hp
        have hu := good_union_reachSet hgood (negative v)
          hnotNegOpp hneg
        simpa [extendAt, hp, hn, hpos] using hu

theorem build_good {n : Nat} (F : Formula n)
    (hno : ¬ HasContradictorySCC F) (vs : List (Fin n)) :
    Good F (build F vs) := by
  induction vs with
  | nil =>
      simp [Good, SetConsistent, PathClosed, build]
  | cons v rest ih =>
      simpa [build] using extendAt_good hno (build F rest) v ih

theorem build_complete {n : Nat} (F : Formula n) :
    ∀ {vs : List (Fin n)} {v : Fin n}, v ∈ vs →
      positive v ∈ build F vs ∨ negative v ∈ build F vs := by
  intro vs
  induction vs with
  | nil =>
      intro v hv
      simp at hv
  | cons a rest ih =>
      intro v hv
      rcases List.mem_cons.mp hv with hEq | hmem
      · subst v
        simpa [build] using assigned_extendAt F (build F rest) a
      · rcases ih hmem with hp | hn
        · exact Or.inl (subset_extendAt F (build F rest) a hp)
        · exact Or.inr (subset_extendAt F (build F rest) a hn)

theorem valuation_literal_iff {n : Nat} {F : Formula n}
    {S : Finset (Literal n)} (hgood : Good F S) (hcomplete : Complete S)
    (l : Literal n) :
    valuation S l.1 = l.2 ↔ l ∈ S := by
  rcases l with ⟨v, b⟩
  cases b
  · change (if (v, true) ∈ S then true else false) = false ↔
      (v, false) ∈ S
    constructor
    · intro hv
      by_cases hp : (v, true) ∈ S
      · simp [hp] at hv
      · rcases hcomplete v with hpos | hneg
        · exact False.elim (hp (by simpa [positive] using hpos))
        · exact by simpa [negative] using hneg
    · intro hn
      have hp : (v, true) ∉ S := by
        intro hpos
        have hnot := hgood.1 (positive v) (by simpa [positive] using hpos)
        have hopen : opposite (positive v) = negative v := by
          simp [opposite, positive, negative]
        rw [hopen] at hnot
        exact hnot (by simpa [negative] using hn)
      simp [hp]
  · change (if (v, true) ∈ S then true else false) = true ↔
      (v, true) ∈ S
    by_cases hp : (v, true) ∈ S <;> simp [hp]

theorem opposite_mem_of_literal_false {n : Nat} {F : Formula n}
    {S : Finset (Literal n)} (hgood : Good F S) (hcomplete : Complete S)
    (l : Literal n) (hfalse : valuation S l.1 ≠ l.2) :
    opposite l ∈ S := by
  rcases l with ⟨v, b⟩
  cases b
  · have hv : valuation S v = true := by
      cases hval : valuation S v <;> simp_all
    have hm : positive v ∈ S :=
      (valuation_literal_iff hgood hcomplete (positive v)).mp hv
    simpa [opposite, positive, negative] using hm
  · have hv : valuation S v = false := by
      cases hval : valuation S v <;> simp_all
    have hm : negative v ∈ S :=
      (valuation_literal_iff hgood hcomplete (negative v)).mp hv
    simpa [opposite, positive, negative] using hm

theorem satisfies_of_good_complete {n : Nat} {F : Formula n}
    {S : Finset (Literal n)} (hgood : Good F S) (hcomplete : Complete S)
    (hwidth : ∀ c ∈ F, c.card ≤ 2) (hne : ∀ c ∈ F, c.Nonempty) :
    IsSatisfying F (valuation S) := by
  intro c hc
  have hcardpos : 0 < c.card := Finset.card_pos.mpr (hne c hc)
  have hcardCases : c.card = 1 ∨ c.card = 2 := by
    have hw := hwidth c hc
    omega
  rcases hcardCases with hcard | hcard
  · obtain ⟨a, hcEq⟩ := Finset.card_eq_one.mp hcard
    have ha : a ∈ c := by rw [hcEq]; simp
    by_cases hval : valuation S a.1 = a.2
    · exact ⟨a, ha, hval⟩
    · have hOpp : opposite a ∈ S :=
        opposite_mem_of_literal_false hgood hcomplete a hval
      have hedge : ImpEdge F (opposite a) a :=
        ⟨c, hc, Or.inl ⟨hcEq, rfl⟩⟩
      have hIn : a ∈ S := hgood.2 hOpp (ImpPath.edge hedge)
      exact False.elim ((hgood.1 a hIn) hOpp)
  · obtain ⟨a, b, hab, hcEq⟩ := Finset.card_eq_two.mp hcard
    have ha : a ∈ c := by rw [hcEq]; simp
    have hb : b ∈ c := by rw [hcEq]; simp
    by_cases hsatA : valuation S a.1 = a.2
    · exact ⟨a, ha, hsatA⟩
    · by_cases hsatB : valuation S b.1 = b.2
      · exact ⟨b, hb, hsatB⟩
      · have hOppA : opposite a ∈ S :=
          opposite_mem_of_literal_false hgood hcomplete a hsatA
        have hOppB : opposite b ∈ S :=
          opposite_mem_of_literal_false hgood hcomplete b hsatB
        have hedge : ImpEdge F (opposite a) b :=
          ⟨c, hc, Or.inr (by
            rw [hcEq]
            ext l
            simp [opposite, opposite_involutive, or_comm, or_left_comm, or_assoc])⟩
        have hbIn : b ∈ S := hgood.2 hOppA (ImpPath.edge hedge)
        exact False.elim ((hgood.1 b hbIn) hOppB)

theorem satisfying_of_no_contradictorySCC {n : Nat} (F : Formula n)
    (hwidth : ∀ c ∈ F, c.card ≤ 2) (hne : ∀ c ∈ F, c.Nonempty)
    (hno : ¬ HasContradictorySCC F) :
    ∃ a : Fin n → Bool, IsSatisfying F a := by
  let S := build F (List.finRange n)
  have hgood : Good F S := by
    exact build_good F hno (List.finRange n)
  have hcomplete : Complete S := by
    intro v
    exact build_complete F (List.mem_finRange v)
  exact ⟨valuation S, satisfies_of_good_complete hgood hcomplete hwidth hne⟩

theorem unsat_implies_contradictorySCC {n : Nat} (F : Formula n)
    (hwidth : ∀ c ∈ F, c.card ≤ 2) (hne : ∀ c ∈ F, c.Nonempty)
    (hunsat : ¬ ∃ a : Fin n → Bool, IsSatisfying F a) :
    HasContradictorySCC F := by
  by_contra hno
  obtain ⟨a, ha⟩ := satisfying_of_no_contradictorySCC F hwidth hne hno
  exact hunsat ⟨a, ha⟩

end TwoSatImplicationPaths

theorem firstFailureSum_telescope {R : Type*} [CommRing R] (x : R) (xs : List R) :
    firstFailureSum (x :: xs) = x - (x :: xs).prod := by
  induction xs generalizing x with
  | nil => simp [firstFailureSum]
  | cons y ys ih =>
      change x * (1 - y) + x * firstFailureSum (y :: ys) =
        x - x * (y :: ys).prod
      have htail : firstFailureSum (y :: ys) = y - (y :: ys).prod := ih y
      rw [htail]
      simp only [List.prod_cons]
      ring

namespace TwoSatImplicationPaths

theorem finiteWalk_of_impPath_of_ne {n : Nat} {F : Formula n}
    {s t : Literal n} (p : ImpPath F s t) (hne : s ≠ t) :
    Nonempty (FailureWalk (F := F) s t) := by
  induction p with
  | refl s => exact False.elim (hne rfl)
  | edge h => exact ⟨.edge h⟩
  | @trans s m t p q ih₁ ih₂ =>
      by_cases hsm : s = m
      · subst m
        exact ih₂ hne
      · by_cases hmt : m = t
        · subst t
          exact ih₁ hsm
        · rcases ih₁ hsm with ⟨wp⟩
          rcases ih₂ hmt with ⟨wq⟩
          exact ⟨appendFailureWalk wp wq⟩

theorem edgeFirstFailureTerms_value {n : Nat} {F : Formula n}
    {s t : Literal n} (h : ImpEdge F s t) :
    sourceTermsValue F (edgeFirstFailureTerms h) =
      edgeDefect (literalPolynomial s) (literalPolynomial t) := by
  classical
  let c : Finset (Literal n) := Classical.choose h
  have hc : c ∈ F := (Classical.choose_spec h).1
  let j : Fin F.length := sourceSlotOfMem F hc
  have hj : F.get j = c := sourceSlotOfMem_spec F hc
  have hcase := (Classical.choose_spec h).2
  by_cases hcomp : t = opposite s
  · have hsrc : s = opposite t := by
      calc
        s = opposite (opposite s) := (opposite_involutive s).symm
        _ = opposite t := by rw [hcomp]
    have hsingle : c = {t} := by
      rcases hcase with hunit | hbinary
      · exact hunit.1
      · have hbinary' : c = {opposite s, t} := hbinary
        simpa [hcomp] using hbinary'
    have hpoly : clauseSourcePolynomial (F.get j) = literalPolynomial s := by
      rw [hj, hsingle, clauseSource_singleton]
      calc
        1 + literalPolynomial t = literalPolynomial (opposite t) :=
          (literalPolynomial_opposite t).symm
        _ = literalPolynomial s := by rw [hsrc]
    have hbool :
        literalPolynomial s + booleanSourcePolynomial s.1 =
          literalPolynomial s * literalPolynomial s := by
      rw [← literalPolynomial_defect_is_boolean s]
      calc
        literalPolynomial s +
            edgeDefect (literalPolynomial s) (literalPolynomial s) =
          literalPolynomial s * literalPolynomial s +
            (literalPolynomial s + literalPolynomial s) := by
              simp [edgeDefect]
              ring
        _ = literalPolynomial s * literalPolynomial s := by
          rw [sourcePoly_add_self]
          simp
    have hdefect :
        edgeDefect (literalPolynomial s) (literalPolynomial t) =
          literalPolynomial s * literalPolynomial s := by
      have ht : literalPolynomial t = 1 + literalPolynomial s := by
        rw [hcomp]
        exact literalPolynomial_opposite s
      rw [edgeDefect, ht, sourcePoly_one_add_one_add]
    have hterms :
        edgeFirstFailureTerms h = [(.clause j, 1), (.boolean s.1, 1)] := by
      simp [edgeFirstFailureTerms, hcomp, c, j]
    rw [hterms]
    calc
      sourceTermsValue F [(.clause j, 1), (.boolean s.1, 1)] =
          clauseSourcePolynomial (F.get j) + booleanSourcePolynomial s.1 := by
        simp [sourceTermsValue, sourceGeneratorPolynomial]
      _ = literalPolynomial s + booleanSourcePolynomial s.1 := by rw [hpoly]
      _ = literalPolynomial s * literalPolynomial s := hbool
      _ = edgeDefect (literalPolynomial s) (literalPolynomial t) := hdefect.symm
  · have hbin : c = {opposite s, t} := by
      rcases hcase with hunit | hbinary
      · have hst : s = opposite t := hunit.2
        have hcontr : t = opposite s := by
          calc
            t = opposite (opposite t) := (opposite_involutive t).symm
            _ = opposite s := by rw [← hst]
        exact False.elim (hcomp hcontr)
      · exact hbinary
    have hdist : opposite s ≠ t := by
      intro hEq
      exact hcomp hEq.symm
    have hpoly :
        clauseSourcePolynomial (F.get j) =
          edgeDefect (literalPolynomial s) (literalPolynomial t) := by
      rw [hj, hbin, clauseSource_pair hdist, literalPolynomial_opposite s]
      rw [sourcePoly_one_add_one_add]
      rfl
    have hterms : edgeFirstFailureTerms h = [(.clause j, 1)] := by
      simp [edgeFirstFailureTerms, hcomp, c, j]
    rw [hterms]
    calc
      sourceTermsValue F [(.clause j, 1)] =
          clauseSourcePolynomial (F.get j) := by
        simp [sourceTermsValue, sourceGeneratorPolynomial]
      _ = edgeDefect (literalPolynomial s) (literalPolynomial t) := hpoly

theorem scaleSourceTerms_value {n : Nat} (F : Formula n)
    (a : SourcePoly n) (terms : List (SourceTerm n F.length)) :
    sourceTermsValue F (scaleSourceTerms a terms) =
      a * sourceTermsValue F terms := by
  induction terms with
  | nil => simp [sourceTermsValue, scaleSourceTerms]
  | cons x xs ih =>
      change (a * x.2) * sourceGeneratorPolynomial F x.1 +
          sourceTermsValue F (scaleSourceTerms a xs) =
        a * (x.2 * sourceGeneratorPolynomial F x.1 +
          sourceTermsValue F xs)
      rw [ih]
      ring

theorem appendSourceTerms_value {n : Nat} (F : Formula n)
    (xs ys : List (SourceTerm n F.length)) :
    sourceTermsValue F (xs ++ ys) =
      sourceTermsValue F xs + sourceTermsValue F ys := by
  simp [sourceTermsValue]

theorem walkVertices_product {n : Nat} {F : Formula n} {s t : Literal n}
    (w : FailureWalk (F := F) s t) :
    ((walkVertices w).map literalPolynomial).prod = walkProduct w := by
  induction w with
  | edge h => simp [walkVertices, walkProduct]
  | @cons s mid t h rest ih =>
      simp [walkVertices, walkProduct, ih]

theorem walkFirstFailureTerms_value {n : Nat} {F : Formula n} {s t : Literal n}
    (w : FailureWalk (F := F) s t) :
    sourceTermsValue F (walkFirstFailureTerms w) =
      firstFailureSum ((walkVertices w).map literalPolynomial) := by
  induction w with
  | @edge s t h =>
      calc
        sourceTermsValue F (walkFirstFailureTerms (.edge h)) =
            edgeDefect (literalPolynomial s) (literalPolynomial t) :=
          edgeFirstFailureTerms_value h
        _ = literalPolynomial s * (1 - literalPolynomial t) := by
          simp [edgeDefect, sourcePoly_one_add_eq_sub]
        _ = firstFailureSum
            ([literalPolynomial s, literalPolynomial t] : List (SourcePoly n)) := by
          simp [firstFailureSum]
  | @cons s mid t h rest ih =>
      have hedge :
          edgeDefect (literalPolynomial s) (literalPolynomial mid) =
            literalPolynomial s * (1 - literalPolynomial mid) := by
        simp [edgeDefect, sourcePoly_one_add_eq_sub]
      calc
        sourceTermsValue F (walkFirstFailureTerms (.cons h rest)) =
            sourceTermsValue F (edgeFirstFailureTerms h) +
              sourceTermsValue F
                (scaleSourceTerms (literalPolynomial s) (walkFirstFailureTerms rest)) := by
          rw [← appendSourceTerms_value F (edgeFirstFailureTerms h)
            (scaleSourceTerms (literalPolynomial s) (walkFirstFailureTerms rest))]
          rfl
        _ = edgeDefect (literalPolynomial s) (literalPolynomial mid) +
              literalPolynomial s *
                firstFailureSum ((walkVertices rest).map literalPolynomial) := by
          rw [edgeFirstFailureTerms_value, scaleSourceTerms_value, ih]
        _ = firstFailureSum ((walkVertices (.cons h rest)).map literalPolynomial) := by
          rw [hedge]
          cases rest <;> simp [walkVertices, List.map_cons, firstFailureSum]

theorem walkFirstFailureTerms_telescope {n : Nat} {F : Formula n}
    {s t : Literal n} (w : FailureWalk (F := F) s t) :
    sourceTermsValue F (walkFirstFailureTerms w) =
      literalPolynomial s - walkProduct w := by
  rw [walkFirstFailureTerms_value]
  cases w with
  | @edge s t h =>
      simpa [walkVertices, walkProduct] using
        (firstFailureSum_telescope (literalPolynomial s) [literalPolynomial t])
  | @cons s mid t h rest =>
      calc
        firstFailureSum
            (literalPolynomial s :: (walkVertices rest).map literalPolynomial) =
            literalPolynomial s -
              (literalPolynomial s :: (walkVertices rest).map literalPolynomial).prod :=
          firstFailureSum_telescope (literalPolynomial s)
            ((walkVertices rest).map literalPolynomial)
        _ = literalPolynomial s - walkProduct (.cons h rest) := by
          simp [walkVertices_product, walkProduct]

theorem walkProduct_factor {n : Nat} {F : Formula n} {s t : Literal n}
    (w : FailureWalk (F := F) s t) :
    walkProduct w =
      literalPolynomial s * walkInteriorProduct w * literalPolynomial t := by
  induction w with
  | edge h => simp [walkProduct, walkInteriorProduct]
  | @cons s mid t h rest ih =>
      simp only [walkProduct, walkInteriorProduct]
      rw [ih]
      ring

theorem sourcePlaceholder_substitution {n : Nat} (F : Formula n)
    (terms : List (SourceTerm n F.length)) :
    MvPolynomial.aeval (sourceGeneratorPolynomial F)
      (sourcePlaceholderPolynomial terms) = sourceTermsValue F terms := by
  induction terms with
  | nil => simp [sourcePlaceholderPolynomial, sourceTermsValue]
  | cons term terms ih =>
      change (MvPolynomial.eval (sourceGeneratorPolynomial F))
          (MvPolynomial.C term.2 * MvPolynomial.X term.1 +
            sourcePlaceholderPolynomial terms) =
        term.2 * sourceGeneratorPolynomial F term.1 + sourceTermsValue F terms
      have ih' : (MvPolynomial.eval (sourceGeneratorPolynomial F))
          (sourcePlaceholderPolynomial terms) = sourceTermsValue F terms := by
        exact ih
      rw [map_add, map_mul]
      simp only [MvPolynomial.eval_C, MvPolynomial.eval_X, one_mul, ih']

theorem sourcePlaceholder_zero {n m : Nat} (terms : List (SourceTerm n m)) :
    MvPolynomial.aeval (fun _ : SourceGenerator n m => (0 : SourcePoly n))
      (sourcePlaceholderPolynomial terms) = 0 := by
  induction terms with
  | nil => simp [sourcePlaceholderPolynomial]
  | cons term terms ih =>
      change (MvPolynomial.aeval (fun _ : SourceGenerator n m => (0 : SourcePoly n)))
          (MvPolynomial.C term.2 * MvPolynomial.X term.1 +
            sourcePlaceholderPolynomial terms) = 0
      rw [map_add, map_mul]
      simp [ih]

theorem complementaryWalkProducts {n : Nat} {F : Formula n} (v : Fin n)
    (p : FailureWalk (F := F) (positive v) (negative v))
    (q : FailureWalk (F := F) (negative v) (positive v)) :
    walkProduct p + walkProduct q =
      booleanSourcePolynomial v *
        (walkInteriorProduct p + walkInteriorProduct q) := by
  have hneg : literalPolynomial (negative v) =
      1 + literalPolynomial (positive v) := by
    simpa [opposite, positive, negative] using
      (literalPolynomial_opposite (positive v))
  have hpos : literalPolynomial (positive v) =
      1 + literalPolynomial (negative v) := by
    simpa [opposite, positive, negative] using
      (literalPolynomial_opposite (negative v))
  have hboolPos :
      literalPolynomial (positive v) *
        (1 + literalPolynomial (positive v)) =
        booleanSourcePolynomial v := by
      simpa [edgeDefect, positive] using
      (literalPolynomial_defect_is_boolean (positive v))
  have hboolNeg :
      literalPolynomial (negative v) *
        (1 + literalPolynomial (negative v)) =
        booleanSourcePolynomial v := by
      simpa [edgeDefect, negative] using
      (literalPolynomial_defect_is_boolean (negative v))
  have hp :
      walkProduct p =
        booleanSourcePolynomial v * walkInteriorProduct p := by
    calc
      walkProduct p =
          literalPolynomial (positive v) * walkInteriorProduct p *
            (1 + literalPolynomial (positive v)) := by
        rw [walkProduct_factor p, hneg]
      _ = (literalPolynomial (positive v) *
            (1 + literalPolynomial (positive v))) * walkInteriorProduct p := by ring
      _ = booleanSourcePolynomial v * walkInteriorProduct p := by rw [hboolPos]
  have hq :
      walkProduct q =
        booleanSourcePolynomial v * walkInteriorProduct q := by
    calc
      walkProduct q =
          literalPolynomial (negative v) * walkInteriorProduct q *
            (1 + literalPolynomial (negative v)) := by
        rw [walkProduct_factor q, hpos]
      _ = (literalPolynomial (negative v) *
            (1 + literalPolynomial (negative v))) * walkInteriorProduct q := by ring
      _ = booleanSourcePolynomial v * walkInteriorProduct q := by rw [hboolNeg]
  rw [hp, hq]
  ring

theorem twoPathFirstFailureTerms_value {n : Nat} {F : Formula n} (v : Fin n)
    (p : FailureWalk (F := F) (positive v) (negative v))
    (q : FailureWalk (F := F) (negative v) (positive v)) :
    sourceTermsValue F (twoPathFirstFailureTerms v p q) = 1 := by
  have hneg : literalPolynomial (negative v) =
      1 + literalPolynomial (positive v) := by
    simpa [opposite, positive, negative] using
      (literalPolynomial_opposite (positive v))
  have hp := walkFirstFailureTerms_telescope p
  have hq := walkFirstFailureTerms_telescope q
  have hprod := complementaryWalkProducts v p q
  have hBooleanTerm :
      sourceTermsValue F
        [(.boolean v, walkInteriorProduct p + walkInteriorProduct q)] =
        (walkInteriorProduct p + walkInteriorProduct q) *
          booleanSourcePolynomial v := by
    simp [sourceTermsValue, sourceGeneratorPolynomial]
  calc
    sourceTermsValue F (twoPathFirstFailureTerms v p q) =
        (literalPolynomial (positive v) - walkProduct p) +
          (literalPolynomial (negative v) - walkProduct q) +
          (walkInteriorProduct p + walkInteriorProduct q) *
            booleanSourcePolynomial v := by
      simp [twoPathFirstFailureTerms, appendSourceTerms_value, hp, hq,
        hBooleanTerm]
      ring
    _ = literalPolynomial (positive v) + literalPolynomial (negative v) := by
      calc
        _ = literalPolynomial (positive v) + literalPolynomial (negative v) -
              (walkProduct p + walkProduct q) +
              (walkInteriorProduct p + walkInteriorProduct q) *
                booleanSourcePolynomial v := by ring
        _ = literalPolynomial (positive v) + literalPolynomial (negative v) := by
          rw [hprod]
          ring
    _ = 1 := by
      rw [hneg]
      calc
        literalPolynomial (positive v) +
            (1 + literalPolynomial (positive v)) =
          (literalPolynomial (positive v) + literalPolynomial (positive v)) + 1 := by ring
        _ = 1 := by rw [sourcePoly_add_self]; simp

theorem edgeFirstFailureTerms_length_le_two {n : Nat} {F : Formula n}
    {s t : Literal n} (h : ImpEdge F s t) :
    (edgeFirstFailureTerms h).length ≤ 2 := by
  classical
  dsimp [edgeFirstFailureTerms]
  split <;> simp

theorem walkFirstFailureTerms_length_le {n : Nat} {F : Formula n}
    {s t : Literal n} (w : FailureWalk (F := F) s t) :
    (walkFirstFailureTerms w).length ≤ 2 * walkEdgeCount w := by
  induction w with
  | edge h =>
      simpa [walkFirstFailureTerms, walkEdgeCount] using
        edgeFirstFailureTerms_length_le_two h
  | @cons s mid t h rest ih =>
      simp only [walkFirstFailureTerms, scaleSourceTerms,
        List.length_append, List.length_map, walkEdgeCount]
      have he := edgeFirstFailureTerms_length_le_two h
      omega

theorem twoPathFirstFailureTerms_length_le {n : Nat} {F : Formula n}
    (v : Fin n)
    (p : FailureWalk (F := F) (positive v) (negative v))
    (q : FailureWalk (F := F) (negative v) (positive v)) :
    (twoPathFirstFailureTerms v p q).length ≤
      2 * (walkEdgeCount p + walkEdgeCount q) + 1 := by
  have hp := walkFirstFailureTerms_length_le p
  have hq := walkFirstFailureTerms_length_le q
  simp only [twoPathFirstFailureTerms, List.length_append,
    List.length_cons, List.length_nil]
  omega

end TwoSatImplicationPaths

theorem solution {n : Nat} (F : Formula n)
    (hwidth : ∀ c ∈ F, c.card ≤ 2) (hne : ∀ c ∈ F, c.Nonempty)
    (hunsat : ¬ ∃ a : Fin n → Bool, IsSatisfying F a) :
    ∃ v : Fin n,
      ∃ p : FailureWalk (F := F) (positive v) (negative v),
      ∃ q : FailureWalk (F := F) (negative v) (positive v),
        MvPolynomial.aeval (sourceGeneratorPolynomial F)
            (sourcePlaceholderPolynomial (twoPathFirstFailureTerms v p q)) = 1 ∧
          MvPolynomial.aeval
            (fun _ : SourceGenerator n F.length => (0 : SourcePoly n))
            (sourcePlaceholderPolynomial (twoPathFirstFailureTerms v p q)) = 0 ∧
        (twoPathFirstFailureTerms v p q).length ≤
          2 * (walkEdgeCount p + walkEdgeCount q) + 1 := by
  obtain ⟨v, hp, hq⟩ := unsat_implies_contradictorySCC F hwidth hne hunsat
  have hpn : positive v ≠ negative v := by
    intro h
    have hbit : true = false := by
      simpa [positive, negative] using congrArg Prod.snd h
    cases hbit
  have hnp : negative v ≠ positive v := by
    intro h
    have hbit : false = true := by
      simpa [positive, negative] using congrArg Prod.snd h
    cases hbit
  obtain ⟨p⟩ := finiteWalk_of_impPath_of_ne hp hpn
  obtain ⟨q⟩ := finiteWalk_of_impPath_of_ne hq hnp
  refine ⟨v, p, q, ?_⟩
  constructor
  · rw [sourcePlaceholder_substitution]
    exact twoPathFirstFailureTerms_value v p q
  · constructor
    · exact sourcePlaceholder_zero (twoPathFirstFailureTerms v p q)
    · exact twoPathFirstFailureTerms_length_le v p q

def oneVariable : Fin 1 := ⟨0, by decide⟩

def oneVariableOppositeUnitFormula : Formula 1 :=
  [({positive oneVariable} : Finset (Literal 1)), {negative oneVariable}]

theorem complement_edge_has_boolean_repair_slot {n : Nat} {F : Formula n}
    {s : Literal n} (h : ImpEdge F s (opposite s)) :
    ∃ j : Fin F.length,
      edgeFirstFailureTerms h = [(.clause j, 1), (.boolean s.1, 1)] := by
  classical
  let c : Finset (Literal n) := Classical.choose h
  have hc : c ∈ F := (Classical.choose_spec h).1
  let j : Fin F.length := sourceSlotOfMem F hc
  refine ⟨j, ?_⟩
  simp [edgeFirstFailureTerms, c, j]

theorem one_variable_opposite_units_certificate :
    (¬ ∃ a : Fin 1 → Bool,
      IsSatisfying oneVariableOppositeUnitFormula a) ∧
    ∃ p : FailureWalk (F := oneVariableOppositeUnitFormula)
        (positive oneVariable) (negative oneVariable),
      ∃ q : FailureWalk (F := oneVariableOppositeUnitFormula)
        (negative oneVariable) (positive oneVariable),
        MvPolynomial.aeval
            (sourceGeneratorPolynomial oneVariableOppositeUnitFormula)
            (sourcePlaceholderPolynomial
              (twoPathFirstFailureTerms oneVariable p q)) = 1 ∧
          MvPolynomial.aeval
            (fun _ : SourceGenerator 1 oneVariableOppositeUnitFormula.length =>
              (0 : SourcePoly 1))
            (sourcePlaceholderPolynomial
              (twoPathFirstFailureTerms oneVariable p q)) = 0 := by
  constructor
  · have h := opposite_unit_clauses_regression oneVariable
    simpa [oneVariableOppositeUnitFormula] using h.1
  · have hp : ImpEdge oneVariableOppositeUnitFormula
        (positive oneVariable) (negative oneVariable) := by
      simpa [oneVariableOppositeUnitFormula, positive, negative, opposite] using
        (unit_clause_edge
          (F := oneVariableOppositeUnitFormula)
          (t := negative oneVariable) (by simp [oneVariableOppositeUnitFormula]))
    have hq : ImpEdge oneVariableOppositeUnitFormula
        (negative oneVariable) (positive oneVariable) := by
      simpa [oneVariableOppositeUnitFormula, positive, negative, opposite] using
        (unit_clause_edge
          (F := oneVariableOppositeUnitFormula)
          (t := positive oneVariable) (by simp [oneVariableOppositeUnitFormula]))
    let p : FailureWalk (F := oneVariableOppositeUnitFormula)
        (positive oneVariable) (negative oneVariable) := .edge hp
    let q : FailureWalk (F := oneVariableOppositeUnitFormula)
        (negative oneVariable) (positive oneVariable) := .edge hq
    refine ⟨p, q, ?_, ?_⟩
    · rw [sourcePlaceholder_substitution]
      exact twoPathFirstFailureTerms_value oneVariable p q
    · exact sourcePlaceholder_zero (twoPathFirstFailureTerms oneVariable p q)

theorem contract : P06_TwoSatPathFirstFailureIPSClaim := by
  intro n F hwidth hne hunsat
  exact _root_.solution F hwidth hne hunsat

#check _root_.solution
#check TwoSatImplicationPaths.twoPathFirstFailureTerms_length_le
#print axioms _root_.solution
#print axioms contract
#print axioms one_variable_opposite_units_certificate
