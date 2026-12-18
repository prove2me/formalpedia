-- Prove2me | solution 1 for P06_SubsumptionBackdoorReduction
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T09:15:18.019201+00:00
-- url     : https://prove2.me/submissions/94da1b96-9cd9-4f22-8e22-da2b65692ec0

import Definitions.hex_c1.hex_23.Def_P06_SubsumptionBackdoorModel

namespace SubsumptionReduction

theorem liftedClause_vars_assigned {α : Type} [DecidableEq α]
    (G : CNF α) (C : Clause α) (hC : C ∈ G) :
    ∀ l ∈ liftClause C, l.1 ∈ assignedVars G := by
  intro l hl
  rcases Finset.mem_image.mp hl with ⟨old, hold, rfl⟩
  apply Finset.mem_image.mpr
  refine ⟨old.1, ?_, rfl⟩
  apply Finset.mem_biUnion.mpr
  exact ⟨C, hC, Finset.mem_image.mpr ⟨old, hold, rfl⟩⟩

theorem residual_lifted_unsatisfied_is_empty
    {α : Type} [DecidableEq α] (G : CNF α) (C : Clause α) (hC : C ∈ G) :
    residualClause (assignedVars G) (liftClause C) = ∅ := by
  classical
  ext l
  simp only [residualClause, Finset.mem_filter]
  constructor
  · rintro ⟨hl, hn⟩
    exact (hn (liftedClause_vars_assigned G C hC l hl)).elim
  · intro h
    simp at h

theorem minimalClauses_empty_if_present
    {α : Type} [DecidableEq α] (R : CNF α) (hempty : ∅ ∈ R) :
    subsetMinimalCNF R = ({∅} : CNF α) := by
  classical
  ext C
  simp only [subsetMinimalCNF, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hC, hmin⟩
    have h := hmin ∅ hempty (by simp)
    exact h.symm
  · intro hC
    subst C
    refine ⟨hempty, ?_⟩
    intro D hD hsub
    simpa using hsub

theorem emptyCNF_doubleOccurrence {α : Type} [DecidableEq α] :
    doubleOccurrence ({∅} : CNF α) := by
  intro x
  have hocc : occurrenceClauses x ({∅} : CNF α) = ∅ := by
    ext C
    simp only [occurrenceClauses, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, ⟨s, hs⟩⟩
      simp at hs
    · intro h
      simp at h
  rw [hocc]
  simp

theorem unsat_gives_empty_residual
    {α : Type} [Fintype α] [DecidableEq α]
    (G : CNF α) (hunsat : ¬ ∃ σ : α → Bool, satisfiesCNF σ G)
    (ρ : Sum α (Fin 5) → Bool) :
    (∅ : Clause (Sum α (Fin 5))) ∈
      residualCNF (assignedVars G) ρ (reductionFormula G) := by
  classical
  have hleft : ¬ satisfiesCNF (fun a : α => ρ (Sum.inl a)) G := by
    intro hs
    exact hunsat ⟨fun a => ρ (Sum.inl a), hs⟩
  have hbad : ∃ C ∈ G, ∀ l ∈ C, ρ (Sum.inl l.1) ≠ l.2 := by
    by_contra hn
    apply hleft
    intro C hC
    by_contra hno
    apply hn
    refine ⟨C, hC, ?_⟩
    intro l hl
    by_contra hneq
    exact hno ⟨l, hl, by simpa using hneq⟩
  rcases hbad with ⟨C, hC, hfalse⟩
  have hnotSatisfied : ¬ clauseSatisfied (assignedVars G) ρ (liftClause C) := by
    rintro ⟨l, hl, hB, heq⟩
    rcases Finset.mem_image.mp hl with ⟨old, hold, rfl⟩
    exact hfalse old hold heq
  apply Finset.mem_image.mpr
  refine ⟨liftClause C, ?_, residual_lifted_unsatisfied_is_empty G C hC⟩
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_union.mpr
    exact Or.inl (Finset.mem_image.mpr ⟨C, hC, rfl⟩)
  · exact hnotSatisfied

theorem unsat_verifiesCandidate
    {α : Type} [Fintype α] [DecidableEq α]
    (G : CNF α) (hunsat : ¬ ∃ σ : α → Bool, satisfiesCNF σ G) :
    verifiesCandidate G := by
  intro ρ
  have hempty := unsat_gives_empty_residual G hunsat ρ
  rw [minimalClauses_empty_if_present _ hempty]
  exact emptyCNF_doubleOccurrence

theorem liftedClause_satisfied
    {α : Type} [Fintype α] [DecidableEq α]
    (G : CNF α) (ρ : Sum α (Fin 5) → Bool)
    (C : Clause α) (hC : C ∈ G)
    (hsat : ∃ l ∈ C, ρ (Sum.inl l.1) = l.2) :
    clauseSatisfied (assignedVars G) ρ (liftClause C) := by
  rcases hsat with ⟨l, hl, heq⟩
  have hB : Sum.inl l.1 ∈ assignedVars G :=
    liftedClause_vars_assigned G C hC (liftLit l) (Finset.mem_image.mpr ⟨l, hl, rfl⟩)
  exact ⟨liftLit l, Finset.mem_image.mpr ⟨l, hl, rfl⟩, hB, heq⟩

theorem satisfiedCNF_lift_has_no_residual
    {α : Type} [Fintype α] [DecidableEq α]
    (G : CNF α) (ρ : Sum α (Fin 5) → Bool)
    (hsat : satisfiesCNF (fun a : α => ρ (Sum.inl a)) G) :
    residualCNF (assignedVars G) ρ (liftCNF G) = ∅ := by
  classical
  have hfilter :
      (liftCNF G).filter
        (fun C => ¬ clauseSatisfied (assignedVars G) ρ C) = ∅ := by
    ext C
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hC, hnot⟩
      rcases Finset.mem_image.mp hC with ⟨old, hold, rfl⟩
      exact (hnot (liftedClause_satisfied G ρ old hold (hsat old hold))).elim
    · intro h
      simp at h
  rw [residualCNF, hfilter]
  simp

theorem gadget_literals_unassigned
    {α : Type} [DecidableEq α] (G : CNF α)
    (C : Clause (Sum α (Fin 5))) (hC : C ∈ gadget (α := α)) :
    ∀ l ∈ C, l.1 ∉ assignedVars G := by
  intro l hl
  have hunassigned (i : Fin 5) : Sum.inr i ∉ assignedVars G := by
    simp [assignedVars, formulaVariables]
  simp only [gadget, Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with hC | hC | hC | hC | hC
  · subst C
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with hl | hl
    · subst l; exact hunassigned 0
    · subst l; exact hunassigned 1
  · subst C
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with hl | hl
    · subst l; exact hunassigned 0
    · subst l; exact hunassigned 2
  · subst C
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with hl | hl
    · subst l; exact hunassigned 0
    · subst l; exact hunassigned 3
  · subst C
    simp only [Finset.mem_singleton] at hl
    subst l
    exact hunassigned 4
  · subst C
    simp only [Finset.mem_singleton] at hl
    subst l
    exact hunassigned 4

theorem gadget_residualClause_eq
    {α : Type} [DecidableEq α] (G : CNF α)
    (C : Clause (Sum α (Fin 5))) (hC : C ∈ gadget (α := α)) :
    residualClause (assignedVars G) C = C := by
  ext l
  simp only [residualClause, Finset.mem_filter]
  constructor
  · rintro ⟨hl, _⟩
    exact hl
  · intro hl
    exact ⟨hl, gadget_literals_unassigned G C hC l hl⟩

theorem gadget_clause_not_satisfied
    {α : Type} [DecidableEq α] (G : CNF α)
    (ρ : Sum α (Fin 5) → Bool)
    (C : Clause (Sum α (Fin 5))) (hC : C ∈ gadget (α := α)) :
    ¬ clauseSatisfied (assignedVars G) ρ C := by
  rintro ⟨l, hl, hB, _⟩
  exact (gadget_literals_unassigned G C hC l hl) hB

theorem gadget_residual_eq
    {α : Type} [DecidableEq α] (G : CNF α)
    (ρ : Sum α (Fin 5) → Bool) :
    residualCNF (assignedVars G) ρ (gadget (α := α)) =
      gadget (α := α) := by
  classical
  ext C
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨D, hD, hEq⟩
    rcases Finset.mem_filter.mp hD with ⟨hDg, _⟩
    rw [gadget_residualClause_eq G D hDg] at hEq
    exact hEq ▸ hDg
  · intro hC
    apply Finset.mem_image.mpr
    refine ⟨C, ?_, gadget_residualClause_eq G C hC⟩
    apply Finset.mem_filter.mpr
    exact ⟨hC, gadget_clause_not_satisfied G ρ C hC⟩

theorem gadget_subset_eq
    {α : Type} [DecidableEq α]
    (C D : Clause (Sum α (Fin 5)))
    (hC : C ∈ gadget (α := α)) (hD : D ∈ gadget (α := α))
    (hsub : C ⊆ D) : C = D := by
  simp only [gadget, Finset.mem_insert, Finset.mem_singleton] at hC hD
  rcases hC with hC | hC | hC | hC | hC
  all_goals rcases hD with hD | hD | hD | hD | hD
  all_goals subst C
  all_goals subst D
  all_goals simp_all [freshVar, posLit, negLit, Finset.subset_iff]

theorem subsetMinimal_gadget
    {α : Type} [DecidableEq α] :
    subsetMinimalCNF (gadget (α := α)) = gadget (α := α) := by
  classical
  ext C
  simp only [subsetMinimalCNF, Finset.mem_filter]
  constructor
  · rintro ⟨hC, _⟩
    exact hC
  · intro hC
    refine ⟨hC, ?_⟩
    intro D hD hsub
    exact gadget_subset_eq D C hD hC hsub

theorem residualCNF_union
    {α : Type} [DecidableEq α] (B : Finset α) (ρ : α → Bool)
    (F H : CNF α) :
    residualCNF B ρ (F ∪ H) =
      residualCNF B ρ F ∪ residualCNF B ρ H := by
  classical
  simp [residualCNF, Finset.filter_union, Finset.image_union]

theorem residualReduction_eq_gadget
    {α : Type} [Fintype α] [DecidableEq α]
    (G : CNF α) (ρ : Sum α (Fin 5) → Bool)
    (hsat : satisfiesCNF (fun a : α => ρ (Sum.inl a)) G) :
    residualCNF (assignedVars G) ρ (reductionFormula G) =
      gadget (α := α) := by
  unfold reductionFormula
  rw [residualCNF_union]
  rw [satisfiedCNF_lift_has_no_residual G ρ hsat, gadget_residual_eq G ρ]
  simp

theorem gadget_not_doubleOccurrence
    {α : Type} [DecidableEq α] :
    ¬ doubleOccurrence (gadget (α := α)) := by
  intro h
  have hx := h (freshVar (α := α) (0 : Fin 5))
  let x := freshVar (α := α) (0 : Fin 5)
  let A : Clause (Sum α (Fin 5)) := {posLit x, posLit (freshVar (α := α) 1)}
  let B : Clause (Sum α (Fin 5)) := {posLit x, posLit (freshVar (α := α) 2)}
  let C : Clause (Sum α (Fin 5)) := {posLit x, posLit (freshVar (α := α) 3)}
  classical
  have hocc : occurrenceClauses x (gadget (α := α)) = {A, B, C} := by
    ext D
    constructor
    · intro hD
      rcases Finset.mem_filter.mp hD with ⟨hDg, hoccD⟩
      simp only [gadget, Finset.mem_insert, Finset.mem_singleton] at hDg
      rcases hDg with hDg | hDg | hDg | hDg | hDg
      all_goals subst D
      all_goals simp [variableOccurs, freshVar, posLit, negLit, A, B, C, x] at hoccD ⊢
    · intro hD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with hD | hD | hD
      all_goals subst D
      all_goals simp [occurrenceClauses, variableOccurs, gadget, freshVar, posLit,
        negLit, A, B, C, x]
  have hcard : (occurrenceClauses x (gadget (α := α))).card = 3 := by
    rw [hocc]
    rw [Finset.card_triple_eq_three_iff]
    constructor
    · intro hab
      have hm : posLit (freshVar (α := α) 1) ∈ A := by simp [A]
      rw [hab] at hm
      simp [B, x, freshVar, posLit] at hm
    · constructor
      · intro hac
        have hm : posLit (freshVar (α := α) 1) ∈ A := by simp [A]
        rw [hac] at hm
        simp [C, x, freshVar, posLit] at hm
      · intro hbc
        have hm : posLit (freshVar (α := α) 2) ∈ B := by simp [B]
        rw [hbc] at hm
        simp [C, x, freshVar, posLit] at hm
  have hx := h x
  omega

theorem sat_fails_verifiesCandidate
    {α : Type} [Fintype α] [DecidableEq α]
    (G : CNF α) (σ : α → Bool) (hsat : satisfiesCNF σ G) :
    ¬ verifiesCandidate G := by
  intro hv
  let ρ : Sum α (Fin 5) → Bool := Sum.elim σ (fun _ => false)
  have hleft : satisfiesCNF (fun a : α => ρ (Sum.inl a)) G := by
    simpa [ρ] using hsat
  have hres := residualReduction_eq_gadget G ρ hleft
  have hdouble := hv ρ
  rw [hres, subsetMinimal_gadget] at hdouble
  exact gadget_not_doubleOccurrence hdouble

theorem verifiesCandidate_iff_unsat
    {α : Type} [Fintype α] [DecidableEq α] (G : CNF α) :
    verifiesCandidate G ↔ ¬ ∃ σ : α → Bool, satisfiesCNF σ G := by
  constructor
  · intro hv hs
    rcases hs with ⟨σ, hsat⟩
    exact (sat_fails_verifiesCandidate G σ hsat) hv
  · intro hunsat
    exact unsat_verifiesCandidate G hunsat

theorem reductionFormula_unsatisfiable
    {α : Type} [DecidableEq α] (G : CNF α) :
    ¬ ∃ ρ : Sum α (Fin 5) → Bool,
      satisfiesCNF ρ (reductionFormula G) := by
  rintro ⟨ρ, hsat⟩
  let z : Sum α (Fin 5) := freshVar (α := α) 4
  have hzpos : ({posLit z} : Clause (Sum α (Fin 5))) ∈ gadget := by
    simp [gadget, freshVar, posLit, z]
  have hzneg : ({negLit z} : Clause (Sum α (Fin 5))) ∈ gadget := by
    simp [gadget, freshVar, negLit, z]
  have hp := hsat {posLit z} (Finset.mem_union.mpr (Or.inr hzpos))
  have hn := hsat {negLit z} (Finset.mem_union.mpr (Or.inr hzneg))
  rcases hp with ⟨lp, hlp, hp⟩
  rcases hn with ⟨ln, hln, hn⟩
  simp only [Finset.mem_singleton] at hlp hln
  subst lp
  subst ln
  exact Bool.noConfusion (hn.symm.trans hp)

theorem reductionFormula_width_three
    {α : Type} [DecidableEq α] (G : CNF α)
    (hwidth : widthAtMostThree G) :
    widthAtMostThree (reductionFormula G) := by
  intro C hC
  rcases Finset.mem_union.mp hC with hleft | hright
  · rcases Finset.mem_image.mp hleft with ⟨old, hold, rfl⟩
    exact (Finset.card_image_le).trans (hwidth old hold)
  · simp only [gadget, Finset.mem_insert, Finset.mem_singleton] at hright
    rcases hright with hright | hright | hright | hright | hright
    all_goals subst C
    all_goals simp [freshVar, posLit, negLit]

theorem reductionFormula_card_le
    {α : Type} [DecidableEq α] (G : CNF α) :
    (reductionFormula G).card ≤ G.card + 5 := by
  classical
  have hG : (liftCNF G).card ≤ G.card := Finset.card_image_le
  have hgad : (gadget (α := α)).card ≤ 5 := by
    change ({({posLit (freshVar (α := α) 0), posLit (freshVar (α := α) 1)} : Clause (Sum α (Fin 5))),
      {posLit (freshVar (α := α) 0), posLit (freshVar (α := α) 2)},
      {posLit (freshVar (α := α) 0), posLit (freshVar (α := α) 3)},
      {posLit (freshVar (α := α) 4)}, {negLit (freshVar (α := α) 4)}} : CNF (Sum α (Fin 5))).card ≤ 5
    exact Finset.card_le_five
  unfold reductionFormula
  exact (Finset.card_union_le _ _).trans (by omega)

theorem assignedVars_card
    {α : Type} [DecidableEq α] (G : CNF α) :
    (assignedVars G).card = (formulaVariables G).card := by
  classical
  unfold assignedVars
  exact Finset.card_image_iff.mpr (by
    intro a ha b hb hab
    exact Sum.inl.inj hab)

theorem doubleOccurrence_iff_noThreeOccurrence
    {α : Type} [DecidableEq α] (F : CNF α) :
    doubleOccurrence F ↔ ¬ threeOccurrenceWitness F := by
  classical
  constructor
  · intro h ⟨x, C₁, C₂, C₃, h₁, h₂, h₃, hx₁, hx₂, hx₃, h₁₂, h₁₃, h₂₃⟩
    have hlarge : 2 < (occurrenceClauses x F).card :=
      Finset.two_lt_card.mpr
        ⟨C₁, by simp [occurrenceClauses, h₁, hx₁],
          C₂, by simp [occurrenceClauses, h₂, hx₂],
          C₃, by simp [occurrenceClauses, h₃, hx₃],
          h₁₂, h₁₃, h₂₃⟩
    exact (not_lt_of_ge (h x)) hlarge
  · intro h x
    by_contra hcard
    have hlarge : 2 < (occurrenceClauses x F).card := by omega
    rcases Finset.two_lt_card.mp hlarge with
      ⟨C₁, h₁, C₂, h₂, C₃, h₃, h₁₂, h₁₃, h₂₃⟩
    have h₁' := (Finset.mem_filter.mp h₁).2
    have h₂' := (Finset.mem_filter.mp h₂).2
    have h₃' := (Finset.mem_filter.mp h₃).2
    exact h ⟨x, C₁, C₂, C₃,
      (Finset.mem_filter.mp h₁).1, (Finset.mem_filter.mp h₂).1,
      (Finset.mem_filter.mp h₃).1, h₁', h₂', h₃', h₁₂, h₁₃, h₂₃⟩

theorem badCertificateGivenBackdoor_iff_not_verifies
    {α : Type} [DecidableEq α] (B : Finset α) (F : CNF α) :
    badCertificateGivenBackdoor B F ↔ ¬ verifiesGivenBackdoor B F := by
  classical
  constructor
  · rintro ⟨ρ, hw⟩ hverify
    exact (doubleOccurrence_iff_noThreeOccurrence _).mp (hverify ρ) hw
  · intro hnot
    by_contra hno
    apply hnot
    intro ρ
    apply (doubleOccurrence_iff_noThreeOccurrence _).mpr
    intro hw
    exact hno ⟨ρ, hw⟩

theorem badCertificate_iff_not_verifies
    {α : Type} [Fintype α] [DecidableEq α] (G : CNF α) :
    badVerificationCertificate G ↔ ¬ verifiesCandidate G :=
  badCertificateGivenBackdoor_iff_not_verifies
    (assignedVars G) (reductionFormula G)

theorem residualCNF_card_le
    {α : Type} [DecidableEq α] (B : Finset α) (ρ : α → Bool)
    (F : CNF α) :
    (residualCNF B ρ F).card ≤ F.card := by
  classical
  unfold residualCNF
  exact (Finset.card_image_le).trans (Finset.card_filter_le _ _)

theorem residualCNF_width_three
    {α : Type} [DecidableEq α] (B : Finset α) (ρ : α → Bool)
    (F : CNF α) (hwidth : widthAtMostThree F) :
    widthAtMostThree (residualCNF B ρ F) := by
  classical
  intro C hC
  rcases Finset.mem_image.mp hC with ⟨D, hD, rfl⟩
  rcases Finset.mem_filter.mp hD with ⟨hD, _⟩
  calc
    (residualClause B D).card ≤ D.card := Finset.card_filter_le _ _
    _ ≤ 3 := hwidth D hD

theorem subsetMinimalCNF_width_three
    {α : Type} [DecidableEq α] (F : CNF α)
    (hwidth : widthAtMostThree F) :
    widthAtMostThree (subsetMinimalCNF F) := by
  intro C hC
  exact hwidth C (Finset.mem_filter.mp hC).1

theorem targetVariableCount
    {α : Type} [Fintype α] :
    Fintype.card (Sum α (Fin 5)) = Fintype.card α + 5 := by
  simp

theorem minimizedResidual_card_le
    {α : Type} [Fintype α] [DecidableEq α] (G : CNF α)
    (ρ : Sum α (Fin 5) → Bool) :
    (subsetMinimalCNF
      (residualCNF (assignedVars G) ρ (reductionFormula G))).card ≤ G.card + 5 := by
  classical
  exact (Finset.card_filter_le _ _).trans
    ((residualCNF_card_le (assignedVars G) ρ (reductionFormula G)).trans
      (reductionFormula_card_le G))

theorem minimizedResidual_width_three
    {α : Type} [Fintype α] [DecidableEq α] (G : CNF α)
    (hwidth : widthAtMostThree G) (ρ : Sum α (Fin 5) → Bool) :
    widthAtMostThree
      (subsetMinimalCNF
        (residualCNF (assignedVars G) ρ (reductionFormula G))) :=
  subsetMinimalCNF_width_three _
    (residualCNF_width_three (assignedVars G) ρ (reductionFormula G)
      (reductionFormula_width_three G hwidth))

end SubsumptionReduction

theorem solution {α : Type} [Fintype α] [DecidableEq α]
    (G : SubsumptionReduction.CNF α) :
    (SubsumptionReduction.verifiesCandidate G ↔
      ¬ ∃ σ : α → Bool, SubsumptionReduction.satisfiesCNF σ G) ∧
    (¬ ∃ ρ : Sum α (Fin 5) → Bool,
      SubsumptionReduction.satisfiesCNF ρ (SubsumptionReduction.reductionFormula G)) ∧
    (SubsumptionReduction.widthAtMostThree G →
      SubsumptionReduction.widthAtMostThree (SubsumptionReduction.reductionFormula G)) ∧
    (SubsumptionReduction.reductionFormula G).card ≤ G.card + 5 ∧
    (SubsumptionReduction.assignedVars G).card =
      (SubsumptionReduction.formulaVariables G).card ∧
    (∀ (B : Finset α) (F : SubsumptionReduction.CNF α),
      SubsumptionReduction.badCertificateGivenBackdoor B F ↔
        ¬ SubsumptionReduction.verifiesGivenBackdoor B F) := by
  exact ⟨SubsumptionReduction.verifiesCandidate_iff_unsat G,
    SubsumptionReduction.reductionFormula_unsatisfiable G,
    SubsumptionReduction.reductionFormula_width_three G,
    SubsumptionReduction.reductionFormula_card_le G,
    SubsumptionReduction.assignedVars_card G,
    fun B F => SubsumptionReduction.badCertificateGivenBackdoor_iff_not_verifies B F⟩

#print axioms solution
