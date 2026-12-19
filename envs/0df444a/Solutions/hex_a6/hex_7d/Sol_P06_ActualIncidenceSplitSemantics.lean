-- Prove2me | solution 1 for P06_ActualIncidenceSplitSemantics
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T17:03:03.680369+00:00
-- url     : https://prove2.me/submissions/252b5720-5d2c-4330-b8b8-b36eaaee6bb9

import Definitions.hex_ae.hex_36.Def_P06_ActualIncidenceSplitBridge

set_option autoImplicit false
open TreewidthEncoding
open TreewidthEncoding.ActualIncidenceSplit

/-- The root semantic bridge: actual occurrence restrictions of an original
CNF are equivalent to the already published splitCNFSat model. -/
theorem solution {V C : Type*} (vs : VarSide V) (cs : ClauseSide C)
    (clauses : C → List (V × Bool)) (hvalid : ValidSides vs cs clauses)
    (l : L vs → Bool) (r : R vs → Bool) :
    IncidenceSplitStatement vs cs clauses hvalid l r := by
  change splitCNFSat (leftMap vs cs clauses) (rightMap vs cs clauses)
      (separatorMap vs cs clauses) l r ↔
    ∃ a : V → Bool, (∀ c, clauseSatisfied a (clauses c)) ∧
      restrictLeft vs a = l ∧ restrictRight vs a = r
  classical
  constructor
  · rintro ⟨s, hleft, hright, hsep⟩
    refine ⟨glue vs l s r, ?_, ?_, ?_⟩
    · intro c
      cases hc : cs c with
      | left =>
        have hNoRight : ∀ v, Incidence clauses c v → vs v ≠ .right :=
          hvalid.1 c hc
        have hpart := hleft ⟨c, hc⟩
        have hNoRight' : ∀ v, (∃ b, (v, b) ∈ clauses c) → vs v ≠ .right := by
          intro v hv
          exact hNoRight v hv
        exact (left_clause_iff_two_parts vs l s r (clauses c) hNoRight').mpr
          (by simpa [leftMap, toLeftClause] using hpart)
      | right =>
        have hNoLeft : ∀ v, Incidence clauses c v → vs v ≠ .left :=
          hvalid.2 c hc
        have hpart := hright ⟨c, hc⟩
        have hNoLeft' : ∀ v, (∃ b, (v, b) ∈ clauses c) → vs v ≠ .left := by
          intro v hv
          exact hNoLeft v hv
        exact (right_clause_iff_two_parts vs l s r (clauses c) hNoLeft').mpr
          (by simpa [rightMap, toRightClause] using hpart)
      | separator =>
        have hparts := hsep ⟨c, hc⟩
        have hparts' :
            clauseSatisfied s (project vs .separator (clauses c)) ∨
              clauseSatisfied l (project vs .left (clauses c)) ∨
                clauseSatisfied r (project vs .right (clauses c)) := by
          simpa [separatorMap, toSeparatorClause, separatorClausesSatOnS,
            separatorClausesSatOnL, separatorClausesSatOnR] using hparts
        rcases hparts' with hs | hl | hr
        · exact (original_clause_iff_three_parts vs l s r (clauses c)).mpr
            (Or.inr (Or.inl hs))
        · exact (original_clause_iff_three_parts vs l s r (clauses c)).mpr
            (Or.inl hl)
        · exact (original_clause_iff_three_parts vs l s r (clauses c)).mpr
            (Or.inr (Or.inr hr))
    · exact restrict_glue_left vs l s r
    · exact restrict_glue_right vs l s r
  · rintro ⟨a, hsat, hleft, hright⟩
    have hglue : glue vs l (restrictSep vs a) r = a := by
      funext v
      cases hv : vs v with
      | left =>
        have h := congrFun hleft ⟨v, hv⟩
        simpa [restrictLeft, glue, hv] using h.symm
      | separator => simp [glue, restrictSep, hv]
      | right =>
        have h := congrFun hright ⟨v, hv⟩
        simpa [restrictRight, glue, hv] using h.symm
    refine ⟨restrictSep vs a, ?_, ?_, ?_⟩
    · intro csub
      rcases csub with ⟨c, hc⟩
      cases hcs : cs c with
      | left =>
        have hNoRight : ∀ v, Incidence clauses c v → vs v ≠ .right := hvalid.1 c hcs
        have hNoRight' : ∀ v, (∃ b, (v, b) ∈ clauses c) → vs v ≠ .right := by
          intro v hv
          exact hNoRight v hv
        exact (left_clause_iff_two_parts vs l (restrictSep vs a) r
          (clauses c) hNoRight').mp (by simpa [hglue] using hsat c)
      | separator => simp [hcs] at hc
      | right => simp [hcs] at hc
    · intro csub
      rcases csub with ⟨c, hc⟩
      cases hcs : cs c with
      | right =>
        have hNoLeft : ∀ v, Incidence clauses c v → vs v ≠ .left := hvalid.2 c hcs
        have hNoLeft' : ∀ v, (∃ b, (v, b) ∈ clauses c) → vs v ≠ .left := by
          intro v hv
          exact hNoLeft v hv
        exact (right_clause_iff_two_parts vs l (restrictSep vs a) r
          (clauses c) hNoLeft').mp (by simpa [hglue] using hsat c)
      | left => simp [hcs] at hc
      | separator => simp [hcs] at hc
    · intro csub
      rcases csub with ⟨c, hc⟩
      cases hcs : cs c with
      | separator =>
        have hthree := (original_clause_iff_three_parts vs l (restrictSep vs a) r
          (clauses c)).mp (by simpa [hglue] using hsat c)
        rcases hthree with hl | hs | hr
        · exact Or.inr (Or.inl hl)
        · exact Or.inl hs
        · exact Or.inr (Or.inr hr)
      | left => simp [hcs] at hc
      | right => simp [hcs] at hc

/-- The endpoint projection statement makes the semantic bridge directly
usable for soundness and completeness of port observations. -/
def originalEndpointProjection {V C : Type*} (vs : VarSide V)
    (clauses : C → List (V × Bool)) {k : Nat}
    (output : Fin k → L vs) (input : Fin k → R vs)
    (y x : Fin k → Bool) : Prop :=
  ∃ a : V → Bool, (∀ c, clauseSatisfied a (clauses c)) ∧
    (∀ i, a (output i).1 = y i) ∧ (∀ i, a (input i).1 = x i)

def splitEndpointProjection {V C : Type*} (vs : VarSide V) (cs : ClauseSide C)
    (clauses : C → List (V × Bool)) {k : Nat}
    (output : Fin k → L vs) (input : Fin k → R vs)
    (y x : Fin k → Bool) : Prop :=
  ∃ l r, splitCNFSat (leftMap vs cs clauses) (rightMap vs cs clauses)
      (separatorMap vs cs clauses) l r ∧
    (∀ i, l (output i) = y i) ∧ (∀ i, r (input i) = x i)

theorem endpoint_projection_iff_original {V C : Type*} (vs : VarSide V)
    (cs : ClauseSide C) (clauses : C → List (V × Bool))
    (hvalid : ValidSides vs cs clauses) {k : Nat}
    (output : Fin k → L vs) (input : Fin k → R vs) (y x : Fin k → Bool) :
    splitEndpointProjection vs cs clauses output input y x ↔
      originalEndpointProjection vs clauses output input y x := by
  constructor
  · rintro ⟨l, r, hsplit, hout, hin⟩
    obtain ⟨a, hsat, hleft, hright⟩ :=
      (solution vs cs clauses hvalid l r).mp hsplit
    refine ⟨a, hsat, ?_, ?_⟩
    · intro i
      calc
        a (output i).1 = restrictLeft vs a (output i) := by rfl
        _ = l (output i) := congrFun hleft (output i)
        _ = y i := hout i
    · intro i
      calc
        a (input i).1 = restrictRight vs a (input i) := by rfl
        _ = r (input i) := congrFun hright (input i)
        _ = x i := hin i
  · rintro ⟨a, hsat, hout, hin⟩
    let l := restrictLeft vs a
    let r := restrictRight vs a
    have hsplit := (solution vs cs clauses hvalid l r).mpr ⟨a, hsat, rfl, rfl⟩
    refine ⟨l, r, hsplit, ?_, ?_⟩
    · exact hout
    · exact hin

#check _root_.solution
#print axioms _root_.solution
#print axioms endpoint_projection_iff_original
