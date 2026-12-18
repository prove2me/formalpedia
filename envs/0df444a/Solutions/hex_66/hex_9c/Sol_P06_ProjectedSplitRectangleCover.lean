-- Prove2me | solution 1 for P06_ProjectedSplitRectangleCover
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T08:41:19.499678+00:00
-- url     : https://prove2.me/submissions/1ce88f1d-952b-4d9b-9a7d-be5ba74ada87

import Definitions.hex_e0.hex_de.Def_P06_SeparatorRectangleModel

namespace TreewidthEncoding

theorem sepKey_card (S C : Type*) [Fintype S] [Fintype C] :
    letI : Fintype (SepKey S C) := sepKeyFintype S C
    Fintype.card (SepKey S C) = 2 ^ (Fintype.card S + Fintype.card C) := by
  classical
  change Fintype.card ((S → Bool) × (C → Bool)) = _
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool]
  simp [pow_add]

theorem splitSat_rectangle_cover {L R S CS : Type*}
    (leftBase : (L → Bool) → (S → Bool) → Prop)
    (rightBase : (R → Bool) → (S → Bool) → Prop)
    (sOnly : CS → (S → Bool) → Prop)
    (leftLit : CS → (S → Bool) → (L → Bool) → Prop)
    (rightLit : CS → (S → Bool) → (R → Bool) → Prop)
    (l : L → Bool) (r : R → Bool) :
    splitSat leftBase rightBase sOnly leftLit rightLit l r ↔
      ∃ key : SepKey S CS,
        leftRectangle leftBase sOnly leftLit key l ∧
        rightRectangle rightBase sOnly rightLit key r := by
  constructor
  · rintro ⟨s, hl, hr, hclauses⟩
    classical
    let choice : CS → Bool := fun c =>
      if sOnly c s then false else if leftLit c s l then false else true
    refine ⟨(s, choice), ?_, ?_⟩
    · constructor
      · exact hl
      · intro c hc
        change sOnly c s ∨ leftLit c s l
        by_cases hs : sOnly c s
        · exact Or.inl hs
        · have h := hclauses c
          rcases h with hs' | hlit | hrit
          · exact (hs hs').elim
          · exact Or.inr hlit
          · have hlit : leftLit c s l := by simpa [choice, hs] using hc
            exact Or.inr hlit
    · constructor
      · exact hr
      · intro c hc
        change sOnly c s ∨ rightLit c s r
        by_cases hs : sOnly c s
        · exact Or.inl hs
        · have h := hclauses c
          rcases h with hs' | hlit | hrit
          · exact (hs hs').elim
          · have hc' : choice c = true := hc
            simp [choice, hs, hlit] at hc'
          · exact Or.inr hrit
  · rintro ⟨⟨s, choice⟩, ⟨hl, hleft⟩, ⟨hr, hright⟩⟩
    refine ⟨s, hl, hr, ?_⟩
    intro c
    by_cases hs : sOnly c s
    · exact Or.inl hs
    · by_cases hc : choice c = false
      · have h := hleft c hc
        rcases h with hs' | hlit
        · exact (hs hs').elim
        · exact Or.inr (Or.inl hlit)
      · have ht : choice c = true := by
          cases h : choice c <;> simp_all
        have h := hright c ht
        rcases h with hs' | hrit
        · exact (hs hs').elim
        · exact Or.inr (Or.inr hrit)

theorem projected_cover {L R S CS X : Type*}
    (leftBase : (L → Bool) → (S → Bool) → Prop)
    (rightBase : (R → Bool) → (S → Bool) → Prop)
    (sOnly : CS → (S → Bool) → Prop)
    (leftLit : CS → (S → Bool) → (L → Bool) → Prop)
    (rightLit : CS → (S → Bool) → (R → Bool) → Prop)
    (leftObs : (L → Bool) → X) (rightObs : (R → Bool) → X) (x y : X) :
    projectedSplit leftBase rightBase sOnly leftLit rightLit leftObs rightObs x y ↔
      ∃ key, projectedLeft leftBase sOnly leftLit leftObs key x ∧
        projectedRight rightBase sOnly rightLit rightObs key y := by
  constructor
  · rintro ⟨l, r, hl, hr, hs⟩
    obtain ⟨key, hleft, hright⟩ :=
      (splitSat_rectangle_cover leftBase rightBase sOnly leftLit rightLit l r).mp hs
    exact ⟨key, ⟨l, hl, hleft⟩, ⟨r, hr, hright⟩⟩
  · rintro ⟨key, ⟨l, hl, hleft⟩, ⟨r, hr, hright⟩⟩
    refine ⟨l, r, hl, hr, ?_⟩
    exact (splitSat_rectangle_cover leftBase rightBase sOnly leftLit rightLit l r).mpr
      ⟨key, hleft, hright⟩

theorem projected_diagonal_card_bound {L R S CS X : Type*}
    [Fintype S] [Fintype CS] [Fintype X]
    (leftBase : (L → Bool) → (S → Bool) → Prop)
    (rightBase : (R → Bool) → (S → Bool) → Prop)
    (sOnly : CS → (S → Bool) → Prop)
    (leftLit : CS → (S → Bool) → (L → Bool) → Prop)
    (rightLit : CS → (S → Bool) → (R → Bool) → Prop)
    (leftObs : (L → Bool) → X) (rightObs : (R → Bool) → X)
    (heq : ∀ x y, projectedSplit leftBase rightBase sOnly leftLit rightLit leftObs rightObs x y ↔ x = y) :
    Fintype.card X ≤ 2 ^ (Fintype.card S + Fintype.card CS) := by
  classical
  letI : Fintype (SepKey S CS) := sepKeyFintype S CS
  let witness : X → SepKey S CS := fun x =>
    Classical.choose ((projected_cover leftBase rightBase sOnly leftLit rightLit leftObs rightObs x x).mp
      ((heq x x).mpr rfl))
  have valid : ∀ x, projectedLeft leftBase sOnly leftLit leftObs (witness x) x ∧
      projectedRight rightBase sOnly rightLit rightObs (witness x) x := by
    intro x
    exact Classical.choose_spec
      ((projected_cover leftBase rightBase sOnly leftLit rightLit leftObs rightObs x x).mp
        ((heq x x).mpr rfl))
  have hinj : Function.Injective witness := by
    intro x y hxy
    have hx := valid x
    have hy := valid y
    have hyr : projectedRight rightBase sOnly rightLit rightObs (witness x) y := by
      rw [hxy]
      exact hy.2
    apply (heq x y).mp
    exact (projected_cover leftBase rightBase sOnly leftLit rightLit leftObs rightObs x y).mpr
      ⟨witness x, hx.1, hyr⟩
  calc
    Fintype.card X ≤ Fintype.card (SepKey S CS) := Fintype.card_le_of_injective witness hinj
    _ = 2 ^ (Fintype.card S + Fintype.card CS) := sepKey_card S CS

end TreewidthEncoding

theorem solution {L R S CS X : Type*} [Fintype S] [Fintype CS] [Fintype X]
    (leftBase : (L → Bool) → (S → Bool) → Prop)
    (rightBase : (R → Bool) → (S → Bool) → Prop)
    (sOnly : CS → (S → Bool) → Prop)
    (leftLit : CS → (S → Bool) → (L → Bool) → Prop)
    (rightLit : CS → (S → Bool) → (R → Bool) → Prop)
    (leftObs : (L → Bool) → X) (rightObs : (R → Bool) → X) :
    TreewidthEncoding.SeparatorProjectionStatement leftBase rightBase sOnly leftLit rightLit leftObs rightObs := by
  constructor
  · exact TreewidthEncoding.projected_cover leftBase rightBase sOnly leftLit rightLit leftObs rightObs
  · exact TreewidthEncoding.projected_diagonal_card_bound leftBase rightBase sOnly leftLit rightLit leftObs rightObs

#print axioms solution
