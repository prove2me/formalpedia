-- Prove2me | solution 1 for P06_ThreeSignatureGraphColoring
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T08:37:32.425142+00:00
-- url     : https://prove2.me/submissions/e22da5e2-5e38-47cd-b86d-de0fa8e9a05c

import Definitions.hex_ac.hex_3a.Def_P06_ThreeColorSignatureEncoding

namespace ThreeColorEncoding

theorem encodedFormula_iff_threeColoring {V : Type*}
    (adj : V → V → Prop) :
    EncodedFormulaSat adj ↔ ∃ color : V → Fin 3, ProperColoring adj color := by
  constructor
  · rintro ⟨x, hcore, hwide⟩
    classical
    let color : V → Fin 3 := fun v => Classical.choose (hwide v)
    have hchosen : ∀ v, x v (color v) = true :=
      fun v => Classical.choose_spec (hwide v)
    refine ⟨color, ?_⟩
    intro v w hadj heq
    exact hcore (c := color v) hadj
      ⟨hchosen v, by simpa [heq] using hchosen w⟩
  · rintro ⟨color, hproper⟩
    let x : V → Fin 3 → Bool := fun v c => if c = color v then true else false
    refine ⟨x, ?_, ?_⟩
    · intro v w c hadj hboth
      have hv : c = color v := by
        by_contra hne
        simp [x, hne] at hboth
      have hw : c = color w := by
        by_contra hne
        simp [x, hne] at hboth
      exact hproper hadj (hv.symm.trans hw)
    · intro v
      exact ⟨color v, by simp [x]⟩

theorem conflictSignature_iff_notCompatible {V : Type*} [DecidableEq V]
    (adj : V → V → Prop)
    (hsymm : ∀ ⦃v w⦄, adj v w → adj w v)
    (hirr : ∀ v, ¬ adj v v)
    (v w : V) (c d : Fin 3) :
    ConflictSignature adj v c w d ↔
      ¬ PositivePositionsCompatible adj v w c d := by
  constructor
  · rintro ⟨hvw, hcd⟩ ⟨x, hcore, hvc, hwd⟩
    have hwd' : x w c = true := by simpa [hcd] using hwd
    exact hcore hvw ⟨hvc, hwd'⟩
  · intro hnot
    by_contra hsig
    have hnd : ¬ (adj v w ∧ c = d) := hsig
    let x : V → Fin 3 → Bool := fun a e =>
      if (a = v ∧ e = c) ∨ (a = w ∧ e = d) then true else false
    have hcore : NegativeCoreSat adj x := by
      intro a b e hab hboth
      have ha : (a = v ∧ e = c) ∨ (a = w ∧ e = d) := by
        simpa [x] using hboth.1
      have hb : (b = v ∧ e = c) ∨ (b = w ∧ e = d) := by
        simpa [x] using hboth.2
      rcases ha with ⟨hav, hec⟩ | ⟨haw, hed⟩ <;>
        rcases hb with ⟨hbv, hec'⟩ | ⟨hbw, hed'⟩
      · have hab' : adj v v := by simpa [hav, hbv] using hab
        exact hirr v hab'
      · have hcd : c = d := hec.symm.trans hed'
        exact hnd ⟨by simpa [hav, hbw] using hab, hcd⟩
      · have hdc : d = c := hed.symm.trans hec'
        exact hnd ⟨hsymm (by simpa [haw, hbv] using hab), hdc.symm⟩
      · have hab' : adj w w := by simpa [haw, hbw] using hab
        exact hirr w hab'
    apply hnot
    exact ⟨x, hcore, by simp [x], by simp [x]⟩

theorem positiveLiteral_individuallyPossible {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) (hirr : ∀ v, ¬ adj v v)
    (v : V) (c : Fin 3) :
    ∃ x : V → Fin 3 → Bool,
      NegativeCoreSat adj x ∧ x v c = true := by
  let x : V → Fin 3 → Bool := fun w d =>
    if w = v ∧ d = c then true else false
  refine ⟨x, ?_, ?_⟩
  · intro a b d hadj hboth
    have ha : a = v ∧ d = c := by
      by_contra h
      simp [x, h] at hboth
    have hb : b = v ∧ d = c := by
      by_contra h
      simp [x, h] at hboth
    have hadj' : adj v v := by simpa [ha.1, hb.1] using hadj
    exact hirr v hadj'
  · simp [x]

theorem conflictSignatures_distinct {V : Type*}
    (adj : V → V → Prop) (v : V) (hneighbor : ∃ w, adj v w) :
    Function.Injective (ConflictSignature adj v) := by
  intro c d heq
  by_contra hcd
  obtain ⟨w, hw⟩ := hneighbor
  have hleft : ConflictSignature adj v c w c := ⟨hw, rfl⟩
  have hright : ConflictSignature adj v d w c := by
    rw [← heq]
    exact hleft
  exact hcd hright.2.symm

end ThreeColorEncoding

theorem solution {V : Type*} [DecidableEq V] (adj : V → V → Prop)
    (hsymm : ∀ ⦃v w⦄, adj v w → adj w v) (hirr : ∀ v, ¬ adj v v) :
    (ThreeColorEncoding.EncodedFormulaSat adj ↔
      ∃ color : V → Fin 3, ThreeColorEncoding.ProperColoring adj color) ∧
    (∀ v w c d, ThreeColorEncoding.ConflictSignature adj v c w d ↔
      ¬ ThreeColorEncoding.PositivePositionsCompatible adj v w c d) ∧
    (∀ v c, ∃ x, ThreeColorEncoding.NegativeCoreSat adj x ∧ x v c = true) ∧
    (∀ v, (∃ w, adj v w) →
      Function.Injective (ThreeColorEncoding.ConflictSignature adj v)) := by
  refine ⟨ThreeColorEncoding.encodedFormula_iff_threeColoring adj, ?_, ?_, ?_⟩
  · exact ThreeColorEncoding.conflictSignature_iff_notCompatible adj hsymm hirr
  · exact ThreeColorEncoding.positiveLiteral_individuallyPossible adj hirr
  · exact ThreeColorEncoding.conflictSignatures_distinct adj

#print axioms solution
