-- Prove2me | solution 1 for P06_ExplicitThreeSignatureGraphEncoding
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T19:25:34.163156+00:00
-- url     : https://prove2.me/submissions/7a6c2ac0-ff76-40b8-96d3-8a8e217b6bb7

import Definitions.hex_d8.hex_9e.Def_P06_ExplicitThreeSignatureModel
import Theorems.hex_b8.hex_34.Thm_P06_ThreeSignatureGraphColoring

noncomputable section
open scoped Classical

namespace ExplicitThreeSignature
theorem adj_symmetric {n : ℕ} (edges : List (Edge n)) :
    ∀ ⦃v w⦄, adj edges v w → adj edges w v := by
  intro v w h
  exact h.symm

theorem adj_irreflexive {n : ℕ} (edges : List (Edge n))
    (hloop : ∀ e ∈ edges, e.1 ≠ e.2) : ∀ v, ¬ adj edges v v := by
  intro v h
  rcases h with h | h <;> exact hloop (v,v) h rfl

theorem core_size {n : ℕ} (edges : List (Edge n)) :
    (core edges).length = 3 * edges.length := by
  simp [core, List.length_flatMap, Nat.mul_comm]

theorem wide_size {n : ℕ} (v : Vertex n) : (wide v).length = 3 := by
  simp [wide]

theorem core_sat_iff {n : ℕ} (edges : List (Edge n)) (x : Var n → Bool) :
    TwoSignatureReduction.BinaryCoreSat (core edges) x ↔
      ThreeColorEncoding.NegativeCoreSat (adj edges) (fun v c => x (v,c)) := by
  constructor
  · intro hc v w c he hboth
    have hh : (negClause (v,w) c) ∈ core edges ∨ (negClause (w,v) c) ∈ core edges := by
      rcases he with he | he
      · left
        apply List.mem_flatMap.mpr
        exact ⟨(v,w), he, List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩
      · right
        apply List.mem_flatMap.mpr
        exact ⟨(w,v), he, List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩
    rcases hh with hm | hm
    · have h := hc (negClause (v,w) c) hm
      simp [negClause, TwoSignatureReduction.literalValue, hboth.1, hboth.2] at h
    · have h := hc (negClause (w,v) c) hm
      simp [negClause, TwoSignatureReduction.literalValue, hboth.1, hboth.2] at h
  · intro hc clause hmem
    rcases List.mem_flatMap.mp hmem with ⟨⟨v,w⟩, he, hm⟩
    rcases List.mem_map.mp hm with ⟨c, _, rfl⟩
    have h := hc (v := v) (w := w) (c := c) (Or.inl he)
    cases hv : x (v,c) <;> cases hw : x (w,c) <;>
      simp [negClause, TwoSignatureReduction.literalValue, hv, hw] at h ⊢

theorem wide_sat_iff {n : ℕ} (x : Var n → Bool) :
    (∀ v, ∃ p, p ∈ wide v ∧ TwoSignatureReduction.literalValue x p = true) ↔
      ThreeColorEncoding.ThreeLiteralSat (fun v c => x (v,c)) := by
  constructor
  · intro hs v
    obtain ⟨p, hp, hpval⟩ := hs v
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨c, by simpa [pos, TwoSignatureReduction.literalValue] using hpval⟩
  · intro hs v
    obtain ⟨c, hc⟩ := hs v
    exact ⟨pos v c, List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩,
      by simpa [pos, TwoSignatureReduction.literalValue] using hc⟩

theorem formula_sat_iff_coloring {n : ℕ} (edges : List (Edge n))
    (hloop : ∀ e ∈ edges, e.1 ≠ e.2) :
    TwoSignatureReduction.WideFormulaSat (core edges) wide ↔
      ∃ color : Vertex n → Color, ThreeColorEncoding.ProperColoring (adj edges) color := by
  have graph := P06_ThreeSignatureGraphColoring (adj edges)
    (adj_symmetric edges) (adj_irreflexive edges hloop)
  rw [← graph.1]
  unfold TwoSignatureReduction.WideFormulaSat ThreeColorEncoding.EncodedFormulaSat
  constructor
  · rintro ⟨x, hx, hw⟩
    exact ⟨fun v c => x (v,c), (core_sat_iff edges x).1 hx, (wide_sat_iff x).1 hw⟩
  · rintro ⟨x, hx, hw⟩
    let a : Var n → Bool := fun p => x p.1 p.2
    exact ⟨a, (core_sat_iff edges a).2 hx, (wide_sat_iff a).2 hw⟩

theorem core_satisfiable {n : ℕ} (edges : List (Edge n)) :
    ∃ x : Var n → Bool, TwoSignatureReduction.BinaryCoreSat (core edges) x := by
  refine ⟨fun _ => false, (core_sat_iff edges _).2 ?_⟩
  intro v w c _ hboth
  simp at hboth

theorem positive_compatible_iff {n : ℕ} (edges : List (Edge n))
    (v w : Vertex n) (c d : Color) :
    TwoSignatureReduction.CoreCompatible (core edges) (pos v c) (pos w d) ↔
      ThreeColorEncoding.PositivePositionsCompatible (adj edges) v w c d := by
  constructor
  · rintro ⟨x, hc, hv, hw⟩
    refine ⟨fun v c => x (v,c), (core_sat_iff edges x).1 hc, ?_, ?_⟩
    · simpa [pos, TwoSignatureReduction.literalValue] using hv
    · simpa [pos, TwoSignatureReduction.literalValue] using hw
  · rintro ⟨x, hc, hv, hw⟩
    let a : Var n → Bool := fun p => x p.1 p.2
    refine ⟨a, (core_sat_iff edges a).2 hc, ?_, ?_⟩
    · simpa [pos, TwoSignatureReduction.literalValue, a] using hv
    · simpa [pos, TwoSignatureReduction.literalValue, a] using hw

theorem positive_unary_possible {n : ℕ} (edges : List (Edge n))
    (hloop : ∀ e ∈ edges, e.1 ≠ e.2) (v : Vertex n) (c : Color) :
    TwoSignatureReduction.CoreUnaryPossible (core edges) (pos v c) := by
  have graph := P06_ThreeSignatureGraphColoring (adj edges)
    (adj_symmetric edges) (adj_irreflexive edges hloop)
  obtain ⟨x, hx, hv⟩ := graph.2.2.1 v c
  let a : Var n → Bool := fun p => x p.1 p.2
  exact ⟨a, (core_sat_iff edges a).2 hx,
    by simpa [pos, TwoSignatureReduction.literalValue, a] using hv⟩

theorem signature_at_positive_position {n : ℕ} (edges : List (Edge n))
    (hloop : ∀ e ∈ edges, e.1 ≠ e.2) (v w : Vertex n) (c d : Color) :
    TwoSignatureReduction.PositionSignature (core edges) wide v (pos v c)
      (some (w, pos w d)) ↔ adj edges v w ∧ c = d := by
  have graph := P06_ThreeSignatureGraphColoring (adj edges)
    (adj_symmetric edges) (adj_irreflexive edges hloop)
  constructor
  · rintro ⟨_, _, hnot⟩
    apply (graph.2.1 v w c d).2
    intro hp
    exact hnot ((positive_compatible_iff edges v w c d).2 hp)
  · rintro ⟨hadj, hcd⟩
    have hne : w ≠ v := by
      intro h
      subst w
      exact (adj_irreflexive edges hloop v) hadj
    refine ⟨hne, List.mem_map.mpr ⟨d, List.mem_finRange d, rfl⟩, ?_⟩
    intro hp
    exact (graph.2.1 v w c d).1 ⟨hadj, hcd⟩
      ((positive_compatible_iff edges v w c d).1 hp)

theorem signatures_at_vertex_distinct {n : ℕ} (edges : List (Edge n))
    (hloop : ∀ e ∈ edges, e.1 ≠ e.2)
    (v : Vertex n) (hneighbor : ∃ w, adj edges v w) :
    Function.Injective
      (fun c : Color => TwoSignatureReduction.PositionSignature (core edges) wide v (pos v c)) := by
  intro c d heq
  change TwoSignatureReduction.PositionSignature (core edges) wide v (pos v c) =
    TwoSignatureReduction.PositionSignature (core edges) wide v (pos v d) at heq
  obtain ⟨w, hw⟩ := hneighbor
  have hc := (signature_at_positive_position edges hloop v w c c).2 ⟨hw, rfl⟩
  have hd : TwoSignatureReduction.PositionSignature (core edges) wide v (pos v d)
      (some (w, pos w c)) := by
    rw [← heq]
    exact hc
  exact (signature_at_positive_position edges hloop v w d c).1 hd |>.2.symm

theorem isolated_signatures_equal {n : ℕ} (edges : List (Edge n))
    (hloop : ∀ e ∈ edges, e.1 ≠ e.2)
    (v : Vertex n) (hisolated : ¬ ∃ w, adj edges v w) (c d : Color) :
    TwoSignatureReduction.PositionSignature (core edges) wide v (pos v c) =
      TwoSignatureReduction.PositionSignature (core edges) wide v (pos v d) := by
  funext q
  apply propext
  cases q with
  | none =>
      change ¬ TwoSignatureReduction.CoreUnaryPossible (core edges) (pos v c) ↔
        ¬ TwoSignatureReduction.CoreUnaryPossible (core edges) (pos v d)
      exact iff_of_false
        (fun h => h (positive_unary_possible edges hloop v c))
        (fun h => h (positive_unary_possible edges hloop v d))
  | some q =>
      rcases q with ⟨w,p⟩
      constructor
      · intro hs
        obtain ⟨hneq, hp, hbad⟩ := hs
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
        have ha := (signature_at_positive_position edges hloop v w c e).1 ⟨hneq, hp, hbad⟩
        exact (hisolated ⟨w, ha.1⟩).elim
      · intro hs
        obtain ⟨hneq, hp, hbad⟩ := hs
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
        have ha := (signature_at_positive_position edges hloop v w d e).1 ⟨hneq, hp, hbad⟩
        exact (hisolated ⟨w, ha.1⟩).elim

end ExplicitThreeSignature

theorem solution : ExplicitThreeSignature.Statement := by
  intro n edges hloop
  exact ⟨ExplicitThreeSignature.core_size edges,
    ExplicitThreeSignature.wide_size,
    ExplicitThreeSignature.core_satisfiable edges,
    ExplicitThreeSignature.formula_sat_iff_coloring edges hloop,
    ExplicitThreeSignature.positive_unary_possible edges hloop,
    ExplicitThreeSignature.signature_at_positive_position edges hloop,
    ExplicitThreeSignature.signatures_at_vertex_distinct edges hloop,
    ExplicitThreeSignature.isolated_signatures_equal edges hloop⟩

#print axioms solution
