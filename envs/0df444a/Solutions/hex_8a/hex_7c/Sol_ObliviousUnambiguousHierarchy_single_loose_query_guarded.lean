-- Prove2me | solution 1 for ObliviousUnambiguousHierarchy.single_loose_query_guarded
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:41:19.599531+00:00
-- url     : https://prove2.me/submissions/ab4afc4a-272e-438a-8f96-9c2ca4b636fa

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem solution (Prob : PromiseProb) (q : BitStr → BitStr)
    (post : BitStr → Bool → Bool) (x : BitStr)
    (hInv : ∀ O1 O2, Consistent Prob O1 → Consistent Prob O2 → post x (O1 (q x)) = post x (O2 (q x)))
    (hMatters : post x false ≠ post x true) :
    InPromise Prob (q x) := by
  by_cases hin : InPromise Prob (q x)
  · exact hin
  · exfalso
    have hny : ¬Prob.yes (q x) := fun hy => hin (Or.inl hy)
    have hnn : ¬Prob.no (q x) := fun hn => hin (Or.inr hn)
    -- Construct two consistent extensions O_false and O_true disagreeing ONLY at q x!
    let O_false : BitStr → Bool := fun z =>
      if z = q x then false else @ite Bool (Prob.yes z) (Classical.propDecidable _) true false
    let O_true : BitStr → Bool := fun z =>
      if z = q x then true else @ite Bool (Prob.yes z) (Classical.propDecidable _) true false
    have hCf : Consistent Prob O_false := by
      constructor
      · intro z hz
        have hne : z ≠ q x := fun heq => hny (heq ▸ hz)
        simp [O_false, hne, hz]
      · intro z hz
        have hne : z ≠ q x := fun heq => hnn (heq ▸ hz)
        have hnyz : ¬Prob.yes z := fun hy => Prob.disjoint z ⟨hy, hz⟩
        simp [O_false, hne, hnyz]
    have hCt : Consistent Prob O_true := by
      constructor
      · intro z hz
        have hne : z ≠ q x := fun heq => hny (heq ▸ hz)
        simp [O_true, hne, hz]
      · intro z hz
        have hne : z ≠ q x := fun heq => hnn (heq ▸ hz)
        have hnyz : ¬Prob.yes z := fun hy => Prob.disjoint z ⟨hy, hz⟩
        simp [O_true, hne, hnyz]
    have heq := hInv O_false O_true hCf hCt
    simp [O_false, O_true] at heq
    exact hMatters heq
