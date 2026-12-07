-- Prove2me | solution 1 for UniformSubpower.Supplied.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T14:08:17.316403+00:00
-- url     : https://prove2.me/submissions/5330b1a7-c4fc-43ee-98b1-b33c28ad41a9

import Mathlib
import Definitions.hex_c8.hex_89.Def_UniformSubpower_Supplied_LatticeOracle

set_option autoImplicit false

namespace UniformSubpower.Supplied

section
variable {Q : Type*} [Lattice Q] [BoundedOrder Q] [Fintype Q]

theorem us42_exists_supIrred {x y : Q} (h : ¬ x ≤ y) : ∃ g, SupIrred g ∧ g ≤ x ∧ ¬ g ≤ y := by
  obtain ⟨s, hs, hirr⟩ := exists_supIrred_decomposition x
  by_contra hno
  push Not at hno
  apply h
  rw [← hs]
  exact Finset.sup_le fun b hb => hno b (hirr hb) (by rw [← hs]; exact Finset.le_sup (f := id) hb)

theorem us42_exists_infIrred {x y : Q} (h : ¬ x ≤ y) : ∃ m, InfIrred m ∧ y ≤ m ∧ ¬ x ≤ m := by
  obtain ⟨s, hs, hirr⟩ := exists_infIrred_decomposition y
  by_contra hno
  push Not at hno
  apply h
  rw [← hs]
  exact Finset.le_inf fun b hb => hno b (hirr hb) (by rw [← hs]; exact Finset.inf_le (f := id) hb)

end

end UniformSubpower.Supplied

open UniformSubpower.Supplied in
/-- Lemma 4.2 (Gkantzounis, p. 14): a local semimodularity test. `J(Q)` is `SupIrred`
(nonzero join-irreducibles), `M(Q)` is `InfIrred` (proper meet-irreducibles), `g∗` is
`lowerStar g`; upper semimodularity is Mathlib's `IsUpperModularLattice`
(`a ⊓ b ⋖ a → b ⋖ a ⊔ b`). -/
theorem solution {Q : Type*} [Lattice Q] [BoundedOrder Q] [Fintype Q]
    (h4 : ∀ g h a b : Q, SupIrred g → SupIrred h → InfIrred a → InfIrred b →
      ¬ g ≤ a → ¬ g ≤ b → lowerStar g ≤ a → lowerStar g ≤ b → h ≤ a → ¬ h ≤ b →
      ∃ p : Q, InfIrred p ∧ g ≤ p ∧ ¬ h ≤ p ∧ a ⊓ b ≤ p) :
    IsUpperModularLattice Q := by
  classical
  constructor
  intro a b hab
  have hnab : ¬ a ≤ b := fun h => hab.lt.ne (inf_eq_left.2 h)
  -- a minimal join-irreducible below `a` and not below `b`
  let C : Finset Q := Finset.univ.filter (fun g => SupIrred g ∧ g ≤ a ∧ ¬ g ≤ b)
  obtain ⟨g0, hg0a, hg0b, hg0c⟩ := us42_exists_supIrred hnab
  have hCne : C.Nonempty := by
    refine ⟨g0, ?_⟩
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hg0a, hg0b, hg0c⟩
  obtain ⟨g, hgC, hgmin⟩ := C.exists_minimal hCne
  simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hgC
  obtain ⟨hgirr, hga, hgb⟩ := hgC
  have hstar : lowerStar g ≤ b := by
    unfold lowerStar
    refine Finset.sup_le fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hib
    have hiC : i ∈ C := by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hi.1, hi.2.le.trans hga, hib⟩
    exact absurd (hgmin hiC hi.2.le) (not_le_of_gt hi.2)
  have hsup : a ⊔ b = g ⊔ b := by
    apply le_antisymm
    · apply sup_le _ le_sup_right
      have h1 : a ⊓ b ≤ (a ⊓ b) ⊔ g := le_sup_left
      have h2 : (a ⊓ b) ⊔ g ≤ a := sup_le inf_le_left hga
      have h3 : (a ⊓ b) ⊔ g ≠ a ⊓ b := by
        intro h; apply hgb; exact le_sup_right.trans h.le |>.trans inf_le_right
      have h4' : (a ⊓ b) ⊔ g = a := by
        rcases hab.eq_or_eq h1 h2 with h | h
        · exact absurd h h3
        · exact h
      rw [← h4']
      exact sup_le (inf_le_right.trans le_sup_right) le_sup_left
    · exact sup_le (hga.trans le_sup_left) le_sup_right
  refine ⟨lt_of_le_of_ne le_sup_right (fun h => hnab (h ▸ le_sup_left)), ?_⟩
  intro c hbc hc
  rw [hsup] at hc
  have hgc : ¬ g ≤ c := fun h => lt_irrefl c (lt_of_lt_of_le hc (sup_le h hbc.le))
  obtain ⟨h, hhirr, hhc, hhb⟩ := us42_exists_supIrred (not_le_of_gt hbc)
  obtain ⟨m1, hm1, hcm1, hgm1⟩ := us42_exists_infIrred hgc
  obtain ⟨m2, hm2, hbm2, hhm2⟩ := us42_exists_infIrred hhb
  have hgm2 : ¬ g ≤ m2 := by
    intro hg
    exact hhm2 (hhc.trans (hc.le.trans (sup_le hg hbm2)))
  obtain ⟨p, -, hgp, hhp, hmp⟩ := h4 g h m1 m2 hgirr hhirr hm1 hm2 hgm1 hgm2
    (hstar.trans (hbc.le.trans hcm1)) (hstar.trans hbm2) (hhc.trans hcm1) hhm2
  have hbp : b ≤ p := (le_inf (hbc.le.trans hcm1) hbm2).trans hmp
  exact hhp (hhc.trans (hc.le.trans (sup_le hgp hbp)))

#print axioms solution
