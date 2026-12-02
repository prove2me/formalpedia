-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m812_last_negative_visit_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-02T03:41:53.418639+00:00
-- url     : https://prove2.me/submissions/38a6ebb0-aaad-4d07-a5a8-d2ea10aab6d8

import Definitions.hex_2c.hex_fc.Def_Kyprianou_Ch08_BorelRestartLaw
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-!
**The level-set characterisation of the platform's last exit.**

For a path `g : ℝ≥0 → ℝ` and a level `c ≥ 0`:

```
lastNegativeVisit (fun s (_ : Unit) => g s) () ≤ (c : WithTop ℝ≥0)  ⟺  ∀ u : ℝ≥0, c < u → 0 ≤ g u
```

**Why this is the right primitive.** The platform's `lastNegativeVisit` is the `sSup` of the
positive times at which the path is strictly negative, read on the **complete** lattice
`WithTop ℝ≥0`. So the statement is a statement about *complete* suprema, and the proof must use
the complete API: `le_csSup` for the forward direction (at the point `u`, with the bounded-above
witness `⊤`), and `WithTop.sSup_eq` — which needs `⊤ ∉ S` **and** a bounded-above preimage —
for the backward direction, with the empty case `sSup ∅ = 0` handled separately.

**Why it is published in its own right.** This was a *private* lemma inside round 11's Borel
theorem `p2m810_last_exit_functional_borel_measurable`. Round 12's theorem
`p2m812_last_exit_not_countably_determined` needs it, and a private lemma cannot be imported.
Publishing it turns one proof into two reusable theorems, and it is the statement any future
result about the last exit should cite: it says the last exit reads off the sign of the path
**one time at a time**.

**Three cases are covered.** The set of negative times may be empty (then `sSup ∅ = 0`), bounded
above (then `WithTop.sSup_eq`), or unbounded (then the supremum is `⊤`). The equivalence holds
in all three.
-/

theorem solution (g : ℝ≥0 → ℝ) (c : ℝ≥0) :
    lastNegativeVisit (fun s (_ : Unit) => g s) () ≤ (c : WithTop ℝ≥0) ↔
      ∀ u : ℝ≥0, c < u → 0 ≤ g u := by
  classical
  set S : Set (WithTop ℝ≥0) :=
    {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ g u < 0} with hSdef
  set A : Set ℝ≥0 := {u : ℝ≥0 | 0 < u ∧ g u < 0} with hAdef
  have hS : sSup S = lastNegativeVisit (fun s (_ : Unit) => g s) () := by rfl
  have hpre : ((fun a : ℝ≥0 => (a : WithTop ℝ≥0)) ⁻¹' S : Set ℝ≥0) = A := by
    ext u
    constructor
    · intro hu
      rw [mem_preimage] at hu
      obtain ⟨t, ht, hv2, hv3⟩ := hu
      have htu : t = u := WithTop.coe_injective hv2
      subst htu
      exact ⟨ht, hv3⟩
    · rintro ⟨ht, hv3⟩
      refine mem_preimage.mpr ?_
      rw [hSdef, Set.mem_ofPred_eq]
      exact ⟨u, ht, rfl, hv3⟩
  have hnotop : ⊤ ∉ S := by
    rintro ⟨u, hu0, hut, hneg⟩
    exact (WithTop.top_ne_coe (a := u)) hut.symm
  constructor
  · intro h u hu
    by_contra hcon
    have hneg : g u < 0 := lt_of_not_ge hcon
    have hu0 : (0 : ℝ≥0) < u := lt_of_le_of_lt bot_le hu
    have hmem : (u : WithTop ℝ≥0) ∈ S := by
      rw [hSdef, Set.mem_ofPred_eq]
      exact ⟨u, hu0, rfl, hneg⟩
    have hle : (u : WithTop ℝ≥0) ≤ sSup S :=
      le_csSup (⟨⊤, fun b _ => le_top⟩) hmem
    have hle' : (u : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0) := hle.trans h
    have huc : u ≤ c := WithTop.coe_le_coe.1 hle'
    exact absurd huc (not_le_of_gt hu)
  · intro h
    have hs : sSup S ≤ (c : WithTop ℝ≥0) := by
      have hup : ∀ b ∈ A, b ≤ c := by
        intro b hb
        rw [hAdef, Set.mem_ofPred_eq] at hb
        obtain ⟨hb0, hneg⟩ := hb
        have hnlt : ¬ (c < b) := fun hcb => absurd (h b hcb) (not_le_of_gt hneg)
        exact le_of_not_gt hnlt
      have hbdd : BddAbove ((fun a : ℝ≥0 => (a : WithTop ℝ≥0)) ⁻¹' S : Set ℝ≥0) := by
        rw [hpre]
        exact ⟨c, hup⟩
      have hEq : sSup S = ↑(sSup ((fun a : ℝ≥0 => (a : WithTop ℝ≥0)) ⁻¹' S) : ℝ≥0) :=
        WithTop.sSup_eq hnotop hbdd
      rw [hEq, hpre]
      by_cases hne : ((fun a : ℝ≥0 => (a : WithTop ℝ≥0)) ⁻¹' S : Set ℝ≥0) = ∅
      · have hAempty : A = ∅ := hpre.symm.trans hne
        rw [hAempty]
        have hz : sSup (∅ : Set ℝ≥0) = 0 := by simp
        rw [hz]
        exact WithTop.coe_le_coe.2 (bot_le : (0 : ℝ≥0) ≤ c)
      · have hneA : A.Nonempty := by
          rw [← hpre]
          exact Set.nonempty_iff_ne_empty.mpr hne
        have hcs : sSup A ≤ c :=
          csSup_le hneA (fun x hx => hup x (hpre.symm ▸ hx))
        exact WithTop.coe_le_coe.2 hcs
    rw [← hS]
    exact hs
