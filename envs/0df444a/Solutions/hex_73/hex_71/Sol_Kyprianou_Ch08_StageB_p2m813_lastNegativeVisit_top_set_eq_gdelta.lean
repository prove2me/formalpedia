-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m813_lastNegativeVisit_top_set_eq_gdelta
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T07:47:07.691105+00:00
-- url     : https://prove2.me/submissions/5abf545b-dd51-4a9a-8ef7-f392fec00276

import Definitions.hex_2c.hex_fc.Def_Kyprianou_Ch08_BorelRestartLaw
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_5c.hex_10.Thm_Kyprianou_Ch08_StageB_p2m813_lastNegativeVisit_eq_top_iff

open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-! **The capstone: the platform's `G_delta` remark, made a theorem.**

The platform's own definition file writes, in prose:

```
{g | lastNegativeVisit g = ⊤} = ⋂ n, ⋃ {u | n < u} {g | g u < 0}  is a G_delta
```

Round 13 proves both halves of that display literally:

```
{g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () = ⊤}
    = ⋂ n : ℕ, ⋃ (u : {u : ℝ≥0 | n < u}), {g : ℝ≥0 → ℝ | g u.1 < 0}
```

and that this set is a `G_delta` (a countable intersection of open sets).

**Why the display is a genuine G_delta, and why the remark's own words were not enough.**  The
inner union runs over an *uncountable* index set, so the display is not a countable intersection of
open sets by inspection.  It is a `G_delta` for two reasons: each @{g | g u < 0}@ is open,
because `u ↦ g u` is continuous, so the inner union is open even though its index set is
uncountable; and the outer intersection is countable, indexed by `n : ℕ`.

**The proof of the equality.**  The path has no last negative visit exactly when it is strictly
negative at arbitrarily large times, which is the unbounded characterisation
`p2m813_lastNegativeVisit_eq_top_iff`; and the natural numbers are cofinal among the
non-negative reals, so "beyond every `n`" and "beyond every `c : ℝ≥0`" are the same condition.

**The proof of the G_delta property.**  Each inner union is open by `isOpen_iUnion` applied to
the open sets @{g | g u < 0}@, and `IsGδ.iInter_of_isOpen` turns the countable intersection of
those into a `G_delta`. -/

theorem solution :
    {g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () = ⊤} =
      ⋂ n : ℕ, ⋃ (u : {u : ℝ≥0 | n < u}), {g : ℝ≥0 → ℝ | g u.1 < 0} ∧
    IsGδ {g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () = ⊤} := by
  have heq : {g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () = ⊤} =
      ⋂ n : ℕ, ⋃ (u : {u : ℝ≥0 | n < u}), {g : ℝ≥0 → ℝ | g u.1 < 0} := by
    ext g
    constructor
    · intro hg
      refine Set.mem_iInter.mpr ?_
      intro n
      have hh := (p2m813_lastNegativeVisit_eq_top_iff g).mp hg
      obtain ⟨u, hu, hneg⟩ := hh (n : ℝ≥0)
      refine Set.mem_iUnion.mpr ⟨⟨u, hu⟩, ?_⟩
      exact Set.mem_ofPred_eq.mpr hneg
    · intro hg
      have hmem : ∀ n : ℕ, ∃ u : ℝ≥0, (n : ℝ≥0) < u ∧ g u < 0 := by
        intro n
        have hn := Set.mem_iInter.mp hg n
        obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hn
        exact ⟨u.1, u.2, Set.mem_ofPred_eq.mp hu⟩
      refine (p2m813_lastNegativeVisit_eq_top_iff g).mpr ?_
      intro c
      obtain ⟨n, hn⟩ := exists_nat_ge c
      obtain ⟨u, hu, hneg⟩ := hmem n
      exact ⟨u, lt_of_le_of_lt hn hu, hneg⟩
  constructor
  · exact heq
  · have hopen : ∀ n : ℕ, IsOpen (⋃ (u : {u : ℝ≥0 | n < u}), {g : ℝ≥0 → ℝ | g u.1 < 0}) := by
      intro n
      refine isOpen_iUnion ?_
      intro u
      have h3 : IsOpen {b | (fun g : ℝ≥0 → ℝ => g u.1) b < (fun _ : ℝ≥0 → ℝ => (0 : ℝ)) b} :=
        isOpen_lt (continuous_apply u.1) (continuous_const (y := (0 : ℝ)))
      exact h3
    have hgdelta : IsGδ (⋂ n : ℕ, ⋃ (u : {u : ℝ≥0 | n < u}), {g : ℝ≥0 → ℝ | g u.1 < 0}) :=
      IsGδ.iInter_of_isOpen
        (f := fun n : ℕ => ⋃ (u : {u : ℝ≥0 | n < u}), {g : ℝ≥0 → ℝ | g u.1 < 0}) hopen
    rw [heq]
    exact hgdelta
