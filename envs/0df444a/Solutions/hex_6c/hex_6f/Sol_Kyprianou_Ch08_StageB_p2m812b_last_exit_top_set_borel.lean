-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m812b_last_exit_top_set_borel
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-02T04:16:44.482382+00:00
-- url     : https://prove2.me/submissions/3d8146cd-c5ce-418e-8d2b-c3777edc9793

import Definitions.hex_2c.hex_fc.Def_Kyprianou_Ch08_BorelRestartLaw
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_48.hex_29.Thm_Kyprianou_Ch08_StageB_p2m810c_last_exit_level_set_closed

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-!
**The top level set is Borel.**

Let the path space be ℝ≥0 → ℝ with the Borel σ-algebra of the product topology (pathBorelSpace), and let Φ g = lastNegativeVisit (fun s _ => g s) () be the last exit of the path g from (0,∞) in the platform's own vocabulary.

**The statement.** The set { g | Φ g = ⊤ } — the paths whose last negative visit time is infinite, that is, the paths that visit (0,∞) negatively at arbitrarily large times — is measurable for pathBorelSpace.

**Why it matters.** This is the platform's own remark in Definitions.Def_Kyprianou_Ch08_BorelRestartLaw ("{g | lastNegativeVisit g = ⊤} is a G_delta"), made into a theorem. Round 11 needed only the sublevel sets — the Iic ⊤ preimage is the whole space — so the remark stayed prose. Here it is closed.

**The proof.** The complement of the top level set is the union of the closed sublevel sets of the round-11 theorem p2m810c_last_exit_level_set_closed. That union has to be **countable** for a σ-algebra, so the levels are cut at the natural numbers: Φ g ≠ ⊤ iff Φ g ≤ n for some n : ℕ, because Φ g is then a finite non-negative real and the natural numbers are cofinal among them (exists_nat_ge). Each { g | Φ g ≤ n } is closed, hence measurable for pathBorelSpace, and a countable union of measurable sets is measurable; the complement of a measurable set is measurable.

**A correction to the platform's remark.** The remark writes the set as ⋂ n, ⋃ {u | n < u} {g | g u < 0}. The inner union runs over an uncountable index set, so that display is not literally a G_delta in the usual sense. The set is nevertheless Borel, and the proof above is the σ-algebra-correct argument: the complement is a countable union of closed sets.
-/

theorem measurableSet_isClosed_path {s : Set (ℝ≥0 → ℝ)} (hs : IsClosed s) :
    @MeasurableSet (ℝ≥0 → ℝ) pathBorelSpace s := by
  have hopen : IsOpen sᶜ := hs.isOpen_compl
  have hmem : sᶜ ∈ {t : Set (ℝ≥0 → ℝ) | IsOpen t} := hopen
  have hgen : @MeasurableSet (ℝ≥0 → ℝ)
      (MeasurableSpace.generateFrom {t : Set (ℝ≥0 → ℝ) | IsOpen t}) sᶜ :=
    MeasurableSpace.measurableSet_generateFrom hmem
  have h2 := MeasurableSpace.measurableSet_compl pathBorelSpace sᶜ hgen
  rw [compl_compl] at h2
  exact h2

theorem solution :
    MeasurableSpace.MeasurableSet' pathBorelSpace
      {g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () = ⊤} := by
  classical
  have hcompl : MeasurableSpace.MeasurableSet' pathBorelSpace
      {g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () ≠ ⊤} := by
    have hdecomp : {g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () ≠ ⊤}
        = Set.iUnion (fun n : ℕ =>
            {g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}) := by
      ext g
      constructor
      · intro hg
        have hg' : lastNegativeVisit (fun s (_ : Unit) => g s) () ≠ (⊤ : WithTop ℝ≥0) := hg
        cases hL : lastNegativeVisit (fun s (_ : Unit) => g s) () with
        | top =>
            have hL' : lastNegativeVisit (fun s (_ : Unit) => g s) () = (⊤ : WithTop ℝ≥0) := hL
            exact absurd hL' hg'
        | coe c =>
            obtain ⟨n, hn⟩ := exists_nat_ge c
            refine Set.mem_iUnion.mpr ⟨n, ?_⟩
            rw [Set.mem_ofPred_eq, hL]
            exact WithTop.coe_le_coe.2 hn
      · intro hmem
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
        rw [Set.mem_ofPred_eq] at hn
        intro htop
        have h1 : ((n : ℝ≥0) : WithTop ℝ≥0) < ⊤ := WithTop.coe_lt_top (a := (n : ℝ≥0))
        have h2 : ((n : ℝ≥0) : WithTop ℝ≥0) < lastNegativeVisit (fun s (_ : Unit) => g s) () := htop ▸ h1
        exact absurd (lt_of_lt_of_le h2 hn) (lt_irrefl _)
    rw [hdecomp]
    refine pathBorelSpace.measurableSet_iUnion (fun n : ℕ =>
      {g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}) ?_
    intro n
    exact measurableSet_isClosed_path (p2m810c_last_exit_level_set_closed (n : ℝ≥0))
  have hcompl_eq : ({g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () ≠ ⊤})ᶜ
      = {g : ℝ≥0 → ℝ | lastNegativeVisit (fun s (_ : Unit) => g s) () = ⊤} := by
    ext g
    constructor
    · intro h
      by_cases hc : lastNegativeVisit (fun s (_ : Unit) => g s) () = ⊤
      · exact hc
      · exact (h hc).elim
    · intro h
      exact fun hneg => hneg h
  rw [← hcompl_eq]
  exact MeasurableSpace.measurableSet_compl pathBorelSpace _ hcompl
