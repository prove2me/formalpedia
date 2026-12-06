-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_5_5_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:54:32.544852+00:00
-- url     : https://prove2.me/submissions/647186bc-7aa5-4ee0-89b3-0299aba677d0

import Definitions.hex_87.hex_04.Def_RamanujanLostNotebook_PartI_ch05_ch05AltDenom
import Definitions.hex_48.hex_c9.Def_RamanujanLostNotebook_PartI_ch05_ch05Continuants
import Definitions.hex_9f.hex_ac.Def_RamanujanLostNotebook_PartI_ch05_ch05P
import Definitions.hex_d4.hex_91.Def_RamanujanLostNotebook_PartI_ch05_ch05Q
import Definitions.hex_e9.hex_23.Def_RamanujanLostNotebook_PartI_ch05_ch05UnitPairNumer
import Definitions.hex_5d.hex_59.Def_RNotes_PartI_Chapter05_Entry_5_5_3
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_5_5_3`

Title: Odd contraction of the unit-paired fraction.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.5.3, p. 142, eq. (5.5.6).
Follows from: `RNotes.PartI.Chapter05.Entry_5_5_3.entry_5_5_3` (odd-part identity), value form `RNotes.PartI.Chapter05.Entry_5_5_3.entry_5_5_3_value`; no statement def (Chapter05 Statements.lean holds only a source-locator list).
Difference: ch05UnitPairNumer = rnote `Entry_5_5_3.bL`, ch05AltDenom a = `Entry_5_5_3.dL a` (same bodies); the right side has numerators 1 and denominators a in both.
Difference: the side written as 1 + K(...) is ch05P 1 / ch05Q 1 in the node, while rnote writes its numerator as cfQ + cfP and its denominator as cfQ; ch05P 1 = cfQ + cfP follows by linearity of the recurrence in the initial pair (unchecked in Lean).
Difference: continued fractions use the platform ch05P b0 a b / ch05Q b0 a b (continuant pairs with P_(-1)=1, P_0=b0, Q_(-1)=0, Q_0=1) vs rnote `RNotes.PartI.Chapter05.ContinuedFractionDefs.cfP`/`cfQ` (and `P`/`Q` = cfP/cfQ with denominators 1); same recurrence, so ch05P 0 = cfP and ch05Q b0 = cfQ by induction (unchecked in Lean).
Difference: extra conjunct (equivalence of limits of the two approximant sequences when the contracted denominators are eventually nonzero); not in rnote, follows from eventual equality of approximants (value theorem plus Filter.tendsto_congr').
Difference: rnote is stated over any commutative ring (field for the value form); the node is over ℂ.
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter05.ContinuedFractionDefs

/-- The two continuant implementations have the same state, after adding the
initial integer part to the numerator. -/
private lemma entry553_state_bridge (c : ℂ) (b d : ℕ → ℂ) (n : ℕ) :
    ch05Continuants c b d n =
      (((gpq b d n).1 + c * (gpq b d n).2,
        (gpq b d (n + 1)).1 + c * (gpq b d (n + 1)).2),
       ((gpq b d n).2, (gpq b d (n + 1)).2)) := by
  induction n with
  | zero =>
      simp [ch05Continuants, gpq]
  | succ n ih =>
      have hstep : gpq b d (n + 2) =
          d (n + 1) • gpq b d (n + 1) + b (n + 1) • gpq b d n := rfl
      rw [ch05Continuants, ih]
      apply Prod.ext <;> apply Prod.ext
      · rfl
      · change
          d (n + 1) * ((gpq b d (n + 1)).1 + c * (gpq b d (n + 1)).2) +
            b (n + 1) * ((gpq b d n).1 + c * (gpq b d n).2) =
          (gpq b d (n + 2)).1 + c * (gpq b d (n + 2)).2
        simp only [hstep, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul] <;> ring
      · rfl
      · change
          d (n + 1) * (gpq b d (n + 1)).2 +
            b (n + 1) * (gpq b d n).2 = (gpq b d (n + 2)).2
        simp only [hstep, Prod.snd_add, Prod.smul_snd, smul_eq_mul]

private lemma entry553_pq_bridge (c : ℂ) (b d : ℕ → ℂ) (n : ℕ) :
    ch05P c b d n = cfP b d n + c * cfQ b d n ∧
      ch05Q c b d n = cfQ b d n := by
  have h := entry553_state_bridge c b d n
  constructor
  · exact congrArg (fun t : (ℂ × ℂ) × (ℂ × ℂ) => t.1.2) h
  · exact congrArg (fun t : (ℂ × ℂ) × (ℂ × ℂ) => t.2.2) h

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter05.ContinuedFractionDefs
theorem solution (a : ℕ → ℂ)  :
    (∀ k : ℕ,
      ch05P 0 (ch05UnitPairNumer) (ch05AltDenom a) (2 * k + 1) = ch05P 1 ((fun _ => 1)) (a) k ∧
      ch05Q 0 (ch05UnitPairNumer) (ch05AltDenom a) (2 * k + 1) = ch05Q 1 ((fun _ => 1)) (a) k ∧
      (ch05Q 1 ((fun _ => 1)) (a) k ≠ 0 →
        ch05P 0 (ch05UnitPairNumer) (ch05AltDenom a) (2 * k + 1) / ch05Q 0 (ch05UnitPairNumer) (ch05AltDenom a) (2 * k + 1) =
          ch05P 1 ((fun _ => 1)) (a) k / ch05Q 1 ((fun _ => 1)) (a) k)) ∧
    ((∀ᶠ k : ℕ in atTop, ch05Q 1 ((fun _ => 1)) (a) k ≠ 0) → ∀ z : ℂ,
      Tendsto (fun k : ℕ => ch05P 0 (ch05UnitPairNumer) (ch05AltDenom a) (2 * k + 1) /
        ch05Q 0 (ch05UnitPairNumer) (ch05AltDenom a) (2 * k + 1)) atTop (𝓝 z) ↔
      Tendsto (fun k : ℕ => ch05P 1 ((fun _ => 1)) (a) k /
        ch05Q 1 ((fun _ => 1)) (a) k) atTop (𝓝 z)) := by
  have hpq (k : ℕ) :
      ch05P 0 ch05UnitPairNumer (ch05AltDenom a) (2 * k + 1) =
          ch05P 1 (fun _ => 1) a k ∧
        ch05Q 0 ch05UnitPairNumer (ch05AltDenom a) (2 * k + 1) =
          ch05Q 1 (fun _ => 1) a k := by
    have hL := entry553_pq_bridge 0 ch05UnitPairNumer (ch05AltDenom a) (2 * k + 1)
    have hR := entry553_pq_bridge 1 (fun _ => 1) a k
    have h := RNotes.PartI.Chapter05.Entry_5_5_3.entry_5_5_3 a k
    rw [hL.1, hL.2, hR.1, hR.2]
    change
      cfP RNotes.PartI.Chapter05.Entry_5_5_3.bL
          (RNotes.PartI.Chapter05.Entry_5_5_3.dL a) (2 * k + 1) +
        0 * cfQ RNotes.PartI.Chapter05.Entry_5_5_3.bL
          (RNotes.PartI.Chapter05.Entry_5_5_3.dL a) (2 * k + 1) =
        cfP (fun _ => 1) a k + 1 * cfQ (fun _ => 1) a k ∧
      cfQ RNotes.PartI.Chapter05.Entry_5_5_3.bL
          (RNotes.PartI.Chapter05.Entry_5_5_3.dL a) (2 * k + 1) =
        cfQ (fun _ => 1) a k
    rw [h.1, h.2]
    simp [add_comm]
  have hv (k : ℕ) :
      ch05P 0 ch05UnitPairNumer (ch05AltDenom a) (2 * k + 1) /
          ch05Q 0 ch05UnitPairNumer (ch05AltDenom a) (2 * k + 1) =
        ch05P 1 (fun _ => 1) a k / ch05Q 1 (fun _ => 1) a k := by
    rw [(hpq k).1, (hpq k).2]
  refine ⟨?_, ?_⟩
  · intro k
    exact ⟨(hpq k).1, (hpq k).2, fun _ => hv k⟩
  · intro _ z
    have heq :
        (fun k : ℕ => ch05P 0 ch05UnitPairNumer (ch05AltDenom a) (2 * k + 1) /
          ch05Q 0 ch05UnitPairNumer (ch05AltDenom a) (2 * k + 1)) =
        (fun k : ℕ => ch05P 1 (fun _ => 1) a k / ch05Q 1 (fun _ => 1) a k) :=
      funext hv
    rw [heq]
