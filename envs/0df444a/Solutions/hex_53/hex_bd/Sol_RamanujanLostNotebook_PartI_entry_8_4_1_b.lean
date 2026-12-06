-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_8_4_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:02:52.322887+00:00
-- url     : https://prove2.me/submissions/0ea17a53-92fd-4a5c-bf04-106f5bd44d92

import Definitions.hex_55.hex_b7.Def_RamanujanLostNotebook_PartI_ch08_ch08CF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_0c.hex_a2.Def_RNotes_PartI_Chapter08_Entry_8_4_1
import Definitions.hex_64.hex_fb.Def_RNotes_PartI_Chapter08_Entry_8_4_1_ContinuantLimits
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_8_4_1_b`

Title: Inverse-base continued fraction product.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Entry 8.4.1, p. 213, eq. (8.4.3).
Follows from: `RNotes.PartI.Chapter08.Entry_8_4_1_Proof.entry_8_4_1_part02` proves the statement def `RNotes.PartI.Chapter08.Entry_8_4_1.part02LiteralStatement q`, but only with the extra hypothesis (q;q^3) ≠ (q^2;q^3) and in `limUnder` form. For the node use instead the Tendsto route: `RNotes.PartI.Chapter08.Entry_8_4_1_Part01.part01_tendsto_of_limits` (with `Entry_8_4_1_ContinuantLimits.contA_tendsto`, `contB_tendsto`,
`Entry_8_4_1_Part01Bridge.contG_reg_eventually`) gives 1 / firstTail q n 1 tending to the right side, and `RNotes.PartI.Chapter08.Entry_8_4_1_TailEquiv.tail_equiv_local` with `RNotes.PartI.Chapter08.Entry_8_4_1_ChainSafe.chain_eventually` gives 1 + omega / secondTail q n 1 = 1 / firstTail q (2n+2) 1 eventually. The imported module `RNotes.PartI.Chapter08.Entry_8_4_1` holds only the statement; import `RNotes.PartI.Chapter08.Entry_8_4_1_Proof`.
Difference: rnote's entry_8_4_1_part02 carries `hfin : (q;q^3) ≠ (q^2;q^3)`, absent from the node. Where it fails the right side is 1 and the inner continued fraction diverges to infinity, so rnote's `limUnder` form is unprovable there, but the node's full approximant c.1/c.2 can still tend to 1; the Tendsto route above does not need hfin.
Difference: the node takes any primitive cube root w; rnote fixes omega = exp(2 pi i / 3). The case w = omega^2 needs a conjugation argument not in rnote, and the split w = omega or w = omega^2 needs a lemma not found in rnote.
Difference: the node uses forward continuants `ch08CF` (b0 = 1, a1 = w, then -1; b_k = 1 + q^(-k)), so c.1/c.2 is the full value 1 + w / (inner fraction); rnote uses backward tails `secondTail q n 1` (with zpow q^(-k)). The identification of ch08CF quotients with 1 + omega / secondTail q (N-1) 1 and of the eventual c.2 ≠ 0 conjunct with rnote's chain nonvanishing (`chain_eventually`) is unchecked.
Difference: rnote assumes (q^2;q^3) ≠ 0; the node does not; it follows from ‖q‖ < 1. Both assume q ≠ 0.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open RNotes.PartI.Chapter08.Entry_8_4_1_Part01
  (tri contA contB binv scaled_step contA_rec)

private noncomputable def entry841bPair (q w : ℂ) (N : ℕ) : ℂ × ℂ :=
  ch08CF (fun k : ℕ => if k = 1 then w else -1)
    (fun k : ℕ => 1 + (q⁻¹) ^ k) 1 N

private theorem entry841b_P_step (q w : ℂ) (n : ℕ) :
    (entry841bPair q w (n + 2)).1 =
      binv q (n + 2) * (entry841bPair q w (n + 1)).1 -
        (entry841bPair q w n).1 := by
  have hn : n + 2 ≠ 1 := by omega
  simp only [entry841bPair, ch08CF, binv, if_neg hn]
  ring

private theorem entry841b_Q_step (q w : ℂ) (n : ℕ) :
    (entry841bPair q w (n + 2)).2 =
      binv q (n + 2) * (entry841bPair q w (n + 1)).2 -
        (entry841bPair q w n).2 := by
  have hn : n + 2 ≠ 1 := by omega
  simp only [entry841bPair, ch08CF, binv, if_neg hn]
  ring

private theorem entry841b_scaled (q w : ℂ) (hq0 : q ≠ 0) (N : ℕ) :
    q ^ tri N * (entry841bPair q w N).1 =
        (1 + w) * contA q N - w * contB q N ∧
      q ^ tri N * (entry841bPair q w N).2 = contA q N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    cases N with
    | zero =>
      constructor <;>
        simp [entry841bPair, ch08CF, tri, contA, contB] <;> ring
    | succ N =>
      cases N with
      | zero =>
        constructor <;>
          simp [entry841bPair, ch08CF, tri, contA, contB] <;>
          field_simp [hq0] <;> ring
      | succ n =>
        have h0 := ih n (by omega)
        have h1 := ih (n + 1) (by omega)
        change
          q ^ tri (n + 2) * (entry841bPair q w (n + 2)).1 =
            (1 + w) * contA q (n + 2) - w * contB q (n + 2) ∧
          q ^ tri (n + 2) * (entry841bPair q w (n + 2)).2 =
            contA q (n + 2)
        have hBrec : contB q (n + 2) =
            (1 + q ^ (n + 2)) * contB q (n + 1) -
              q ^ (2 * n + 3) * contB q n := rfl
        constructor
        · calc
            _ = (1 + q ^ (n + 2)) *
                  (q ^ tri (n + 1) * (entry841bPair q w (n + 1)).1) -
                q ^ (2 * n + 3) *
                  (q ^ tri n * (entry841bPair q w n).1) :=
              scaled_step q hq0 (fun m => (entry841bPair q w m).1) n
                (entry841b_P_step q w n)
            _ = _ := by
              rw [h1.1, h0.1, contA_rec q n, hBrec]
              ring
        · calc
            _ = (1 + q ^ (n + 2)) *
                  (q ^ tri (n + 1) * (entry841bPair q w (n + 1)).2) -
                q ^ (2 * n + 3) *
                  (q ^ tri n * (entry841bPair q w n).2) :=
              scaled_step q hq0 (fun m => (entry841bPair q w m).2) n
                (entry841b_Q_step q w n)
            _ = _ := by rw [h1.2, h0.2, contA_rec q n]

private theorem entry841b_quotient (q w : ℂ) (hq0 : q ≠ 0) (N : ℕ) :
    (entry841bPair q w N).1 / (entry841bPair q w N).2 =
      ((1 + w) * contA q N - w * contB q N) / contA q N := by
  obtain ⟨hP, hQ⟩ := entry841b_scaled q w hq0 N
  calc
    _ = (q ^ tri N * (entry841bPair q w N).1) /
          (q ^ tri N * (entry841bPair q w N).2) :=
      (mul_div_mul_left _ _ (pow_ne_zero _ hq0)).symm
    _ = _ := by rw [hP, hQ]


end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open RNotes.PartI.Chapter08.Entry_8_4_1_Part01
  (tri contA contB binv scaled_step contA_rec)
theorem solution (q w : ℂ) (hq : ‖q‖ < 1) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) (hq0 : q ≠ 0) :
    (∀ᶠ N : ℕ in Filter.atTop, (ch08CF (fun k : ℕ => if k = 1 then w else -1) (fun k : ℕ => 1 + (q⁻¹) ^ k) 1 N).2 ≠ 0) ∧
    Filter.Tendsto (fun N : ℕ => let c := ch08CF (fun k : ℕ => if k = 1 then w else -1) (fun k : ℕ => 1 + (q⁻¹) ^ k) 1 N; c.1 / c.2)
      Filter.atTop (nhds (-w ^ 2 - w * qPochInf q (q ^ 3) / qPochInf (q ^ 2) (q ^ 3))) := by
  have hwprod : (w - 1) * (w ^ 2 + w + 1) = 0 := by
    calc
      _ = w ^ 3 - 1 := by ring
      _ = 0 := by rw [hw, sub_self]
  have hwquad : w ^ 2 + w + 1 = 0 :=
    (mul_eq_zero.mp hwprod).resolve_left (sub_ne_zero.mpr hw1)
  have hwlin : 1 + w = -w ^ 2 := by linear_combination hwquad
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hpa : qPochInf q (q ^ 3) ≠ 0 :=
    RNotes.PartI.Chapter08.Entry_8_4_1_Part01.qPochInf_ne_zero q (q ^ 3) hq hq3
  have hpb : qPochInf (q ^ 2) (q ^ 3) ≠ 0 :=
    RNotes.PartI.Chapter08.Entry_8_4_1_Part01.qPochInf_ne_zero (q ^ 2) (q ^ 3) hq2 hq3
  have hA : Tendsto (contA q) atTop (nhds (1 / qPochInf q (q ^ 3))) :=
    RNotes.PartI.Chapter08.Entry_8_4_1_ContinuantLimits.contA_tendsto q hq
  have hB : Tendsto (contB q) atTop (nhds (1 / qPochInf (q ^ 2) (q ^ 3))) :=
    RNotes.PartI.Chapter08.Entry_8_4_1_ContinuantLimits.contB_tendsto q hq
  have hAlim_ne : 1 / qPochInf q (q ^ 3) ≠ 0 :=
    div_ne_zero one_ne_zero hpa
  change
    (∀ᶠ N : ℕ in atTop, (entry841bPair q w N).2 ≠ 0) ∧
    Tendsto (fun N : ℕ => (entry841bPair q w N).1 / (entry841bPair q w N).2)
      atTop (nhds (-w ^ 2 - w * qPochInf q (q ^ 3) / qPochInf (q ^ 2) (q ^ 3)))
  constructor
  · filter_upwards [hA.eventually_ne hAlim_ne] with N hN
    intro hz
    have hQ := (entry841b_scaled q w hq0 N).2
    rw [hz, mul_zero] at hQ
    exact hN hQ.symm
  · have hnum : Tendsto (fun N : ℕ => (1 + w) * contA q N - w * contB q N)
        atTop (nhds ((1 + w) * (1 / qPochInf q (q ^ 3)) -
          w * (1 / qPochInf (q ^ 2) (q ^ 3)))) :=
      (tendsto_const_nhds.mul hA).sub (tendsto_const_nhds.mul hB)
    have ht := hnum.div hA hAlim_ne
    have hlim :
        ((1 + w) * (1 / qPochInf q (q ^ 3)) -
          w * (1 / qPochInf (q ^ 2) (q ^ 3))) / (1 / qPochInf q (q ^ 3)) =
        -w ^ 2 - w * qPochInf q (q ^ 3) / qPochInf (q ^ 2) (q ^ 3) := by
      rw [hwlin]
      field_simp [hpa, hpb] <;> ring
    rw [hlim] at ht
    exact ht.congr (fun N => (entry841b_quotient q w hq0 N).symm)
