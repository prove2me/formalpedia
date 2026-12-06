-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_8_3_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:01:42.803317+00:00
-- url     : https://prove2.me/submissions/0bad43d8-b14f-4b4a-bf4e-8f3d26027c71

import Definitions.hex_59.hex_17.Def_RamanujanLostNotebook_PartI_ch08_ch08P
import Definitions.hex_4a.hex_4b.Def_RamanujanLostNotebook_PartI_ch08_ch08PQ0
import Definitions.hex_60.hex_1d.Def_RamanujanLostNotebook_PartI_ch08_ch08Q
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_79.hex_8b.Def_RNotes_PartI_Chapter08_Entry_8_3_1
import Definitions.hex_ba.hex_fb.Def_RNotes_PartI_Chapter08_Entry_8_3_1_Proof
import Definitions.hex_27.hex_c0.Def_RNotes_PartI_Chapter08_Entry_8_2_2_EventualRegularGeneral
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_8_3_1`

Title: A common limit for the primitive-root terminal modification.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Entry 8.3.1, p. 211, eq. (8.3.4).
Follows from: `RNotes.PartI.Chapter08.Entry_8_3_1_Proof.entry_8_3_1` (proves the statement def `RNotes.PartI.Chapter08.Entry_8_3_1.literalStatement q`: `Entry_8_2_2.approximant q omega (n + 1)` tends to -omega (q^2;q^3)/(q;q^3)); the full-sequence form is `RNotes.PartI.Chapter08.Entry_8_3_1_Main.approximant_omega_tendsto_via_eventual_regular` (in module `RNotes.PartI.Chapter08.Entry_8_3_1_EventualMain`). The imported module `RNotes.PartI.Chapter08.Entry_8_3_1` holds
only the statement; import `RNotes.PartI.Chapter08.Entry_8_3_1_Proof`.
Difference: the node takes any primitive cube root w with a = w; rnote fixes a = omega = exp(2 pi i / 3). The case w = omega^2 needs a conjugation argument not in rnote, and the split w = omega or w = omega^2 needs a lemma not found in rnote.
Difference: the node uses the polynomial continuants `ch08P q w N / ch08Q q w N`; rnote uses the backward-tail `approximant`. They agree where the tails are regular via `RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.approximant_eq_Pa_div_Qa` (with `Pa`, `Qa` equal to `ch08P`, `ch08Q` for N ≥ 2) and eventual regularity `RNotes.PartI.Chapter08.Entry_8_3_1_EventualRegular.eventually_regular`. Alternatively the three `Entry_8_2_2_Continuant.Pa_Qa_limit_eps_*` theorems
at a = omega give the Pa/Qa limits directly (with `Entry_8_3_1_Main.residueLimit_omega_eq_commonLimit`).
Difference: the node's extra conjunct, eventual ch08Q ≠ 0, is not in literalStatement; it follows from `RNotes.PartI.Chapter08.Entry_8_2_2_EventualRegularGeneral.Qa_eventually_ne` at a = omega (its hypotheses are supplied by `Entry_8_3_1_Main.one_minus_omega_sq_ne_zero`, `Omega_omega_minus_*_ne_zero` and `Entry_8_3_1_EventualRegular.product_hypotheses`), or from the nonzero limit.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open ComplexConjugate
open RNotes.PartI.Chapter08.Entry_8_2_2 (omega)
open RNotes.PartI.Chapter08.Entry_8_2_2_Continuant (P Q Pa Qa P_recurrence Q_recurrence)
open RNotes.PartI.Chapter08.Entry_8_3_1_Continuant (commonLimit)

private theorem entry831_pair_bridge (q : ℂ) (N : ℕ) :
    ch08PQ0 q N = (P q N, Q q N) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    cases N with
    | zero => rfl
    | succ N =>
      cases N with
      | zero => rfl
      | succ n =>
        change ch08PQ0 q (n + 2) = (P q (n + 2), Q q (n + 2))
        have h0 := ih n (by omega)
        have h1 := ih (n + 1) (by omega)
        simp only [ch08PQ0, P_recurrence, Q_recurrence, h0, h1]

private theorem entry831_P_bridge (q a : ℂ) (N : ℕ) (hN : 2 ≤ N) :
    ch08P q a N = Pa q a N := by
  simp [ch08P, Pa, not_lt.mpr hN, entry831_pair_bridge]

private theorem entry831_Q_bridge (q a : ℂ) (N : ℕ) (hN : 2 ≤ N) :
    ch08Q q a N = Qa q a N := by
  simp [ch08Q, Qa, not_lt.mpr hN, entry831_pair_bridge]

private theorem entry831_primitive_cases (w : ℂ) (hw : w ^ 3 = 1)
    (hw1 : w ≠ 1) : w = omega ∨ w = omega ^ 2 := by
  have ho3 : omega ^ 3 = 1 :=
    RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_cubed
  have ho2 : omega ^ 2 + omega + 1 = 0 :=
    RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_squared_add_omega_add_one
  have hwprod : (w - 1) * (w ^ 2 + w + 1) = 0 := by
    calc
      _ = w ^ 3 - 1 := by ring
      _ = 0 := by rw [hw, sub_self]
  have hw2 : w ^ 2 + w + 1 = 0 :=
    (mul_eq_zero.mp hwprod).resolve_left (sub_ne_zero.mpr hw1)
  have hprod : (w - omega) * (w - omega ^ 2) = 0 := by
    calc
      _ = (w ^ 2 + w + 1) - w * (omega ^ 2 + omega + 1) +
          (omega ^ 3 - 1) := by ring
      _ = 0 := by rw [hw2, ho2, ho3]; ring
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

private theorem entry831_omega (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ᶠ N : ℕ in atTop, ch08Q q omega N ≠ 0) ∧
    Tendsto (fun N : ℕ => ch08P q omega N / ch08Q q omega N)
      atTop (nhds (-omega * qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3))) := by
  obtain ⟨hA, hC⟩ :=
    RNotes.PartI.Chapter08.Entry_8_3_1_EventualRegular.product_hypotheses q hq
  have hω := RNotes.PartI.Chapter08.Entry_8_3_1_Main.one_minus_omega_sq_ne_zero
  have hm1 :=
    RNotes.PartI.Chapter08.Entry_8_3_1_Main.Omega_omega_minus_omega_inv_sq_ne_zero q hq hA
  have h0 :=
    RNotes.PartI.Chapter08.Entry_8_3_1_Main.Omega_omega_minus_omega_inv_ne_zero q hq hA
  have h1 :=
    RNotes.PartI.Chapter08.Entry_8_3_1_Main.Omega_omega_minus_one_ne_zero q hq hA
  have hQa :=
    RNotes.PartI.Chapter08.Entry_8_2_2_EventualRegularGeneral.Qa_eventually_ne
      q omega hq hω hA hC hm1 h0 h1
  have hr0 : Tendsto (fun v : ℕ => Pa q omega (3 * v) / Qa q omega (3 * v))
      atTop (nhds (commonLimit q)) := by
    simpa only [RNotes.PartI.Chapter08.Entry_8_3_1_Main.residueLimit_omega_eq_commonLimit
      q hq hA hC] using
      (RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.Pa_Qa_limit_eps_minus_one
        q omega hq hω hA hC hm1)
  have hr1 : Tendsto (fun v : ℕ => Pa q omega (3 * v + 1) / Qa q omega (3 * v + 1))
      atTop (nhds (commonLimit q)) := by
    simpa only [RNotes.PartI.Chapter08.Entry_8_3_1_Main.residueLimit_omega_eq_commonLimit
      q hq hA hC] using
      (RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.Pa_Qa_limit_eps_zero
        q omega hq hω hA hC h0)
  have hr2 : Tendsto (fun v : ℕ => Pa q omega (3 * v + 2) / Qa q omega (3 * v + 2))
      atTop (nhds (commonLimit q)) := by
    simpa only [RNotes.PartI.Chapter08.Entry_8_3_1_Main.residueLimit_omega_eq_commonLimit
      q hq hA hC] using
      (RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.Pa_Qa_limit_eps_one
        q omega hq hω hA hC h1)
  have ht : Tendsto (fun N : ℕ => Pa q omega N / Qa q omega N)
      atTop (nhds (commonLimit q)) :=
    RNotes.PartI.Chapter08.Entry_8_3_1_Proof.tendsto_of_mod_three hr0 hr1 hr2
  constructor
  · filter_upwards [hQa, eventually_ge_atTop (2 : ℕ)] with N hne hN
    rw [entry831_Q_bridge q omega N hN]
    exact hne
  · change Tendsto (fun N : ℕ => ch08P q omega N / ch08Q q omega N)
      atTop (nhds (commonLimit q))
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    rw [entry831_P_bridge q omega N hN, entry831_Q_bridge q omega N hN]

private theorem entry831_conj_pair (q : ℂ) (N : ℕ) :
    conj (ch08PQ0 q N).1 = (ch08PQ0 (conj q) N).1 ∧
    conj (ch08PQ0 q N).2 = (ch08PQ0 (conj q) N).2 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    cases N with
    | zero => simp [ch08PQ0]
    | succ N =>
      cases N with
      | zero => simp [ch08PQ0]
      | succ n =>
        change conj (ch08PQ0 q (n + 2)).1 = (ch08PQ0 (conj q) (n + 2)).1 ∧
          conj (ch08PQ0 q (n + 2)).2 = (ch08PQ0 (conj q) (n + 2)).2
        have h0 := ih n (by omega)
        have h1 := ih (n + 1) (by omega)
        constructor <;>
          simp only [ch08PQ0, map_sub, map_mul, map_add, map_one, map_pow,
            h0.1, h0.2, h1.1, h1.2]

private theorem entry831_conj_P (q a : ℂ) (N : ℕ) :
    conj (ch08P q a N) = ch08P (conj q) (conj a) N := by
  have h := (entry831_conj_pair q N).1
  have h' := (entry831_conj_pair q (N - 1)).1
  by_cases hN : N < 2 <;> simp [ch08P, hN, map_add, map_mul, h, h']

private theorem entry831_conj_Q (q a : ℂ) (N : ℕ) :
    conj (ch08Q q a N) = ch08Q (conj q) (conj a) N := by
  have h := (entry831_conj_pair q N).2
  have h' := (entry831_conj_pair q (N - 1)).2
  by_cases hN : N < 2 <;> simp [ch08Q, hN, map_add, map_mul, h, h']

private theorem entry831_conj_prod (a q : ℂ) :
    conj (qPochInf a q) = qPochInf (conj a) (conj q) :=
  RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.conj_qPochInf a q

private theorem entry831_omega_sq (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ᶠ N : ℕ in atTop, ch08Q q (omega ^ 2) N ≠ 0) ∧
    Tendsto (fun N : ℕ => ch08P q (omega ^ 2) N / ch08Q q (omega ^ 2) N)
      atTop (nhds (-(omega ^ 2) * qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3))) := by
  have hqc : ‖conj q‖ < 1 := by rwa [Complex.norm_conj]
  have hc := entry831_omega (conj q) hqc
  have ho : conj omega = omega ^ 2 :=
    RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.conj_omega_822
  constructor
  · filter_upwards [hc.1] with N hN
    intro hz
    have he : conj (ch08Q (conj q) omega N) = ch08Q q (omega ^ 2) N := by
      rw [entry831_conj_Q, Complex.conj_conj, ho]
    rw [← he] at hz
    apply hN
    simpa only [Complex.conj_conj, map_zero] using congrArg conj hz
  · have ht := (Complex.continuous_conj.tendsto
      (-omega * qPochInf ((conj q) ^ 2) ((conj q) ^ 3) /
        qPochInf (conj q) ((conj q) ^ 3))).comp hc.2
    simpa only [Function.comp_def, map_div₀, map_mul, map_neg, map_pow,
      entry831_conj_P, entry831_conj_Q, entry831_conj_prod, Complex.conj_conj, ho] using ht


end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open ComplexConjugate
open RNotes.PartI.Chapter08.Entry_8_2_2 (omega)
open RNotes.PartI.Chapter08.Entry_8_2_2_Continuant (P Q Pa Qa P_recurrence Q_recurrence)
open RNotes.PartI.Chapter08.Entry_8_3_1_Continuant (commonLimit)
theorem solution (q w : ℂ) (hq : ‖q‖ < 1) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) :
    (∀ᶠ N : ℕ in Filter.atTop, ch08Q q w N ≠ 0) ∧
    Filter.Tendsto (fun N : ℕ => ch08P q w N / ch08Q q w N)
      Filter.atTop (nhds (-w * qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3))) := by
  rcases entry831_primitive_cases w hw hw1 with h | h
  · rw [h]
    exact entry831_omega q hq
  · rw [h]
    exact entry831_omega_sq q hq
