-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_8_2_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T09:10:57.278471+00:00
-- url     : https://prove2.me/submissions/f10e29f9-6910-42c3-9d1e-49bd6354a075

import Definitions.hex_59.hex_17.Def_RamanujanLostNotebook_PartI_ch08_ch08P
import Definitions.hex_4a.hex_4b.Def_RamanujanLostNotebook_PartI_ch08_ch08PQ0
import Definitions.hex_60.hex_1d.Def_RamanujanLostNotebook_PartI_ch08_ch08Q
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_1c.hex_4b.Def_RNotes_PartI_Chapter08_Entry_8_2_2
import Definitions.hex_c8.hex_8b.Def_RNotes_PartI_Chapter08_Entry_8_2_2_Continuant
import Definitions.hex_9f.hex_15.Def_RNotes_PartI_Chapter08_Entry_8_3_1_EventualRegular
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_8_2_2`

Title: Three modified quotient limits with cleared Omega factors.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Entry 8.2.2, p. 208, eq. (8.1.2); (8.1.3).
Follows from: per residue class, `RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.Pa_Qa_limit_eps_minus_one`, `Pa_Qa_limit_eps_zero`, `Pa_Qa_limit_eps_one` (same namespace; limits of `Pa q a N / Qa q a N` at N = 3v, 3v+1, 3v+2, each needing only the Omega exclusion of its own class), and `RNotes.PartI.Chapter08.Entry_8_2_2_EventualRegularGeneral.Qa_eventually_ne` for the eventual Q ≠ 0 conjunct. The headline entry theorem is
`RNotes.PartI.Chapter08.Entry_8_2_2_Final.entry_8_2_2'` (also re-exported as `RNotes.PartI.Chapter08.Entry_8_2_2_Proof.entry_8_2_2`), proving the statement def `RNotes.PartI.Chapter08.Entry_8_2_2.literalStatement q a`, which is in backward-tail form (`approximant`). None of these is in the imported module `RNotes.PartI.Chapter08.Entry_8_2_2` (statement only); import the Continuant, EventualRegularGeneral or Final module.
Difference: the node takes any primitive cube root w; rnote fixes omega = exp(2 pi i / 3). The case w = omega^2 needs a conjugation argument (rnote has conjugation lemmas in Entry_8_2_2_Continuant but no conjugated entry theorem) and the split w = omega or w = omega^2 needs a lemma not found in rnote.
Difference: rnote assumes 1 - a omega ≠ 0; the node does not. At a = w^2 (so 1 - a w = 0) the node's hypothesis holds and its limit is -w^2 (q^2;q^3)/(q;q^3), but no rnote theorem covers this case.
Difference: the node has one hypothesis, (1 - a w^2)(w^2 q;q) - (1 - a w) w^(epsilon-1) (w q;q) ≠ 0, the cleared form of rnote's `Omega q a - omega^(epsilon-1) ≠ 0` (divide by (1 - a omega)(omega q;q), nonzero when 1 - a omega ≠ 0). The limit is likewise rnote's `residueLimit q a epsilon` with the Omega fractions cleared (algebraic rewriting needed).
Difference: rnote's `Qa_eventually_ne` (and Final.entry_8_2_2') assume all three Omega exclusions; the node assumes only the one for its epsilon. The Tendsto part follows from the single-class Pa_Qa_limit theorem; eventual Q ≠ 0 then follows from the limit when the limit is nonzero, i.e. when also Omega ≠ omega^(epsilon+1); the remaining case is not covered by rnote.
Difference: rnote's `(q;q^3) ≠ 0` and `(omega q;q) ≠ 0` hypotheses are absent from the node; they follow from ‖q‖ < 1 (see `RNotes.PartI.Chapter08.Entry_8_3_1_EventualRegular.product_hypotheses`).
Difference: platform `ch08PQ0` pairs equal rnote's `Entry_8_2_2_Continuant.P`, `Q` (same recurrence and initial values); platform `ch08P`, `ch08Q` agree with rnote's `Pa`, `Qa` for N ≥ 2 but not at N = 0, 1 (rnote's `Qa q a 0 = Qa q a 1 = 1 + a`, platform 1), irrelevant for limits. The node's index (3v + epsilon + 1).toNat gives 3v, 3v+1, 3v+2 for epsilon = -1, 0, 1, matching rnote's residue classes.
`RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.approximant_eq_Pa_div_Qa` links Pa/Qa to the backward-tail `approximant`.
-/
namespace RamanujanLostNotebook.PartI
open Filter Topology ComplexConjugate
open RNotes.PartI.Chapter08.Entry_8_2_2 (omega)
open RNotes.PartI.Chapter08.Entry_8_2_2_Continuant

private noncomputable def entry822D (q w a : ℂ) (e : ℤ) : ℂ :=
  (1 - a * w ^ 2) * qPochInf (w ^ 2 * q) q -
    (1 - a * w) * w ^ e * qPochInf (w * q) q

private noncomputable def entry822Value (q w a : ℂ) (e : ℤ) : ℂ :=
  -w ^ 2 * entry822D q w a (e + 1) / entry822D q w a (e - 1) *
    qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3)

private def entry822Result (q w a : ℂ) (e : ℤ) : Prop :=
  (∀ᶠ v : ℕ in atTop, ch08Q q a (3 * (v : ℤ) + e + 1).toNat ≠ 0) ∧
  Tendsto (fun v : ℕ =>
    ch08P q a (3 * (v : ℤ) + e + 1).toNat /
      ch08Q q a (3 * (v : ℤ) + e + 1).toNat)
    atTop (nhds (entry822Value q w a e))

private theorem entry822_pair (q : ℂ) (n : ℕ) :
    ch08PQ0 q n = (P q n, Q q n) := by
  have h : ∀ k : ℕ, ch08PQ0 q k = (P q k, Q q k) ∧
      ch08PQ0 q (k + 1) = (P q (k + 1), Q q (k + 1)) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change ((1 + q ^ (k + 1)) * (ch08PQ0 q (k + 1)).1 -
          (ch08PQ0 q k).1,
        (1 + q ^ (k + 1)) * (ch08PQ0 q (k + 1)).2 -
          (ch08PQ0 q k).2) = (P q (k + 2), Q q (k + 2))
      rw [ih.1, ih.2, P_recurrence, Q_recurrence]
  exact (h n).1

private theorem entry822_bridge (q a : ℂ) (n : ℕ) (hn : 2 ≤ n) :
    ch08P q a n = Pa q a n ∧ ch08Q q a n = Qa q a n := by
  have hn' : ¬ n < 2 := by omega
  simp only [ch08P, ch08Q, if_neg hn', entry822_pair, Pa, Qa, Prod.fst, Prod.snd, eq_self, and_self]

private theorem entry822_poch_eq (b q : ℂ) :
    RNotes.PartI.Chapter08.Entry_8_2_2.qPochInf b q =
      RamanujanLostNotebook.PartI.qPochInf b q := rfl

/-- Both recurrence modes are normalized independently by nonzero
powers. No nonvanishing condition on either terminal-mode coefficient
is needed. -/
private theorem entry822_canonical (q a : ℂ) (hq : ‖q‖ < 1)
    (e : ℤ) (he : e = -1 ∨ e = 0 ∨ e = 1)
    (hreg : entry822D q omega a (e - 1) ≠ 0) :
    entry822Result q omega a e := by
  let j : ℕ := (e + 1).toNat
  let idx : ℕ → ℕ := fun v => 3 * v + j
  let k : ℂ := omega ^ (2 * j)
  have hw3 : omega ^ 3 = 1 :=
    RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_cubed
  have hw0 : omega ≠ 0 := by
    intro h
    rw [h] at hw3
    norm_num at hw3
  have hidx (v : ℕ) : (3 * (v : ℤ) + e + 1).toNat = idx v := by
    rcases he with h | h | h <;> subst e <;> simp only [idx, j] <;> omega
  have hinv : omega⁻¹ = omega ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ']
    exact hw3
  have hneg2 : omega ^ (-2 : ℤ) = omega := by
    rw [zpow_neg, zpow_ofNat]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ]
    exact hw3
  have hkp : k * omega ^ (e + 1) = 1 := by
    rcases he with h | h | h
    · subst e
      norm_num [k, j]
    · subst e
      norm_num [k, j] <;> linear_combination hw3
    · subst e
      change omega ^ (4 : ℕ) * omega ^ (2 : ℤ) = 1
      rw [zpow_ofNat, ← pow_add, show (4 : ℕ) + 2 = 3 * 2 by decide,
        pow_mul, hw3, one_pow]
  have hkm : k * omega ^ (e - 1) = omega := by
    rcases he with h | h | h
    · subst e
      change omega ^ (0 : ℕ) * omega ^ ((-1 : ℤ) - 1) = omega
      rw [pow_zero, one_mul, show (-1 : ℤ) - 1 = -2 by norm_num, hneg2]
    · subst e
      norm_num [k, j, zpow_neg_one, hinv] <;> linear_combination omega * hw3
    · subst e
      change omega ^ (4 : ℕ) * omega ^ (0 : ℤ) = omega
      rw [zpow_zero, mul_one, show (4 : ℕ) = 3 + 1 by decide,
        pow_succ, hw3, one_mul]
  have hk0 : k ≠ 0 := by
    dsimp only [k]
    exact pow_ne_zero _ hw0
  have hi : Tendsto idx atTop atTop := by
    apply tendsto_atTop_atTop.2
    intro b
    refine ⟨b, ?_⟩
    intro v hv
    dsimp only [idx]
    omega
  have hlarge : ∀ᶠ v : ℕ in atTop, 2 ≤ idx v := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with v hv
    dsimp only [idx]
    omega
  let A : ℂ := qPochInf (omega * q) q
  let Ap : ℂ := qPochInf (omega ^ 2 * q) q
  let B : ℂ := qPochInf (q ^ 2) (q ^ 3)
  let C : ℂ := qPochInf q (q ^ 3)
  have hC0 : C ≠ 0 :=
    (RNotes.PartI.Chapter08.Entry_8_3_1_EventualRegular.product_hypotheses q hq).2
  have hsr : sVal - rVal ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm rVal_ne_sVal)
  let X : ℕ → ℂ := fun v => Ut q a (idx v) / rVal ^ idx v
  let Y : ℕ → ℂ := fun v => Vt q a (idx v) / sVal ^ idx v
  let X0 : ℂ := 1 - a * omega ^ 2
  let Y0 : ℂ := 1 - a * omega
  have hX : Tendsto X atTop (nhds X0) := by
    have h := (Ut_div_pow_tendsto q a hq).comp hi
    change Tendsto X atTop (nhds (1 + a * sVal)) at h
    simpa only [X0, sVal, mul_neg, sub_eq_add_neg] using h
  have hY : Tendsto Y atTop (nhds Y0) := by
    have h := (Vt_div_pow_tendsto q a hq).comp hi
    change Tendsto Y atTop (nhds (1 + a * rVal)) at h
    simpa only [Y0, rVal, mul_neg, sub_eq_add_neg] using h
  have hsmall : rVal ^ j = sVal ^ j * k := by
    dsimp only [k]
    rw [pow_mul, ← rVal_div_sVal, div_pow]
    field_simp [pow_ne_zero j sVal_ne_zero] <;> ring
  have hpow (v : ℕ) : rVal ^ idx v = sVal ^ idx v * k := by
    have hv : rVal ^ (3 * v) = sVal ^ (3 * v) := by
      rw [pow_mul, pow_mul, rVal_pow_three_eq_sVal_pow_three]
    dsimp only [idx]
    rw [pow_add, pow_add, hv, hsmall]
    ring
  have hXscaled (v : ℕ) :
      Ut q a (idx v) = sVal ^ idx v * (k * X v) := by
    calc
      Ut q a (idx v) = rVal ^ idx v * X v := by
        dsimp only [X]
        field_simp [pow_ne_zero (idx v) rVal_ne_zero] <;> ring
      _ = _ := by rw [hpow v]; ring
  have hYscaled (v : ℕ) :
      Vt q a (idx v) = sVal ^ idx v * Y v := by
    dsimp only [Y]
    field_simp [pow_ne_zero (idx v) sVal_ne_zero] <;> ring
  have hU0 : U rVal q 0 = A * B := by
    simpa only [U, pow_zero, one_mul, A, B, entry822_poch_eq] using
      confluentF_rVal_one q hq
  have hV0 : V sVal q 0 = Ap * B := by
    simpa only [V, pow_zero, one_mul, Ap, B, entry822_poch_eq] using
      confluentF_sVal_one q hq
  have hUd : U rVal q 0 - U rVal q 1 = -omega ^ 2 * A * C := by
    simpa only [U, pow_zero, pow_one, one_mul, rVal, neg_mul, sub_neg_eq_add,
      A, C, entry822_poch_eq]
      using confluentF_rVal_one_plus_omega_q q hq
  have hVd : V sVal q 1 - V sVal q 0 = omega * Ap * C := by
    have h : V sVal q 0 - V sVal q 1 = -omega * Ap * C := by
      simpa only [V, pow_zero, pow_one, one_mul, sVal, neg_mul, sub_neg_eq_add,
        Ap, C, entry822_poch_eq]
        using confluentF_sVal_one_plus_omega_sq_q q hq
    linear_combination -h
  let F : ℕ → ℂ := fun v => B * (A * Y v - Ap * k * X v)
  let G : ℕ → ℂ := fun v => C * (omega * Ap * k * X v - omega ^ 2 * A * Y v)
  let F0 : ℂ := B * (A * Y0 - Ap * k * X0)
  let G0 : ℂ := C * (omega * Ap * k * X0 - omega ^ 2 * A * Y0)
  have hF : Tendsto F atTop (nhds F0) :=
    ((hY.const_mul A).sub (hX.const_mul (Ap * k))).const_mul B
  have hG : Tendsto G atTop (nhds G0) :=
    ((hX.const_mul (omega * Ap * k)).sub
      (hY.const_mul (omega ^ 2 * A))).const_mul C
  have hF0 : F0 = -(B * k * entry822D q omega a (e + 1)) := by
    change B * (A * Y0 - Ap * k * X0) =
      -(B * k * (X0 * Ap - Y0 * omega ^ (e + 1) * A))
    linear_combination (-B * A * Y0) * hkp
  have hG0 : G0 = C * omega * k * entry822D q omega a (e - 1) := by
    change C * (omega * Ap * k * X0 - omega ^ 2 * A * Y0) =
      C * omega * k * (X0 * Ap - Y0 * omega ^ (e - 1) * A)
    linear_combination (C * omega * A * Y0) * hkm
  have hG0ne : G0 ≠ 0 := by
    rw [hG0]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hC0 hw0) hk0) hreg
  have hval : F0 / G0 = entry822Value q omega a e := by
    rw [hF0, hG0]
    have hscalar : (-1 : ℂ) / omega = -omega ^ 2 := by
      apply (div_eq_iff hw0).2
      linear_combination hw3
    calc
      _ = ((-1 : ℂ) / omega) * entry822D q omega a (e + 1) /
          entry822D q omega a (e - 1) * B / C := by
        field_simp [hC0, hw0, hk0, hreg] <;> ring
      _ = _ := by rw [hscalar] <;> rfl
  have hPm (v : ℕ) :
      Pa q a (idx v) * (sVal - rVal) = sVal ^ idx v * F v := by
    rw [Pa_basis_UV q a hq (idx v)]
    change (U rVal q 0 * Vt q a (idx v) - V sVal q 0 * Ut q a (idx v)) /
      (sVal - rVal) * (sVal - rVal) = _
    rw [div_mul_cancel₀ _ hsr, hU0, hV0, hXscaled v, hYscaled v]
    dsimp only [F]
    ring
  have hQm (v : ℕ) :
      Qa q a (idx v) * (sVal - rVal) = sVal ^ idx v * G v := by
    rw [Qa_basis_UV q a hq (idx v)]
    change ((V sVal q 1 - V sVal q 0) * Ut q a (idx v) +
      (U rVal q 0 - U rVal q 1) * Vt q a (idx v)) /
      (sVal - rVal) * (sVal - rVal) = _
    rw [div_mul_cancel₀ _ hsr, hVd, hUd, hXscaled v, hYscaled v]
    dsimp only [G]
    ring
  have hQne (v : ℕ) (hv : G v ≠ 0) : Qa q a (idx v) ≠ 0 := by
    intro hz
    have hh := hQm v
    rw [hz, zero_mul] at hh
    exact (mul_ne_zero (pow_ne_zero (idx v) sVal_ne_zero) hv) hh.symm
  have hGne : ∀ᶠ v in atTop, G v ≠ 0 := hG.eventually_ne hG0ne
  unfold entry822Result
  simp_rw [hidx]
  constructor
  · filter_upwards [hGne, hlarge] with v hv hv2
    rw [(entry822_bridge q a (idx v) hv2).2]
    exact hQne v hv
  · have ht := hF.div hG hG0ne
    rw [hval] at ht
    refine ht.congr' ?_
    filter_upwards [hGne, hlarge] with v hv hv2
    change F v / G v = ch08P q a (idx v) / ch08Q q a (idx v)
    rw [(entry822_bridge q a (idx v) hv2).1,
      (entry822_bridge q a (idx v) hv2).2]
    calc
      F v / G v = (sVal ^ idx v * F v) / (sVal ^ idx v * G v) := by
        field_simp [pow_ne_zero (idx v) sVal_ne_zero, hv] <;> ring
      _ = (Pa q a (idx v) * (sVal - rVal)) /
          (Qa q a (idx v) * (sVal - rVal)) := by rw [hPm v, hQm v]
      _ = _ := mul_div_mul_right _ _ hsr

private theorem entry822_conj_pair (q : ℂ) (n : ℕ) :
    conj (ch08PQ0 q n).1 = (ch08PQ0 (conj q) n).1 ∧
    conj (ch08PQ0 q n).2 = (ch08PQ0 (conj q) n).2 := by
  let rel : ℕ → Prop := fun k =>
    conj (ch08PQ0 q k).1 = (ch08PQ0 (conj q) k).1 ∧
    conj (ch08PQ0 q k).2 = (ch08PQ0 (conj q) k).2
  have h : ∀ k : ℕ, rel k ∧ rel (k + 1) := by
    intro k
    induction k with
    | zero => constructor <;> simp [rel, ch08PQ0]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h0 := ih.1
      have h1 := ih.2
      dsimp only [rel] at h0 h1
      change rel (k + 2)
      dsimp only [rel]
      change
        conj ((1 + q ^ (k + 1)) * (ch08PQ0 q (k + 1)).1 -
          (ch08PQ0 q k).1) =
          (1 + (conj q) ^ (k + 1)) * (ch08PQ0 (conj q) (k + 1)).1 -
            (ch08PQ0 (conj q) k).1 ∧
        conj ((1 + q ^ (k + 1)) * (ch08PQ0 q (k + 1)).2 -
          (ch08PQ0 q k).2) =
          (1 + (conj q) ^ (k + 1)) * (ch08PQ0 (conj q) (k + 1)).2 -
            (ch08PQ0 (conj q) k).2
      simp only [map_sub, map_mul, map_add, map_one, map_pow,
        h0.1, h0.2, h1.1, h1.2, eq_self, and_self]
  exact (h n).1

private theorem entry822_conjP (q a : ℂ) (n : ℕ) :
    conj (ch08P q a n) = ch08P (conj q) (conj a) n := by
  by_cases hn : n < 2
  · simp only [ch08P, if_pos hn, (entry822_conj_pair q n).1]
  · simp only [ch08P, if_neg hn, map_add, map_mul,
      (entry822_conj_pair q n).1, (entry822_conj_pair q (n - 1)).1]

private theorem entry822_conjQ (q a : ℂ) (n : ℕ) :
    conj (ch08Q q a n) = ch08Q (conj q) (conj a) n := by
  by_cases hn : n < 2
  · simp only [ch08Q, if_pos hn, (entry822_conj_pair q n).2]
  · simp only [ch08Q, if_neg hn, map_add, map_mul,
      (entry822_conj_pair q n).2, (entry822_conj_pair q (n - 1)).2]

private theorem entry822_conjPoch (b q : ℂ) :
    conj (qPochInf b q) = qPochInf (conj b) (conj q) :=
  RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.conj_qPochInf b q

private theorem entry822_conjD (q w a : ℂ) (e : ℤ) :
    conj (entry822D q w a e) = entry822D (conj q) (conj w) (conj a) e := by
  simp only [entry822D, map_sub, map_one, map_mul, map_pow, map_zpow₀, entry822_conjPoch]

private theorem entry822_conjValue (q w a : ℂ) (e : ℤ) :
    conj (entry822Value q w a e) =
      entry822Value (conj q) (conj w) (conj a) e := by
  simp only [entry822Value, map_div₀, map_mul, map_neg, map_pow,
    entry822_conjD, entry822_conjPoch]

private theorem entry822_conjugate (q w a : ℂ) (e : ℤ)
    (h : entry822Result q w a e) :
    entry822Result (conj q) (conj w) (conj a) e := by
  unfold entry822Result at h ⊢
  obtain ⟨hn, ht⟩ := h
  constructor
  · filter_upwards [hn] with v hv
    rw [← entry822_conjQ]
    intro hz
    apply hv
    have hh := congrArg conj hz
    simpa only [Complex.conj_conj, map_zero] using hh
  · have hc : Tendsto (fun v : ℕ => conj
        (ch08P q a (3 * (v : ℤ) + e + 1).toNat /
          ch08Q q a (3 * (v : ℤ) + e + 1).toNat))
        atTop (nhds (conj (entry822Value q w a e))) :=
      Complex.continuous_conj.continuousAt.tendsto.comp ht
    simpa only [map_div₀, entry822_conjP, entry822_conjQ, entry822_conjValue] using hc

private theorem entry822_roots (w : ℂ) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) :
    w = omega ∨ w = omega ^ 2 := by
  have hp : (w - 1) * (w ^ 2 + w + 1) = 0 := by
    linear_combination hw
  have hpoly : w ^ 2 + w + 1 = 0 :=
    (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hw1)
  have ho := RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_squared_add_omega_add_one
  have ho3 := RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_cubed
  have h : (w - omega) * (w - omega ^ 2) = 0 := by
    linear_combination hpoly - w * ho + ho3
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter Topology ComplexConjugate
open RNotes.PartI.Chapter08.Entry_8_2_2 (omega)
open RNotes.PartI.Chapter08.Entry_8_2_2_Continuant
theorem solution (q w : ℂ) (hq : ‖q‖ < 1) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) (a : ℂ) (epsilon : ℤ) (he : epsilon = -1 ∨ epsilon = 0 ∨ epsilon = 1) (hregular : ((1 - a * w ^ 2) * qPochInf (w ^ 2 * q) q - (1 - a * w) * w ^ (epsilon - 1) * qPochInf (w * q) q) ≠ 0) :
    (∀ᶠ v : ℕ in Filter.atTop, ch08Q q a (3 * (v : ℤ) + epsilon + 1).toNat ≠ 0) ∧
    Filter.Tendsto (fun v : ℕ => ch08P q a (3 * (v : ℤ) + epsilon + 1).toNat / ch08Q q a (3 * (v : ℤ) + epsilon + 1).toNat)
      Filter.atTop (nhds (-w ^ 2 * ((1 - a * w ^ 2) * qPochInf (w ^ 2 * q) q - (1 - a * w) * w ^ (epsilon + 1) * qPochInf (w * q) q) / ((1 - a * w ^ 2) * qPochInf (w ^ 2 * q) q - (1 - a * w) * w ^ (epsilon - 1) * qPochInf (w * q) q) * qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3))) := by
  change entry822D q w a (epsilon - 1) ≠ 0 at hregular
  change entry822Result q w a epsilon
  rcases entry822_roots w hw hw1 with h | h
  · subst w
    exact entry822_canonical q a hq epsilon he hregular
  · subst w
    have hc : conj (omega ^ 2) = omega := by
      calc
        conj (omega ^ 2) = conj (conj omega) := congrArg conj conj_omega_822.symm
        _ = omega := Complex.conj_conj _
    have hqc : ‖conj q‖ < 1 := by simpa only [Complex.norm_conj] using hq
    have hrc : entry822D (conj q) omega (conj a) (epsilon - 1) ≠ 0 := by
      intro hz
      apply hregular
      have hzero : conj (entry822D q (omega ^ 2) a (epsilon - 1)) = 0 := by
        rw [entry822_conjD, hc, hz]
      have hh := congrArg conj hzero
      simpa only [Complex.conj_conj, map_zero] using hh
    have ht := entry822_canonical (conj q) (conj a) hqc epsilon he hrc
    have ht' := entry822_conjugate (conj q) omega (conj a) epsilon ht
    simpa only [Complex.conj_conj, conj_omega_822] using ht'
