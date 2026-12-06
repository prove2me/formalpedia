-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_14_4_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:53:49.449843+00:00
-- url     : https://prove2.me/submissions/d89f5987-56cb-43a2-a022-aab7a9328f13

import Definitions.hex_fc.hex_b8.Def_RamanujanLostNotebook_PartI_ch14_ch14CFDen
import Definitions.hex_45.hex_38.Def_RamanujanLostNotebook_PartI_ch14_ch14R
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_85.hex_b1.Def_RNotes_PartI_Chapter14_Entry_14_4_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_14_4_1`

Title: Upper-endpoint integral for the Rogers–Ramanujan fraction.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Entry 14.4.1, p. 323, eq. (14.4.1).
Follows from: `RNotes.PartI.Chapter14.Entry_14_4_1.entry_14_4_1 (q : ℝ) : RNotes.PartI.Chapter14.entry_14_4_1 q`, statement def `RNotes.PartI.Chapter14.entry_14_4_1` (hypothesis `0 < q ∧ q < 1`).
Difference: rnote `R q` is the product form `q^(1/5) * Re((q; q^5)_∞ (q^4; q^5)_∞ / ((q^2; q^5)_∞ (q^3; q^5)_∞))`; platform `ch14R q` is the series form `q^(1/5) * Re (rrH q) / Re (rrG q)`. They agree by the Rogers-Ramanujan identities; `RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_eq_rrUnitC` states `H q / G q` as this product quotient (its fit is unchecked).
Difference: the node adds conjuncts absent from rnote: `(rrG q).re ≠ 0`, the convergence of the finite continued fractions `q^(1/5) / ch14CFDen q N 1` to `ch14R q`, nonvanishing of the integrand's denominator, and `IntegrableOn` of the integrand. Whether rnote has a usable continued-fraction convergence theorem is unchecked (`RNotes.PartI.Chapter03.RRThetaBridge.F_eq_rrUnitC` is a candidate).
Difference: the rnote equation lives in `ℂ`: `(R q : ℂ) = ((√5 - 1) / 2) * Complex.exp (-(1/5) * ∫ t in q..1, fMinus t ^ 5 / (fMinus (t ^ 5) * t))`, a complex interval integral; the node is real, with `Real.exp` and a set integral over `Set.Ioo q 1` of real parts. Bridging needs `intervalIntegral.integral_of_le`, `Ioc` versus `Ioo` (a.e. equal), and that the integrand is real for real `t`.
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI

open Filter Set MeasureTheory
open scoped Topology

private theorem entry1441_poch (z : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPochhammer z n = qPoch z z n := by
  change RNotesQseries.qPochhammer z n = qPoch z z n
  induction n with
  | zero => simp [qPoch]
  | succ n ih =>
    rw [RNotesQseries.qPochhammer_succ, ih]
    simp only [qPoch, Finset.prod_range_succ, pow_succ']

private theorem entry1441_G (z : ℂ) : rrG z = RNotes.PartI.Chapter03.G z := by
  unfold rrG RNotes.PartI.Chapter03.G
  apply tsum_congr
  intro n
  rw [entry1441_poch, pow_two]

private theorem entry1441_H (z : ℂ) : rrH z = RNotes.PartI.Chapter03.H z := by
  unfold rrH RNotes.PartI.Chapter03.H
  apply tsum_congr
  intro n
  rw [entry1441_poch, show n ^ 2 + n = n * (n + 1) by ring]

private theorem entry1441_cf (q : ℝ) (n k : ℕ) :
    ch14CFDen q n (k + 1) = RNotes.PartI.Chapter02.cfTail q n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [ch14CFDen, RNotes.PartI.Chapter02.cfTail, ih]

private theorem entry1441_euler (z : ℂ) :
    eulerF z = RNotes.PartI.Chapter14.fMinus z := rfl

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter Set MeasureTheory
open scoped Topology
theorem solution (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (rrG (q : ℂ)).re ≠ 0 ∧
    Filter.Tendsto (fun N : ℕ => Real.rpow q (1 / 5 : ℝ) / ch14CFDen q N 1)
      Filter.atTop (nhds (ch14R q)) ∧
    (∀ t : ℝ, t ∈ Set.Ioo q 1 → (eulerF ((t : ℂ) ^ 5)).re ≠ 0) ∧
    MeasureTheory.IntegrableOn (fun t : ℝ => (eulerF (t : ℂ)).re ^ 5 / ((eulerF ((t : ℂ) ^ 5)).re * t)) (Set.Ioo q 1) ∧
    ch14R q = (Real.sqrt 5 - 1) / 2 *
      Real.exp (-(1 / 5 : ℝ) * ∫ t in Set.Ioo q 1, (eulerF (t : ℂ)).re ^ 5 / ((eulerF ((t : ℂ) ^ 5)).re * t)) := by
  have habs : |q| < 1 := by simpa only [abs_of_pos h0] using h1
  have hdisk : ‖(q : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using habs
  have h5 : |q ^ (5 : ℕ)| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) habs (by decide)
  have hp (k : ℕ) :
      (RNotes.PartI.Chapter02.qPochR (q ^ k) (q ^ 5) : ℂ) =
        RNotes.qPochhammerInfinity ((q : ℂ) ^ k) ((q : ℂ) ^ 5) := by
    simpa only [RNotes.PartI.Chapter03.poch, Complex.ofReal_pow] using
      RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast (q ^ k) (q ^ 5) h5
  have hp1 :
      (RNotes.PartI.Chapter02.qPochR q (q ^ 5) : ℂ) =
        RNotes.qPochhammerInfinity (q : ℂ) ((q : ℂ) ^ 5) := by
    simpa only [pow_one] using hp 1
  let g : ℝ := 1 / (RNotes.PartI.Chapter02.qPochR q (q ^ 5) *
    RNotes.PartI.Chapter02.qPochR (q ^ 4) (q ^ 5))
  let h : ℝ := 1 / (RNotes.PartI.Chapter02.qPochR (q ^ 2) (q ^ 5) *
    RNotes.PartI.Chapter02.qPochR (q ^ 3) (q ^ 5))
  have hG : RNotes.PartI.Chapter03.G (q : ℂ) = (g : ℂ) := by
    rw [RNotes.PartI.Chapter03.Entry_3_2_2.entry_3_2_2_G _ hdisk]
    change 1 / (RNotes.qPochhammerInfinity (q : ℂ) ((q : ℂ) ^ 5) *
      RNotes.qPochhammerInfinity ((q : ℂ) ^ 4) ((q : ℂ) ^ 5)) = (g : ℂ)
    dsimp only [g]
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, hp1, hp 4]
  have hH : RNotes.PartI.Chapter03.H (q : ℂ) = (h : ℂ) := by
    rw [RNotes.PartI.Chapter03.Entry_3_2_2.entry_3_2_2_H _ hdisk]
    change 1 / (RNotes.qPochhammerInfinity ((q : ℂ) ^ 2) ((q : ℂ) ^ 5) *
      RNotes.qPochhammerInfinity ((q : ℂ) ^ 3) ((q : ℂ) ^ 5)) = (h : ℂ)
    dsimp only [h]
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, hp 2, hp 3]
  have hg0 : (rrG (q : ℂ)).re ≠ 0 := by
    rw [entry1441_G, hG, Complex.ofReal_re]
    intro hz
    apply RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk _ hdisk
    rw [hG, hz, Complex.ofReal_zero]
  have hratio :
      (RNotes.PartI.Chapter03.H (q : ℂ) / RNotes.PartI.Chapter03.G (q : ℂ)).re =
        (RNotes.PartI.Chapter03.H (q : ℂ)).re /
          (RNotes.PartI.Chapter03.G (q : ℂ)).re := by
    simp only [hG, hH, ← Complex.ofReal_div, Complex.ofReal_re]
  have hR : ch14R q = RNotes.PartI.Chapter14.R q := by
    rw [ch14R, entry1441_H, entry1441_G, mul_div_assoc, ← hratio,
      RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_eq_rrUnitC _ hdisk]
    rfl
  have ht := RNotes.PartI.Chapter03.RRConvergentBridge.rrApprox_tendsto_real_H_div_G
    q h0 h1
  have hlim : Tendsto (fun N : ℕ => Real.rpow q (1 / 5 : ℝ) / ch14CFDen q N 1)
      atTop (𝓝 (ch14R q)) := by
    change Tendsto (fun N : ℕ => Real.rpow q (1 / 5 : ℝ) /
      RNotes.PartI.Chapter02.cfTail q N 0) atTop
      (𝓝 (Real.rpow q (1 / 5 : ℝ) *
        (RNotes.PartI.Chapter03.H (q : ℂ) / RNotes.PartI.Chapter03.G (q : ℂ)).re)) at ht
    have he : (fun N : ℕ => Real.rpow q (1 / 5 : ℝ) /
        RNotes.PartI.Chapter02.cfTail q N 0) =
        (fun N : ℕ => Real.rpow q (1 / 5 : ℝ) / ch14CFDen q N 1) := by
      funext N
      rw [entry1441_cf q N 0]
    rw [he, hratio, ← mul_div_assoc, ← entry1441_H, ← entry1441_G] at ht
    exact ht
  have hden : ∀ t : ℝ, t ∈ Ioo q 1 → (eulerF ((t : ℂ) ^ 5)).re ≠ 0 := by
    intro t ht
    have ht0 : 0 < t := h0.trans ht.1
    have ht5 : t ^ (5 : ℕ) < 1 := pow_lt_one₀ ht0.le ht.2 (by decide)
    have hc := congrArg Complex.re
      (RNotes.PartI.Chapter02.T1RRAnalytic.E_cast (t ^ 5) (pow_pos ht0 5) ht5)
    simp only [Complex.ofReal_re, Complex.ofReal_pow] at hc
    change RNotes.PartI.Chapter02.T1RRAnalytic.E (t ^ 5) =
      (eulerF ((t : ℂ) ^ 5)).re at hc
    rw [← hc]
    exact (RNotes.PartI.Chapter02.T1RRAnalytic.E_pos (t ^ 5) (pow_pos ht0 5) ht5).ne'
  obtain ⟨hi, hf⟩ :=
    RNotes.PartI.Chapter14.Entry_14_4_1.real_open_conclusion q h0 h1
  refine ⟨hg0, hlim, hden, ?_, ?_⟩
  · simpa only [entry1441_euler] using hi
  · rw [hR]
    simpa only [entry1441_euler] using hf
