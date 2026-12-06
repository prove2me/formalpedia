-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_14_3_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:07:33.536685+00:00
-- url     : https://prove2.me/submissions/7d3386d9-a304-4c5d-9141-c50f387794a3

import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_96.hex_ee.Def_RNotes_PartI_Chapter14_Entry_14_3_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_14_3_1`

Title: Exponential integral for the phi ratio.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Entry 14.3.1, p. 314.
Follows from: `RNotes.PartI.Chapter14.Entry_14_3_1.entry_14_3_1`. Proves the statement def RNotes.PartI.Chapter14.entry_14_3_1 q (phi(-q^3)/phi(-q) = exp(2 * integral_0^q psi(t)^2 psi(t^3)^2 dt), hypothesis 0<q<1); same mathematics, 0 sorry in the module. Confidence high.
Difference: the rnote statement is an equation in `ℂ` with `Complex.exp` of a complex interval integral and complex `phi`/`psi`; the node is real: `.re` of the theta values, `Real.exp`, and a real interval integral; bridging needs that phi and psi are real for real argument
Difference: the node adds conjuncts absent from rnote: `(thetaPhi (-q)).re ≠ 0` and `IntervalIntegrable` of the integrand on `0..q`
Difference: name-only: rnote `phi q = ∑' n : ℤ, q ^ (n ^ 2)` versus platform `thetaPhi` with `n.natAbs ^ 2`; `psi` agrees (same series over ℕ)
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI

private theorem e1431_phi (z : ℂ) :
    RNotes.PartI.Chapter14.phi z = thetaPhi z := by
  unfold RNotes.PartI.Chapter14.phi thetaPhi
  apply tsum_congr
  intro n
  have he : n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    rcases Int.natAbs_eq n with h | h
    · exact congrArg (fun x : ℤ => x ^ 2) h
    · calc
        n ^ 2 = (-((n.natAbs : ℤ))) ^ 2 :=
          congrArg (fun x : ℤ => x ^ 2) h
        _ = _ := neg_sq _
  rw [he, zpow_natCast]

private theorem e1431_psi (z : ℂ) :
    RNotes.PartI.Chapter14.psi z = thetaPsi z := rfl

-- The two series take real values at real arguments, including zero.
private theorem e1431_phi_real (x : ℝ) :
    thetaPhi (x : ℂ) = ((thetaPhi (x : ℂ)).re : ℂ) := by
  have h : thetaPhi (x : ℂ) =
      ((∑' n : ℤ, (x ^ (n.natAbs ^ 2)) : ℝ) : ℂ) := by
    simp only [thetaPhi, Complex.ofReal_tsum, Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

private theorem e1431_psi_real (x : ℝ) :
    thetaPsi (x : ℂ) = ((thetaPsi (x : ℂ)).re : ℂ) := by
  have h : thetaPsi (x : ℂ) =
      ((∑' n : ℕ, (x ^ (n * (n + 1) / 2)) : ℝ) : ℂ) := by
    simp only [thetaPsi, Complex.ofReal_tsum, Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

private theorem e1431_le_tri (n : ℕ) : n ≤ n * (n + 1) / 2 := by
  by_cases hn : n = 0
  · simp [hn]
  · have hm : n * 2 ≤ n * (n + 1) :=
      Nat.mul_le_mul_left n (by omega)
    omega

-- Uniform convergence on the full closed integration interval.
private theorem e1431_psi_cont {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    {f : ℝ → ℂ} (hf : Continuous f)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) q, ‖f t‖ ≤ q) :
    ContinuousOn (fun t => thetaPsi (f t)) (Set.Icc 0 q) := by
  unfold thetaPsi
  apply continuousOn_tsum (u := fun n : ℕ => q ^ n)
  · intro n
    exact (hf.pow (n * (n + 1) / 2)).continuousOn
  · exact summable_geometric_of_lt_one hq hq1
  · intro n t ht
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hb t ht) _).trans
      (pow_le_pow_of_le_one hq hq1.le (e1431_le_tri n))

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (thetaPhi (-(q : ℂ))).re ≠ 0 ∧
    IntervalIntegrable (fun t : ℝ => (thetaPsi (t : ℂ)).re ^ 2 * (thetaPsi ((t : ℂ) ^ 3)).re ^ 2) MeasureTheory.volume 0 q ∧
    (thetaPhi (-(q : ℂ) ^ 3)).re / (thetaPhi (-(q : ℂ))).re =
      Real.exp (2 * ∫ t in (0 : ℝ)..q, (thetaPsi (t : ℂ)).re ^ 2 * (thetaPsi ((t : ℂ) ^ 3)).re ^ 2) := by
  let g : ℝ → ℝ := fun t =>
    (thetaPsi (t : ℂ)).re ^ 2 * (thetaPsi ((t : ℂ) ^ 3)).re ^ 2
  have hc1 : ContinuousOn (fun t : ℝ => thetaPsi (t : ℂ)) (Set.Icc 0 q) :=
    e1431_psi_cont h0.le h1 Complex.continuous_ofReal (by
      intro t ht
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2)
  have hc3 : ContinuousOn (fun t : ℝ => thetaPsi ((t : ℂ) ^ 3)) (Set.Icc 0 q) :=
    e1431_psi_cont h0.le h1 (Complex.continuous_ofReal.pow 3) (by
      intro t ht
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc
        t ^ 3 ≤ t ^ 1 :=
          pow_le_pow_of_le_one ht.1 (ht.2.trans h1.le) (by decide : 1 ≤ 3)
        _ ≤ q := by simpa only [pow_one] using ht.2)
  have hgcont : ContinuousOn g (Set.Icc 0 q) := by
    dsimp only [g]
    exact ((Complex.continuous_re.comp_continuousOn' hc1).pow 2).mul
      ((Complex.continuous_re.comp_continuousOn' hc3).pow 2)
  have hint : IntervalIntegrable g MeasureTheory.volume 0 q := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le h0.le] using hgcont
  have hg (t : ℝ) :
      thetaPsi (t : ℂ) ^ 2 * thetaPsi ((t : ℂ) ^ 3) ^ 2 = (g t : ℂ) := by
    have ht3 : thetaPsi ((t : ℂ) ^ 3) = ((thetaPsi ((t : ℂ) ^ 3)).re : ℂ) := by
      simpa only [Complex.ofReal_pow] using e1431_psi_real (t ^ (3 : ℕ))
    dsimp only [g]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    rw [← e1431_psi_real t, ← ht3]
  have hI :
      (∫ t in (0 : ℝ)..q, (thetaPsi (t : ℂ) ^ 2 * thetaPsi ((t : ℂ) ^ 3) ^ 2)) =
        Complex.ofReal (∫ t in (0 : ℝ)..q, g t) := by
    rw [← intervalIntegral.integral_ofReal (f := g)]
    apply intervalIntegral.integral_congr
    intro t ht
    exact hg t
  have hc :
      thetaPhi (-(q : ℂ) ^ 3) / thetaPhi (-(q : ℂ)) =
        Complex.exp (2 * ∫ t in (0 : ℝ)..q,
          (thetaPsi (t : ℂ) ^ 2 * thetaPsi ((t : ℂ) ^ 3) ^ 2)) := by
    simpa only [e1431_phi, e1431_psi] using
      (RNotes.PartI.Chapter14.Entry_14_3_1.entry_14_3_1 q) ⟨h0, h1⟩
  have hnum : thetaPhi (-(q : ℂ) ^ 3) =
      ((thetaPhi (-(q : ℂ) ^ 3)).re : ℂ) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_pow] using
      e1431_phi_real (-(q ^ (3 : ℕ)))
  have hden : thetaPhi (-(q : ℂ)) = ((thetaPhi (-(q : ℂ))).re : ℂ) := by
    simpa only [Complex.ofReal_neg] using e1431_phi_real (-q)
  rw [hI, hnum, hden] at hc
  have hre :
      (thetaPhi (-(q : ℂ) ^ 3)).re / (thetaPhi (-(q : ℂ))).re =
        Real.exp (2 * ∫ t in (0 : ℝ)..q, g t) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_ofNat] using hc
  have hnz : (thetaPhi (-(q : ℂ))).re ≠ 0 := by
    intro h
    rw [h, div_zero] at hre
    exact (Real.exp_pos _).ne' hre.symm
  exact ⟨hnz, hint, hre⟩
