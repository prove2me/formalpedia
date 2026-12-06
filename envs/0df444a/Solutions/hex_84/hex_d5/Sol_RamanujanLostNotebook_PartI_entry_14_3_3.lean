-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_14_3_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:07:37.129194+00:00
-- url     : https://prove2.me/submissions/f60ed4dd-7493-43b1-9f43-15b15631d251

import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_2e.hex_cc.Def_RNotes_PartI_Chapter14_Entry_14_3_3
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_14_3_3`

Title: Exponential integral for the signed-to-positive psi ratio.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Entry 14.3.3, p. 316.
Follows from: `RNotes.PartI.Chapter14.Entry_14_3_3.entry_14_3_3`. Proves the statement def RNotes.PartI.Chapter14.entry_14_3_3: psi(-q)/psi(q) = exp(-2 * integral_0^q psi(t^2)^4 dt) for 0<q<1; same mathematics, 0 sorry. Confidence high.
Difference: the rnote statement is an equation in `ℂ` with `Complex.exp` of a complex interval integral and complex `phi`/`psi`; the node is real: `.re` of the theta values, `Real.exp`, and a real interval integral
Difference: the node adds conjuncts absent from rnote: `(thetaPsi q).re ≠ 0` and `IntervalIntegrable` of psi(t^2)^4 on `0..q`
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI

private theorem e1433_psi (z : ℂ) :
    RNotes.PartI.Chapter14.psi z = thetaPsi z := rfl

-- At real arguments the totalized complex series is the cast of a real series.
private theorem e1433_psi_real (x : ℝ) :
    thetaPsi (x : ℂ) = ((thetaPsi (x : ℂ)).re : ℂ) := by
  have h : thetaPsi (x : ℂ) =
      ((∑' n : ℕ, (x ^ (n * (n + 1) / 2)) : ℝ) : ℂ) := by
    simp only [thetaPsi, Complex.ofReal_tsum, Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

private theorem e1433_le_tri (n : ℕ) : n ≤ n * (n + 1) / 2 := by
  by_cases hn : n = 0
  · simp [hn]
  · have hm : n * 2 ≤ n * (n + 1) :=
      Nat.mul_le_mul_left n (by omega)
    omega

-- The majorant q^n works simultaneously at every t in [0,q].
private theorem e1433_cont {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    ContinuousOn (fun t : ℝ => thetaPsi ((t : ℂ) ^ 2)) (Set.Icc 0 q) := by
  unfold thetaPsi
  apply continuousOn_tsum (u := fun n : ℕ => q ^ n)
  · intro n
    exact ((Complex.continuous_ofReal.pow 2).pow (n * (n + 1) / 2)).continuousOn
  · exact summable_geometric_of_lt_one hq hq1
  · intro n t ht
    have htq : t ^ 2 ≤ q := by
      calc
        t ^ 2 ≤ t ^ 1 :=
          pow_le_pow_of_le_one ht.1 (ht.2.trans hq1.le) (by decide : 1 ≤ 2)
        _ ≤ q := by simpa only [pow_one] using ht.2
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ t ^ 2) htq _).trans
      (pow_le_pow_of_le_one hq hq1.le (e1433_le_tri n))

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (thetaPsi (q : ℂ)).re ≠ 0 ∧
    IntervalIntegrable (fun t : ℝ => (thetaPsi ((t : ℂ) ^ 2)).re ^ 4) MeasureTheory.volume 0 q ∧
    (thetaPsi (-(q : ℂ))).re / (thetaPsi (q : ℂ)).re =
      Real.exp (-2 * ∫ t in (0 : ℝ)..q, (thetaPsi ((t : ℂ) ^ 2)).re ^ 4) := by
  let g : ℝ → ℝ := fun t => (thetaPsi ((t : ℂ) ^ 2)).re ^ 4
  have hc : ContinuousOn (fun t : ℝ => thetaPsi ((t : ℂ) ^ 2)) (Set.Icc 0 q) :=
    e1433_cont h0.le h1
  have hgcont : ContinuousOn g (Set.Icc 0 q) := by
    dsimp only [g]
    exact (Complex.continuous_re.comp_continuousOn' hc).pow 4
  have hint : IntervalIntegrable g MeasureTheory.volume 0 q :=
    ContinuousOn.intervalIntegrable_of_Icc h0.le hgcont
  have hg (t : ℝ) : thetaPsi ((t : ℂ) ^ 2) ^ 4 = (g t : ℂ) := by
    have ht : thetaPsi ((t : ℂ) ^ 2) = ((thetaPsi ((t : ℂ) ^ 2)).re : ℂ) := by
      simpa only [Complex.ofReal_pow] using e1433_psi_real (t ^ (2 : ℕ))
    dsimp only [g]
    rw [Complex.ofReal_pow, ← ht]
  have hI :
      (∫ t in (0 : ℝ)..q, (thetaPsi ((t : ℂ) ^ 2) ^ 4)) =
        Complex.ofReal (∫ t in (0 : ℝ)..q, g t) := by
    rw [← intervalIntegral.integral_ofReal (f := g)]
    apply intervalIntegral.integral_congr
    intro t ht
    exact hg t
  have hsrc := RNotes.PartI.Chapter14.Entry_14_3_3.entry_14_3_3
  unfold RNotes.PartI.Chapter14.entry_14_3_3 at hsrc
  have he :
      thetaPsi (-(q : ℂ)) / thetaPsi (q : ℂ) =
        Complex.exp (-2 * ∫ t in (0 : ℝ)..q, (thetaPsi ((t : ℂ) ^ 2) ^ 4)) := by
    simpa only [e1433_psi, Complex.ofReal_pow] using hsrc q ⟨h0, h1⟩
  have hnum : thetaPsi (-(q : ℂ)) = ((thetaPsi (-(q : ℂ))).re : ℂ) := by
    simpa only [Complex.ofReal_neg] using e1433_psi_real (-q)
  have hden := e1433_psi_real q
  rw [hI, hnum, hden] at he
  have hre : (thetaPsi (-(q : ℂ))).re / (thetaPsi (q : ℂ)).re =
      Real.exp (-2 * ∫ t in (0 : ℝ)..q, g t) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_ofNat] using he
  have hnz : (thetaPsi (q : ℂ)).re ≠ 0 := by
    intro hz
    rw [hz, div_zero] at hre
    exact (Real.exp_pos _).ne' hre.symm
  exact ⟨hnz, hint, hre⟩
