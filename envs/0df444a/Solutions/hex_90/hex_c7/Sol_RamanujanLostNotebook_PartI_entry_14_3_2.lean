-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_14_3_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:07:35.07159+00:00
-- url     : https://prove2.me/submissions/acb2f3c2-cd96-4e81-bcc1-1f0fa7ea36c4

import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_18.hex_46.Def_RNotes_PartI_Chapter14_Entry_14_3_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_14_3_2`

Title: Two-point integral for the signed psi ratio.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Entry 14.3.2, p. 315.
Follows from: only in part, from `RNotes.PartI.Chapter14.Entry_14_3_2.entry_14_3_2`. Proves the statement def RNotes.PartI.Chapter14.entry_14_3_2: exists F with F' = phi(q)^2 phi(q^3)^2 / q and q^(1/4) psi(-q^3)/psi(-q) = exp(F(q)/4); the node's two-point form follows by FTC. Confidence medium-high.
Difference: the node states the identity between two points q and q₀ in (0,1); rnote proves an indefinite-integral form `∃ F : ℂ → ℂ, (∀ q, 0<q<1 → HasDerivAt F (integrand) q) ∧ ∀ q, 0<q<1 → LHS = exp(±F q / c)`, so the two-point form needs F(q) - F(q₀) = ∫_{q₀}^q (fundamental theorem of calculus, using continuity of the integrand on (0,1))
Difference: the node adds conjuncts absent from rnote: `(thetaPsi (-q)).re ≠ 0` at q and q₀, and `IntervalIntegrable` of phi(t)^2 phi(t^3)^2 / t on q₀..q (rnote gives nonvanishing only implicitly through the division; no integrability conjunct)
Difference: the rnote statement is an equation in `ℂ` with `Complex.exp` of a complex interval integral and complex `phi`/`psi`; the node is real: `.re` of the theta values, `Real.exp`, and a real interval integral
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI

private theorem e1432_phi (z : ℂ) :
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

private theorem e1432_psi (z : ℂ) :
    RNotes.PartI.Chapter14.psi z = thetaPsi z := rfl

private theorem e1432_phi_real (x : ℝ) :
    thetaPhi (x : ℂ) = ((thetaPhi (x : ℂ)).re : ℂ) := by
  have h : thetaPhi (x : ℂ) =
      ((∑' n : ℤ, (x ^ (n.natAbs ^ 2)) : ℝ) : ℂ) := by
    simp only [thetaPhi, Complex.ofReal_tsum, Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

private theorem e1432_psi_real (x : ℝ) :
    thetaPsi (x : ℂ) = ((thetaPsi (x : ℂ)).re : ℂ) := by
  have h : thetaPsi (x : ℂ) =
      ((∑' n : ℕ, (x ^ (n * (n + 1) / 2)) : ℝ) : ℂ) := by
    simp only [thetaPsi, Complex.ofReal_tsum, Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

private theorem e1432_le_sq (n : ℕ) : n ≤ n ^ 2 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [pow_two]
    calc
      n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * n := Nat.mul_le_mul_left n (by omega)

-- A bilateral geometric majorant, uniformly on a closed disk.
private theorem e1432_phi_cont {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {s : Set ℝ} {f : ℝ → ℂ} (hf : Continuous f)
    (hb : ∀ t ∈ s, ‖f t‖ ≤ r) :
    ContinuousOn (fun t => thetaPhi (f t)) s := by
  have hs : Summable (fun n : ℕ => r ^ n) :=
    summable_geometric_of_lt_one hr0 hr1
  have hmajor : Summable (fun n : ℤ => r ^ n.natAbs) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa using hs
  unfold thetaPhi
  apply continuousOn_tsum (u := fun n : ℤ => r ^ n.natAbs)
  · intro n
    exact (hf.pow (n.natAbs ^ 2)).continuousOn
  · exact hmajor
  · intro n t ht
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hb t ht) _).trans
      (pow_le_pow_of_le_one hr0 hr1.le (e1432_le_sq n.natAbs))

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q q₀ : ℝ) (h0 : 0 < q) (h1 : q < 1) (h00 : 0 < q₀) (h01 : q₀ < 1) :
    (thetaPsi (-(q : ℂ))).re ≠ 0 ∧
    (thetaPsi (-(q₀ : ℂ))).re ≠ 0 ∧
    IntervalIntegrable (fun t : ℝ => (thetaPhi (t : ℂ)).re ^ 2 * (thetaPhi ((t : ℂ) ^ 3)).re ^ 2 / t) MeasureTheory.volume q₀ q ∧
    Real.rpow q (1 / 4 : ℝ) * (thetaPsi (-(q : ℂ) ^ 3)).re /
      (thetaPsi (-(q : ℂ))).re =
      Real.rpow q₀ (1 / 4 : ℝ) * (thetaPsi (-(q₀ : ℂ) ^ 3)).re /
        (thetaPsi (-(q₀ : ℂ))).re *
        Real.exp ((1 / 4 : ℝ) * ∫ t in q₀..q, (thetaPhi (t : ℂ)).re ^ 2 * (thetaPhi ((t : ℂ) ^ 3)).re ^ 2 / t) := by
  let g : ℝ → ℝ := fun t =>
    (thetaPhi (t : ℂ)).re ^ 2 * (thetaPhi ((t : ℂ) ^ 3)).re ^ 2 / t
  let A : ℝ → ℝ := fun t =>
    Real.rpow t (1 / 4 : ℝ) * (thetaPsi (-(t : ℂ) ^ 3)).re /
      (thetaPsi (-(t : ℂ))).re
  let r : ℝ := max q₀ q
  have hr0 : 0 ≤ r := h0.le.trans (le_max_right _ _)
  have hr1 : r < 1 := max_lt_iff.mpr ⟨h01, h1⟩
  have ht_bounds (t : ℝ) (ht : t ∈ Set.uIcc q₀ q) :
      0 < t ∧ t ≤ r := by
    change min q₀ q ≤ t ∧ t ≤ max q₀ q at ht
    exact ⟨(lt_min h00 h0).trans_le ht.1, ht.2⟩
  have hc1 : ContinuousOn (fun t : ℝ => thetaPhi (t : ℂ)) (Set.uIcc q₀ q) :=
    e1432_phi_cont hr0 hr1 Complex.continuous_ofReal (by
      intro t ht
      obtain ⟨ht0, htr⟩ := ht_bounds t ht
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      exact htr)
  have hc3 : ContinuousOn (fun t : ℝ => thetaPhi ((t : ℂ) ^ 3)) (Set.uIcc q₀ q) :=
    e1432_phi_cont hr0 hr1 (Complex.continuous_ofReal.pow 3) (by
      intro t ht
      obtain ⟨ht0, htr⟩ := ht_bounds t ht
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      calc
        t ^ 3 ≤ t ^ 1 :=
          pow_le_pow_of_le_one ht0.le (htr.trans hr1.le) (by decide : 1 ≤ 3)
        _ ≤ r := by simpa only [pow_one] using htr)
  have hgcont : ContinuousOn g (Set.uIcc q₀ q) := by
    dsimp only [g]
    exact (((Complex.continuous_re.comp_continuousOn' hc1).pow 2).mul
      ((Complex.continuous_re.comp_continuousOn' hc3).pow 2)).div
        continuous_id.continuousOn (fun t ht => (ht_bounds t ht).1.ne')
  have hint : IntervalIntegrable g MeasureTheory.volume q₀ q :=
    hgcont.intervalIntegrable
  have hintC : IntervalIntegrable (fun t : ℝ => (g t : ℂ)) MeasureTheory.volume q₀ q :=
    (Complex.continuous_ofReal.comp_continuousOn' hgcont).intervalIntegrable
  have hg (t : ℝ) :
      thetaPhi (t : ℂ) ^ 2 * thetaPhi ((t : ℂ) ^ 3) ^ 2 / (t : ℂ) =
        (g t : ℂ) := by
    have ht3 : thetaPhi ((t : ℂ) ^ 3) = ((thetaPhi ((t : ℂ) ^ 3)).re : ℂ) := by
      rw [← Complex.ofReal_pow t 3]
      exact e1432_phi_real (t ^ 3)
    dsimp only [g]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [← e1432_phi_real t, ← ht3]
  have hsource := RNotes.PartI.Chapter14.Entry_14_3_2.entry_14_3_2
  unfold RNotes.PartI.Chapter14.entry_14_3_2 at hsource
  obtain ⟨F, hderiv, hval⟩ := hsource
  have hgd : ∀ t ∈ Set.uIcc q₀ q,
      HasDerivAt (fun t : ℝ => F (t : ℂ)) (g t : ℂ) t := by
    intro t ht
    obtain ⟨ht0, htr⟩ := ht_bounds t ht
    have hd := (hderiv t ⟨ht0, htr.trans_lt hr1⟩).comp_ofReal
    simp only [e1432_phi] at hd
    rw [hg t] at hd
    exact hd
  have hI : ((∫ t in q₀..q, g t) : ℂ) = F (q : ℂ) - F (q₀ : ℂ) := by
    simpa only [intervalIntegral.integral_ofReal] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hgd hintC)
  have hA (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      (A t : ℂ) = Complex.exp (F (t : ℂ) / 4) := by
    have hh := hval t ⟨ht0, ht1⟩
    simp only [e1432_psi] at hh
    have hnum : thetaPsi (-(t : ℂ) ^ 3) =
        ((thetaPsi (-(t : ℂ) ^ 3)).re : ℂ) := by
      rw [← Complex.ofReal_pow t 3, ← Complex.ofReal_neg (t ^ 3)]
      exact e1432_psi_real (-(t ^ 3))
    have hden : thetaPsi (-(t : ℂ)) = ((thetaPsi (-(t : ℂ))).re : ℂ) := by
      simpa only [Complex.ofReal_neg] using e1432_psi_real (-t)
    rw [hnum, hden] at hh
    simpa only [A, Complex.ofReal_div, Complex.ofReal_mul] using hh
  have hnz (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      (thetaPsi (-(t : ℂ))).re ≠ 0 := by
    intro hz
    have hzA : A t = 0 := by
      dsimp only [A]
      rw [hz, div_zero]
    have hh := hA t ht0 ht1
    rw [hzA, Complex.ofReal_zero] at hh
    exact Complex.exp_ne_zero _ hh.symm
  have hstep : (A q : ℂ) =
      (A q₀ : ℂ) * Complex.exp (((1 : ℂ) / 4) * ((∫ t in q₀..q, g t) : ℂ)) := by
    rw [hA q h0 h1, hA q₀ h00 h01, hI, ← Complex.exp_add]
    congr 1 <;> ring
  have hreal : A q = A q₀ * Real.exp ((1 / 4 : ℝ) * ∫ t in q₀..q, g t) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, intervalIntegral.integral_ofReal] using hstep
  exact ⟨hnz q h0 h1, hnz q₀ h00 h01, hint, hreal⟩
