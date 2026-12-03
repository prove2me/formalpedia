-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P02.monotone_inverse_limits
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:12:14.879922+00:00
-- url     : https://prove2.me/submissions/aa27a98e-ce71-4a19-9e9c-e7b49ccfb6da

import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

open Filter
noncomputable section
set_option autoImplicit false

private def p2mCInv (g : ℝ → ℝ) (e : ℝ) : EReal :=
  sSup {r : EReal | ∃ R : ℝ, g R ≤ e ∧ r = (R : EReal)}

private def p2mCConstraint (a : ℕ → ℝ) (e : ℝ) (strict : Bool) : Prop :=
  if strict then liminf (fun n => (a n : EReal)) atTop < (e : EReal)
  else limsup (fun n => (a n : EReal)) atTop ≤ (e : EReal)

private def p2mCInverseRate (g : ℕ → ℝ → ℝ) (e : ℝ) (strict : Bool) : EReal :=
  sSup {v : EReal | ∃ a : ℕ → ℝ, p2mCConstraint a e strict ∧
    v = liminf (fun n => p2mCInv (g n) (a n)) atTop}

private def p2mCThresholdRate (g : ℕ → ℝ → ℝ) (e : ℝ) (strict : Bool) : EReal :=
  sSup {r : EReal | ∃ R : ℝ, p2mCConstraint (fun n => g n R) e strict ∧
    r = (R : EReal)}

private theorem p2mC_le_inv (g : ℝ → ℝ) (a R : ℝ) (h : g R ≤ a) :
    (R : EReal) ≤ p2mCInv g a := by
  exact le_sSup ⟨R, h, rfl⟩

private theorem p2mC_lt_inv (g : ℝ → ℝ) (hg : Monotone g) (a R : ℝ)
    (h : (R : EReal) < p2mCInv g a) : g R ≤ a := by
  by_contra hn
  have hbound : p2mCInv g a ≤ (R : EReal) := by
    apply sSup_le
    rintro x ⟨S, hS, rfl⟩
    apply EReal.coe_le_coe_iff.mpr
    exact le_of_not_gt (fun hRS => hn ((hg hRS.le).trans hS))
  exact (not_lt_of_ge hbound) h

private theorem p2mC_constraint_mono (a b : ℕ → ℝ) (e : ℝ) (strict : Bool)
    (hab : ∀ᶠ n in atTop, a n ≤ b n) (hb : p2mCConstraint b e strict) :
    p2mCConstraint a e strict := by
  have hab' : ∀ᶠ n in atTop, (a n : EReal) ≤ (b n : EReal) :=
    hab.mono (fun n hn => EReal.coe_le_coe hn)
  cases strict with
  | false =>
    change limsup (fun n => (b n : EReal)) atTop ≤ (e : EReal) at hb
    change limsup (fun n => (a n : EReal)) atTop ≤ (e : EReal)
    exact (limsup_le_limsup hab').trans hb
  | true =>
    change liminf (fun n => (b n : EReal)) atTop < (e : EReal) at hb
    change liminf (fun n => (a n : EReal)) atTop < (e : EReal)
    exact lt_of_le_of_lt (liminf_le_liminf hab') hb

private theorem p2mC_rates_eq (g : ℕ → ℝ → ℝ) (hg : ∀ n, Monotone (g n))
    (e : ℝ) (strict : Bool) :
    p2mCInverseRate g e strict = p2mCThresholdRate g e strict := by
  apply le_antisymm
  · apply sSup_le
    rintro v ⟨a, ha, rfl⟩
    by_contra hn
    have hlt : p2mCThresholdRate g e strict <
        liminf (fun n => p2mCInv (g n) (a n)) atTop := lt_of_not_ge hn
    obtain ⟨R, hTR, hRv⟩ := EReal.exists_between_coe_real hlt
    have hev : ∀ᶠ n in atTop, (R : EReal) < p2mCInv (g n) (a n) :=
      eventually_lt_of_lt_liminf hRv
    have hga : ∀ᶠ n in atTop, g n R ≤ a n :=
      hev.mono (fun n hn => p2mC_lt_inv (g n) (hg n) (a n) R hn)
    have hc : p2mCConstraint (fun n => g n R) e strict :=
      p2mC_constraint_mono (fun n => g n R) a e strict hga ha
    have hRle : (R : EReal) ≤ p2mCThresholdRate g e strict :=
      le_sSup ⟨R, hc, rfl⟩
    exact (not_le_of_gt hTR) hRle
  · apply sSup_le
    rintro r ⟨R, hR, rfl⟩
    have hlim : (R : EReal) ≤
        liminf (fun n => p2mCInv (g n) (g n R)) atTop := by
      apply le_liminf_of_le (by isBoundedDefault)
      exact Filter.Eventually.of_forall (fun n => p2mC_le_inv (g n) (g n R) R le_rfl)
    have hrate : liminf (fun n => p2mCInv (g n) (g n R)) atTop ≤
        p2mCInverseRate g e strict :=
      le_sSup ⟨(fun n => g n R), hR, rfl⟩
    exact hlim.trans hrate

theorem solution (g : ℕ → ℝ → ℝ) (hg : ∀ n, Monotone (g n)) (e : ℝ) :
    p2mCInverseRate g e false = p2mCThresholdRate g e false ∧
    p2mCInverseRate g e true = p2mCThresholdRate g e true := by
  exact ⟨p2mC_rates_eq g hg e false, p2mC_rates_eq g hg e true⟩
