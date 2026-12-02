-- Prove2me | solution 1 for MIBF.Balanced.full_lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:10:54.34831+00:00
-- url     : https://prove2.me/submissions/177f9a59-d669-4c00-bc3d-c7cb8242bd18

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.Ring

set_option autoImplicit false

private noncomputable def ent (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2
private noncomputable def entInv (h : ℝ) : ℝ :=
  sInf {v : ℝ | 0 ≤ v ∧ v ≤ 1 / 2 ∧ h ≤ ent v}
private noncomputable def odds (v : ℝ) : ℝ := Real.log ((1 - v) / v) / Real.log 2
private noncomputable def eta (h : ℝ) : ℝ :=
  if h = 1 then 0 else (1 - 2 * entInv h) * odds (entInv h)
private noncomputable def contact (z h : ℝ) : ℝ :=
  sInf {v : ℝ | 0 < v ∧ v < 1 / 2 ∧ z * ent v = h * (1 - 2 * v)}
private noncomputable def radial (z h : ℝ) : ℝ :=
  if z = 0 then 0 else z * odds (contact z h)
private noncomputable def phi (m h : ℝ) : ℝ := eta h - radial |1 - 2 * m| h
private noncomputable def interiorCost (u v : ℝ) : ℝ :=
  (v - u) * (odds u - odds v) / 2
private noncomputable def kappa (u w : ℝ) : ℝ :=
  interiorCost u w - radial |u - w| ((ent u + ent w) / 2)
private noncomputable def kappaEnt (e1 e2 : ℝ) : ℝ :=
  kappa (entInv e1) (entInv e2)
private noncomputable def rphi (mu mw eu ew : ℝ) : ℝ :=
  phi ((mu + mw) / 2) ((eu + ew) / 2) - phi mu eu / 2 - phi mw ew / 2
private noncomputable def pureGap (mu mw eu ew : ℝ) : ℝ :=
  radial |mw - mu| ((eu + ew) / 2) + kappaEnt eu ew - rphi mu mw eu ew
private def Moment (mu mw eu ew : ℝ) : Prop :=
  0 ≤ mu ∧ mu ≤ 1 ∧ 0 ≤ mw ∧ mw ≤ 1 ∧ 0 ≤ eu ∧ eu ≤ ent mu ∧ 0 ≤ ew ∧ ew ≤ ent mw

private theorem normal_form (mu mw eu ew : ℝ) :
    pureGap mu mw eu ew =
      radial |mw - mu| ((eu + ew) / 2) + radial |1 - mu - mw| ((eu + ew) / 2) +
      kappaEnt eu ew - eta ((eu + ew) / 2) + phi mu eu / 2 + phi mw ew / 2 := by
  unfold pureGap rphi
  rw [show phi ((mu + mw) / 2) ((eu + ew) / 2) =
    eta ((eu + ew) / 2) - radial |1 - mu - mw| ((eu + ew) / 2) by
      unfold phi
      congr 2
      ring]
  ring

private theorem phi_reflection (m e : ℝ) : phi (1 - m) e = phi m e := by
  unfold phi
  rw [show 1 - 2 * (1 - m) = -(1 - 2 * m) by ring, abs_neg]

/-- Reflecting either mean exchanges the two radial terms of the pure gap. -/
theorem solution (mu mw eu ew : ℝ) (_hM : Moment mu mw eu ew)
    (_heu : 0 < eu) (_hew : 0 < ew) :
    pureGap (1 - mu) mw eu ew = pureGap mu mw eu ew ∧
      pureGap mu (1 - mw) eu ew = pureGap mu mw eu ew := by
  constructor
  · rw [normal_form, normal_form, phi_reflection]
    rw [show mw - (1 - mu) = -(1 - mu - mw) by ring, abs_neg]
    rw [show 1 - (1 - mu) - mw = -(mw - mu) by ring, abs_neg]
    ring
  · rw [normal_form, normal_form, phi_reflection]
    rw [show 1 - mw - mu = 1 - mu - mw by ring]
    rw [show 1 - mu - (1 - mw) = mw - mu by ring]
    ring

#print axioms solution
