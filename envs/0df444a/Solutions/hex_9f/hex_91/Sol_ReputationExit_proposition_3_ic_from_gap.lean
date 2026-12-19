-- Prove2me | solution 1 for ReputationExit.proposition_3_ic_from_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:05:21.533017+00:00
-- url     : https://prove2.me/submissions/a4044529-bcbd-40c9-8a3c-52c1d6f5c291

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false



namespace ReputationExit.P3YAux

open Set

theorem static_bound_main {R Y : Type*} (E : Env R Y) (ρ vbar : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hv : 0 ≤ vbar)
    (hs : ∀ r ∈ E.resp (PMF.pure E.zero), 0 ≤ E.surv r E.zero ∧ E.surv r E.zero ≤ ρ)
    (hpay : ∀ r ∈ E.resp (PMF.pure E.zero), E.pay r E.zero ≤ E.surv r E.zero * vbar) :
    E.upperStatic 1 ≤ ρ * vbar / (1 - ρ) := by
  unfold Env.upperStatic Env.upperResp
  apply Real.sSup_le _ (div_nonneg (mul_nonneg hρ0 hv) (by linarith))
  rintro _ ⟨r, hr, rfl⟩
  show E.repeatedValue 1 r E.zero ≤ _
  unfold Env.repeatedValue
  obtain ⟨h0, h1⟩ := hs r hr
  have hp := hpay r hr
  rw [one_mul, div_le_div_iff₀ (by linarith) (by linarith)]
  have : E.pay r E.zero ≤ ρ * vbar := hp.trans (mul_le_mul_of_nonneg_right h1 hv)
  nlinarith [mul_le_mul_of_nonneg_right h1 hv]

theorem ic_main {R Y : Type*} (E : Env R Y) (cstar : E.C) (D : ℝ)
    (hsurv : ∀ β ∈ Icc (0 : ℝ) 1, ∀ r ∈ E.resp (E.binary β cstar),
      E.surv r cstar = E.surv r E.zero ∧ 0 < E.surv r E.zero)
    (hD : ∀ β ∈ Icc (0 : ℝ) 1, ∀ r ∈ E.resp (E.binary β cstar),
      E.pay r E.zero - E.pay r cstar ≤ E.surv r E.zero * D)
    (hgap : D < E.lowerStackelberg 1 - E.upperStatic 1) :
    E.StrictIC 1 cstar := by
  intro β hβ r hr
  obtain ⟨he, hpos⟩ := hsurv β hβ r hr
  have h := hD β hβ r hr
  rw [he]
  have : E.surv r E.zero * D < E.surv r E.zero * (E.lowerStackelberg 1 - E.upperStatic 1) :=
    mul_lt_mul_of_pos_left hgap hpos
  nlinarith

end ReputationExit.P3YAux


open Set ReputationExit in
theorem solution {R Y : Type*} (E : Env R Y) (cstar : E.C) (D : ℝ)
    (hsurv : ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ E.resp (E.binary β cstar),
      E.surv r cstar = E.surv r E.zero ∧ 0 < E.surv r E.zero)
    (hD : ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ E.resp (E.binary β cstar),
      E.pay r E.zero - E.pay r cstar ≤ E.surv r E.zero * D)
    (hgap : D < E.lowerStackelberg 1 - E.upperStatic 1) :
    E.StrictIC 1 cstar :=
  ReputationExit.P3YAux.ic_main E cstar D hsurv hD hgap
