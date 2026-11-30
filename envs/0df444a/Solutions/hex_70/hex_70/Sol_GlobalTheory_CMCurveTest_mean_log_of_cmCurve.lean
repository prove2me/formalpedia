-- Prove2me | solution 1 for GlobalTheory.CMCurveTest.mean_log_of_cmCurve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:03:13.963306+00:00
-- url     : https://prove2.me/submissions/f36966ea-e6e2-4a5a-8ec1-ab93231239ac

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_15.hex_ba.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PrimeSpectrumDualEq
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_33.hex_11.Thm_GlobalTheory_LFunction_one_and_mean_log_eta
import Theorems.hex_13.hex_a6.Thm_GlobalTheory_cmCurve_hypotheses
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped UpperHalfPlane
open GlobalTheory GlobalTheory.CMCurveTest
namespace GlobalTheory.CMCurveTest
theorem _root_.solution (h : CMCurve) {d : ℕ} [NeZero d] (h7 : 7 ≤ d) (hs : Squarefree d) (h4 : d % 4 = 3)
    {χ : DirichletCharacter ℂ d} (hχ : IsKroneckerChar χ) :
    ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (P : Out.PolAV (Sp (𝓞 M))) (v : epsR (𝓞 M) ⟶ P.A)
      (n : (M →+* ℂ) → ℝ), P.g = 1 ∧ IsLieBasis ![v] ∧ (∀ s, 0 < n s) ∧
      (∀ s r, IsLieNormSq P v (s.comp (algebraMap (𝓞 M) M)) r ↔ r = n s) ∧
      (∃ (P' : Out.PolAV (Sp ℂ)) (φ : P'.A.left ⟶ P.A.left) (u : HolUnif P'.A P'.L P'.g) (c : ℂ),
        IsPolFibre ((algebraMap M ℂ).comp (algebraMap (𝓞 M) M)) P P' φ ∧ c ≠ 0 ∧
        ∀ z, z ∈ u.Λ ↔ ∃ a b : ℤ, z = fun _ => c * (a + b * ((1 + Complex.I * √d) / 2))) ∧
      ((-((∑ s, Real.log (n s)) / Module.finrank ℚ M) : ℝ) : ℂ) =
        (Real.eulerMascheroniConstant + Real.log (2 * Real.pi / √d) : ℝ) - deriv χ.LFunction 1 / χ.LFunction 1 := by
  obtain ⟨K, _, _, h2, hr, hD, ⟨σ⟩, hτ⟩ := cmCurve_hypotheses.2.2 d h7 hs h4
  obtain ⟨τ, hτ⟩ := hτ σ
  obtain ⟨M, _, w, P, v, hw, hg, hv, -, ha, hn, hb⟩ := h d h7 hs h4 K h2 hr
  choose n hn0 hn using hn
  obtain ⟨P', φ, -, u, -, -, -, hP, -⟩ := (hn (algebraMap M ℂ) _).2 rfl
  obtain ⟨c, hc, hl⟩ := ha P' φ hP u
  refine ⟨M, inferInstance, P, v, n, hg, hv, hn0, hn, ⟨P', φ, u, c, hP, hc, by simpa only [hw] using hl⟩, ?_⟩
  rw [hb n (fun s => (hn s _).2 rfl) σ τ hτ]
  have e := (LFunction_one_and_mean_log_eta h2 hD (by omega) hχ σ hτ).2
  have hh : (0 : ℝ) < classNumber K := by exact_mod_cast classNumber_pos K
  have hd : (0 : ℝ) < √d := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < d))
  have e1 : -((∑ C, -Real.log (4 * Real.pi * (τ C).im * ‖ModularForm.eta (τ C)‖ ^ 4)) / classNumber K) =
      Real.log (4 * Real.pi) + (∑ C, Real.log ((τ C).im * ‖ModularForm.eta (τ C)‖ ^ 4)) / classNumber K := by
    have : ∀ C, Real.log (4 * Real.pi * (τ C).im * ‖ModularForm.eta (τ C)‖ ^ 4) =
        Real.log (4 * Real.pi) + Real.log ((τ C).im * ‖ModularForm.eta (τ C)‖ ^ 4) := fun C => by
      rw [_root_.mul_assoc (4 * Real.pi), Real.log_mul (by positivity) (mul_ne_zero (τ C).im_ne_zero
        (pow_ne_zero _ (norm_ne_zero_iff.2 (ModularForm.eta_ne_zero (τ C).2))))]
    simp only [this, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show (Fintype.card (ClassGroup (𝓞 K)) : ℝ) = classNumber K from rfl]
    field_simp
  have e2 : Real.log (2 * Real.pi / √d) = Real.log (4 * Real.pi) - Real.log (2 * √d) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    norm_num
  rw [e1, Complex.ofReal_add, e, e2]
  push_cast
  ring
end GlobalTheory.CMCurveTest
