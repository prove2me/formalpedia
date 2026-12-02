-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.zmC_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:12:29.860335+00:00
-- url     : https://prove2.me/submissions/5284948e-514b-4c1c-9fee-c827670c0c81

import Definitions.hex_c7.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealSpan
import Definitions.hex_66.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddLattice
import Theorems.hex_ea.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_gaugeExp_add_tb
import Theorems.hex_39.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_zmG_add
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2.ZM
theorem _root_.solution (hI : IsSplit P I) {s : (Fin 1 → Vsp X.dim) → ℂ} (hs : s ∈ X.Sec 1 1)
    {γ : Vsp X.dim} (hγ : γ ∈ X.L) (m : Fin (Module.finrank ℝ (IR I)) → ℤ)
    (hm : ∀ i, (Hf γ ((Ib hI i : IR I) : Vsp X.dim)).im = m i)
    (n : Fin (Module.finrank ℝ (IR I)) → ℤ) (v : Vsp X.dim) :
    zmC hI s n (v + γ) = (X.eps γ : ℂ) * Complex.exp (gaugeExp I γ v) * zmC hI s (n + m) v := by
  have hg : ∀ t : Fin (Module.finrank ℝ (IR I)) → ℝ,
      gaugeExp I γ (v + ∑ i, t i • ((Ib hI i : IR I) : Vsp X.dim)) =
        gaugeExp I γ v - 2 * Real.pi * Complex.I * ∑ i, ((m i : ℤ) : ℂ) * (t i : ℂ) := by
    intro t
    have h := gaugeExp_add_tb hI γ v t
    simp only [tb] at h
    simp only [h, hm, Complex.ofReal_intCast]
  have hN : ∀ t : Fin (Module.finrank ℝ (IR I)) → ℝ,
      ∑ i, (((n + m) i : ℤ) : ℂ) * (t i : ℂ) =
        ∑ i, ((n i : ℤ) : ℂ) * (t i : ℂ) + ∑ i, ((m i : ℤ) : ℂ) * (t i : ℂ) := by
    intro t
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  simp only [zmC]
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  try dsimp only
  have hv : v + γ + ∑ i, t i • ((Ib hI i : IR I) : Vsp X.dim) =
      (v + ∑ i, t i • ((Ib hI i : IR I) : Vsp X.dim)) + γ := by
    abel
  rw [hv, zmG_add hI hs hγ, hg t, hN t]
  simp only [mul_add, neg_add, Complex.exp_add, Complex.exp_neg, Complex.exp_sub]
  ring
end ReciprocityTheory.ChartRestriction.G.I2.ZM
