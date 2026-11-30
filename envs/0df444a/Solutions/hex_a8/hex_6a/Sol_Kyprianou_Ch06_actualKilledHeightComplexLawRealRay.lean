-- Prove2me | solution 1 for Kyprianou.Ch06.actualKilledHeightComplexLawRealRay
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:47:18.222324+00:00
-- url     : https://prove2.me/submissions/bc68901d-6696-44c7-83a7-cf043609a27a

import Theorems.hex_2c.hex_76.Thm_Kyprianou_Ch06_realExponentOfNonnegativeExponential
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A complex killed ladder height law gives a real exponent on the nonnegative real ray. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (f : ℂ → ℂ)
    (hLaw : ∀ (t : NNReal) (beta : ℂ), 0 ≤ beta.re →
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℂ) else Complex.exp (-beta *
          (runningMaximum X (tau.untopD 0) w:ℂ)) ∂P) =
        Complex.exp (-((t:ℝ):ℂ)*f beta)) :
    ∀ q : ℝ, 0 ≤ q → f (q:ℂ) = ((f (q:ℂ)).re:ℂ) ∧
      ∀ t : NNReal, (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℝ) else Real.exp (-q *
          runningMaximum X (tau.untopD 0) w) ∂P) =
        Real.exp (-(t:ℝ)*(f (q:ℂ)).re) := by
  intro q hq
  let r (t : NNReal) (w : Omega) : ℝ :=
    let tau := inverseLocalTime L t w
    if tau = ⊤ then 0 else Real.exp (-q*runningMaximum X (tau.untopD 0) w)
  have he (t : NNReal) : Complex.exp (-((t:ℝ):ℂ)*f (q:ℂ)) =
      Complex.ofReal (∫ w, r t w ∂P) := by
    rw [← hLaw t (q:ℂ) (by simpa using hq)]
    have hI : (∫ w, (r t w : ℂ) ∂P) = Complex.ofReal (∫ w, r t w ∂P) :=
      integral_ofReal
    rw [← hI]
    apply integral_congr_ae
    filter_upwards with w
    dsimp [r]
    split_ifs
    · simp
    · rw [Complex.ofReal_exp]
      push_cast
      rfl
  have hp (t : NNReal) : 0 ≤ ∫ w, r t w ∂P := by
    apply integral_nonneg
    intro w
    dsimp [r]
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hReal := realExponentOfNonnegativeExponential (f (q:ℂ))
    (fun t => ⟨∫ w, r t w ∂P, hp t, he t⟩)
  refine ⟨hReal,fun t => ?_⟩
  have ht := he t
  rw [hReal, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp] at ht
  exact Complex.ofReal_injective ht.symm
