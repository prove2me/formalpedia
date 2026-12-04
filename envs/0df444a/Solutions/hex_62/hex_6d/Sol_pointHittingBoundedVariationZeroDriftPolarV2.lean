-- Prove2me | solution 1 for pointHittingBoundedVariationZeroDriftPolarV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:39:54.231228+00:00
-- url     : https://prove2.me/submissions/1c258fd1-f978-421e-9847-d6338277c9fe

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Theorems.hex_2e.hex_58.Thm_Kyprianou_Ch06_WorkerA_finiteActivityZeroDriftCP
import Theorems.hex_27.hex_04.Thm_Kyprianou_Ch07_Bridges_zeroDriftBVPointPolarity

open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (Psi : Real → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * Psi theta)) :
    sigma2 = 0 → ((∫⁻ z : ℝ in {z | |z| < 1}, ENNReal.ofReal |z| ∂Pi) < ⊤) → (b - ∫ z : ℝ in {z | |z| < 1}, z ∂Pi) = 0 → ¬ {x : ℝ | 0 < P {w : Omega | ∃ t : NNReal, 0 < t ∧ X t w = x}}.Nonempty := by
  intro hσ hBV hd
  have hs : {x : ℝ | |x| < 1} = Set.Ioo (-1) 1 := by
    ext x
    change |x| < (1:ℝ) ↔ (-1:ℝ) < x ∧ x < 1
    exact abs_lt
  have hinf : Pi Set.univ = ⊤ := by
    by_contra hfin
    apply hNonCompound
    apply Kyprianou.Ch06.WorkerA.finiteActivityZeroDriftCP P X hX b sigma2 Pi hTriplet
    · exact ⟨hσ,hs ▸ hBV⟩
    · exact hs ▸ hd
    · exact lt_top_iff_ne_top.mpr hfin
  have h := Kyprianou.Ch07.Bridges.zeroDriftBVPointPolarity P X b sigma2 Pi hX hTriplet hσ hBV hd hinf
  rintro ⟨x,hx⟩
  change 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x} at hx
  rw [h x] at hx
  exact (lt_irrefl _ hx)
