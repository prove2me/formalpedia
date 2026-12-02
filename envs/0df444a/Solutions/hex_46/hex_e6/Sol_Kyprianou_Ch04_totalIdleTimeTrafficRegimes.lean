-- Prove2me | solution 1 for Kyprianou.Ch04.totalIdleTimeTrafficRegimes
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T11:11:37.434058+00:00
-- url     : https://prove2.me/submissions/c19aed2f-16c6-41c2-bc3e-6945392d6aec

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_2d.hex_e3.Thm_Kyprianou_Ch04_totalIdleTimeTrafficRegimesV2
open MeasureTheory AvramDividend.Classical Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Theorem 4.1 (p. 89), using the normalised positive-density coefficient d*Phi(0). -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega)
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (L : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (hBV : L.BoundedVariation)
    (hd : 0 < L.drift)
    (w : Real) (hw : 0 ≤ w) :
    let supX : NNReal → Omega → Real := fun t omega =>
      sSup ((fun s : NNReal => L.X s omega) '' Set.Iic t)
    let W : NNReal → Omega → Real := fun t omega =>
      max w (supX t omega) - L.X t omega
    let totalIdle : Omega → ENNReal := fun omega =>
      ∫⁻ t in Set.Ici (0 : Real),
        (if W (Real.toNNReal t) omega = 0 then (1 : ENNReal) else 0) ∂volume
    let rho : ENNReal :=
      (∫⁻ y : Real, ENNReal.ofReal (-y) ∂L.ν) /
        ENNReal.ofReal L.drift
    (rho > 1 →
      ∃ phi : Real,
        0 < phi ∧ L.ψ phi = 0 ∧
        (∀ theta : Real, 0 ≤ theta → L.ψ theta = 0 → theta ≤ phi) ∧
        (P {omega : Omega | totalIdle omega = 0}).toReal =
          1 - Real.exp (-phi * w) ∧
        (∀ x : Real, 0 ≤ x →
          (P {omega : Omega |
            0 < totalIdle omega ∧
            totalIdle omega ≤ ENNReal.ofReal x}).toReal =
              Real.exp (-phi * w) *
                (1 - Real.exp (-phi * L.drift * x)))) ∧
    (0 < rho → rho ≤ 1 →
      (P {omega : Omega | totalIdle omega = ⊤}).toReal = 1)  := by
  intro supX W totalIdle rho
  obtain ⟨hA, hB⟩ :=
    Kyprianou.Ch04.totalIdleTimeTrafficRegimesV2 P F L hBV hd w hw
  exact ⟨hA, fun _ hρ => hB hρ⟩
