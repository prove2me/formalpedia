-- Prove2me | solution 1 for OAI.PiExponent.AdmissibleFormalInterpolation.formalShear_coeff_of_successor_top_support
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-16T17:02:07.143166+00:00
-- url     : https://prove2.me/submissions/8146b087-549c-4e58-b612-eafdf9f5d90c

import Definitions.hex_03.hex_bc.Def_OAI_NumberTheory_PiExponent_Approximation_DeterminantContradiction_CoreData
import Definitions.hex_76.hex_46.Def_OAI_PiExponent_AdmissibleFormalInterpolation
import Definitions.hex_a2.hex_f2.Def_OAI_PiExponent_FormalJetShear
import Theorems.hex_30.hex_de.Thm_OAI_PiExponent_AdmissibleFormalInterpolation_formalShear_coeff_eq_top_sum
import Theorems.hex_44.hex_a2.Thm_OAI_PiExponent_AdmissibleFormalInterpolation_formalShear_top_sum_eq_coeff

open scoped BigOperators
open OAI.PiExponent.AdmissibleFormalInterpolation

theorem solution
    {m : ℕ} (delta : Fin m → PowerSeries ℂ) (e : Fin (m + 1) →₀ ℕ)
    (P : MvPolynomial (Fin (m + 1)) ℂ)
    (hbound : ∀ a ∈ P.support, ∀ i : Fin m, a i.succ ≤ e i.succ)
    (htop : ∀ a ∈ P.support, (∀ i : Fin m, a i.succ = e i.succ) → a = e) :
    MvPowerSeries.coeff e (formalShear delta P) =
      MvPolynomial.coeff e P *
        PowerSeries.coeff (e 0) ((PowerSeries.X : PowerSeries ℂ) ^ (e 0)) := by
  rw [OAI.PiExponent.AdmissibleFormalInterpolation.formalShear_coeff_eq_top_sum
    delta e P hbound]
  exact OAI.PiExponent.AdmissibleFormalInterpolation.formalShear_top_sum_eq_coeff
    e P htop
