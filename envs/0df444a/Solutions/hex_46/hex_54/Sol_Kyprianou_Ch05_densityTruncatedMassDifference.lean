-- Prove2me | solution 1 for Kyprianou.Ch05.densityTruncatedMassDifference
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:27:50.651931+00:00
-- url     : https://prove2.me/submissions/ea5c4a42-988e-4b20-b5c3-2608863bd8a2

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Theorems.hex_f9.hex_db.Thm_Kyprianou_Ch05_densityIntervalMassDifference
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped ENNReal
set_option autoImplicit false

/-- Deleting the density below a positive threshold subtracts its fixed initial cumulative mass. -/
theorem solution (U : Measure Real) (u : Real → Real) (A x : Real)
    (hA : 0 ≤ A) (hx : A ≤ x)
    (hDensity : U = ((volume : Measure Real).restrict (Ici 0)).withDensity
      (fun z : Real => ENNReal.ofReal (u z)))
    (hfinite : ∀ b : Real, U (Icc 0 b) < ⊤) :
    let v := (Ioi A).indicator u
    let V := ((volume : Measure Real).restrict (Ici 0)).withDensity
      (fun z : Real => ENNReal.ofReal (v z))
    (cumulativePotential U x).toReal - (cumulativePotential U A).toReal =
      (cumulativePotential V x).toReal := by
  dsimp
  unfold cumulativePotential
  rw [densityIntervalMassDifference U A x hA hx (hfinite x)]
  rw [hDensity,withDensity_apply _ measurableSet_Ioc,withDensity_apply _ measurableSet_Icc]
  rw [Measure.restrict_restrict measurableSet_Ioc,Measure.restrict_restrict measurableSet_Icc]
  have h1 : Ioc A x ∩ Ici (0:Real) = Ioc A x :=
    inter_eq_left.mpr (fun _ hz => hA.trans hz.1.le)
  have h2 : Icc (0:Real) x ∩ Ici 0 = Icc 0 x :=
    inter_eq_left.mpr (fun _ hz => hz.1)
  rw [h1,h2]
  congr 1
  have he : (fun z : Real => ENNReal.ofReal ((Ioi A).indicator u z)) =
      (Ioi A).indicator (fun z : Real => ENNReal.ofReal (u z)) := by
    funext z
    by_cases hz : z ∈ Ioi A <;> simp [hz]
  rw [he,lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have hs : Ioi A ∩ Icc (0:Real) x = Ioc A x := by
    ext z
    simp only [mem_inter_iff,mem_Ioi,mem_Icc,mem_Ioc]
    exact ⟨fun hz => ⟨hz.1,hz.2.2⟩,fun hz => ⟨hz.1,hA.trans hz.1.le,hz.2⟩⟩
  rw [hs]
