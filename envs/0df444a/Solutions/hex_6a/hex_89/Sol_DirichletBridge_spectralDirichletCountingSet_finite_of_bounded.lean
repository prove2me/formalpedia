-- Prove2me | solution 1 for DirichletBridge.spectralDirichletCountingSet_finite_of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:48:41.909856+00:00
-- url     : https://prove2.me/submissions/e518e258-2c79-4c32-ac11-ef560d40ab0d

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_51.hex_33.Thm_DirichletBridge_spectralDirichletEigenvalue_tendsto_atTop

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Filter
open scoped Topology
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ)
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) (E : ℝ) :
    (countingSet (spectralDirichletEigenvalue Ω hbdd) E).Finite := by
  have hev := (spectralDirichletEigenvalue_tendsto_atTop Ω hopen hne hbdd).eventually
    (eventually_gt_atTop E)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  apply (Set.finite_Iio N).subset
  intro j hj
  by_contra hjN
  exact (not_lt_of_ge hj.2) (hN j (Nat.le_of_not_gt hjN))
end DirichletBridge
