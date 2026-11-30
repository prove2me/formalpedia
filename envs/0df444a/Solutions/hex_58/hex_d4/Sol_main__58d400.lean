-- Prove2me | solution 1 for main
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:25:48.242612+00:00
-- url     : https://prove2.me/submissions/dabd2132-0dc7-4c44-bdc5-bcaec8ce8508

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_50.hex_4d.Thm_DirichletBridge_strict_polya_spectral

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
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
noncomputable section
noncomputable section
noncomputable section
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hsc : SimplyConnectedSpace Ω) (j : ℕ) (hj : 1 ≤ j) :
    4 * Real.pi * j < (MeasureTheory.volume Ω).toReal *
      DirichletBridge.spectralDirichletEigenvalue Ω hbdd j :=
  DirichletBridge.strict_polya_spectral Ω hopen hbdd hsc j hj
