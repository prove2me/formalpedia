-- Prove2me | solution 1 for riemann_mapping
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:05.344598+00:00
-- url     : https://prove2.me/submissions/78c2136c-a7a9-482c-a45d-0191b332a986

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_49.hex_86.Thm_riemann_mapping_theorem


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω) (hsc : SimplyConnectedSpace Ω)
    (hne : Ω ≠ Set.univ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ Set.InjOn G (ball 0 1) ∧
      G '' ball 0 1 = Ω :=
  riemann_mapping_theorem Ω hopen hne
