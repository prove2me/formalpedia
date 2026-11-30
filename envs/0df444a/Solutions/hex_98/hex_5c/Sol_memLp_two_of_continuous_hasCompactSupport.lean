-- Prove2me | solution 1 for memLp_two_of_continuous_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:49:35.22613+00:00
-- url     : https://prove2.me/submissions/7938be86-7028-4d3c-937e-d5e4299d11ed

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    {g : ℂ → E} (hg : Continuous g) (hgc : HasCompactSupport g) : MemLp g 2 :=
  hg.memLp_of_hasCompactSupport hgc
