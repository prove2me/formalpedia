-- Prove2me | solution 1 for IsHelmholtzOn.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:32:25.029755+00:00
-- url     : https://prove2.me/submissions/c64c3f79-404f-4278-9fc5-5f840bb9eaf1

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
namespace IsHelmholtzOn
theorem _root_.solution {k : ℝ} {φ : ℂ → ℂ} {Ω Ω' : Set ℂ} (h : IsHelmholtzOn k φ Ω)
    (hΩ : Ω' ⊆ Ω) : IsHelmholtzOn k φ Ω' :=
  ⟨h.1.mono hΩ, fun z hz => h.2 z (hΩ hz)⟩
end IsHelmholtzOn
