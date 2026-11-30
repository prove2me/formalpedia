-- Prove2me | solution 1 for DirichletBridge.inclusion_coeFn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:54:13.7929+00:00
-- url     : https://prove2.me/submissions/c9b9a553-cf5e-4bcf-828e-5922dd8b65ca

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (u : H01 Ω) :
    (inclusion Ω u : ℂ → ℝ) =ᵐ[volume.restrict Ω] value Ω u :=
  restrictL2_coeFn Ω (value Ω u)
end DirichletBridge
