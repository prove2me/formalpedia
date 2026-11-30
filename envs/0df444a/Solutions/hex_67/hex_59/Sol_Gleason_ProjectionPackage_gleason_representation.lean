-- Prove2me | solution 1 for Gleason.ProjectionPackage.gleason_representation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:20:53.513571+00:00
-- url     : https://prove2.me/submissions/34339d7f-10c5-418e-88f3-a3517c61590d

module
public import Definitions.hex_2b.hex_e6.Def_GleasonFinite_Gleason_Reduction
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Definitions.hex_27.hex_c1.Def_GleasonFinite_Gleason_Core
public import Theorems.hex_8c.hex_56.Thm_Gleason_coreLemma
public import Theorems.hex_d5.hex_78.Thm_Gleason_ProjectionPackage_gleason_representation_of_core


set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexOrder
open Gleason
variable {N : ℕ}
namespace Gleason
namespace ProjectionPackage
theorem _root_.solution (OP : ProjectionPackage N) (hN : 3 ≤ N) :
    ∃! ρ : Matrix (Fin N) (Fin N) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ∀ P, IsStarProjection P → OP.p P = ((ρ * P).trace).re :=
  OP.gleason_representation_of_core coreLemma hN
end ProjectionPackage
end Gleason
