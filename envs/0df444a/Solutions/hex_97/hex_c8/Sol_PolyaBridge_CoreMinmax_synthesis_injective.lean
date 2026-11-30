-- Prove2me | solution 1 for PolyaBridge.CoreMinmax.synthesis_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:30:10.614924+00:00
-- url     : https://prove2.me/submissions/95b25f2f-3335-4500-afb5-7405bf12e469

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoreMinmax
open Set Filter Topology
open scoped InnerProductSpace
variable {V H : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PolyaBridge.CoreMinmax
theorem _root_.solution {n : ℕ} {u : Fin n → V} (hu : LinearIndependent ℝ u) :
    Function.Injective (synthesis u) :=
  hu.fintypeLinearCombination_injective
end PolyaBridge.CoreMinmax
