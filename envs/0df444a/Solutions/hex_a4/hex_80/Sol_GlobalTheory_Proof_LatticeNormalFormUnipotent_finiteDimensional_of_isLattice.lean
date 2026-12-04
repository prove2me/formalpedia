-- Prove2me | solution 1 for GlobalTheory.Proof.LatticeNormalFormUnipotent.finiteDimensional_of_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:28:28.782642+00:00
-- url     : https://prove2.me/submissions/89f9ec25-18c6-438d-a75f-039062937cd5

import Mathlib
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormUnipotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.LatticeNormalFormUnipotent
open GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect Module
variable {O F Y : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F]
  [IsFractionRing O F] [AddCommGroup Y] [Module F Y] [Module O Y] [IsScalarTower O F Y] {c : ℕ}
omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
namespace GlobalTheory.Proof.LatticeNormalFormUnipotent
theorem _root_.solution (Λ : Submodule O Y) [hΛ : Submodule.IsLattice F Λ] :
    FiniteDimensional F Y := by
  obtain ⟨s, hs⟩ := hΛ.fg
  refine ⟨⟨s, ?_⟩⟩
  rw [← hΛ.span_eq_top, ← hs, Submodule.span_span_of_tower]
end GlobalTheory.Proof.LatticeNormalFormUnipotent
