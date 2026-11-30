-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.positive_type_notation_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:08:58.234033+00:00
-- url     : https://prove2.me/submissions/d98548b7-b064-4458-b3ba-dbf54bd1cc82

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (I : AutInst) {e : I.Gf → ℂ} (hp : I.IsPosType e) : Formalism.HermitianLatticeCounting.S7.IsPosType e := by
  intro s c
  have h := hp s.card (fun i => ((s.equivFin.symm i : s) : I.Gf)) (fun i => c ((s.equivFin.symm i : s) : I.Gf))
  have e1 : ∀ F : I.Gf → ℂ, ∑ i : Fin s.card, F ((s.equivFin.symm i : s) : I.Gf) = ∑ x ∈ s, F x := by
    intro F
    rw [Equiv.sum_comp s.equivFin.symm (fun x : s => F (x : I.Gf))]
    exact Finset.sum_coe_sort s F
  rw [e1 (fun x => ∑ j : Fin s.card, star (c x) * c ((s.equivFin.symm j : s) : I.Gf) *
    e (x⁻¹ * ((s.equivFin.symm j : s) : I.Gf)))] at h
  refine le_of_le_of_eq h (Finset.sum_congr rfl fun x _ => ?_)
  exact e1 (fun y => star (c x) * c y * e (x⁻¹ * y))
end Formalism.MainNotions.BridgeLemma
