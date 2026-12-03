-- Prove2me | solution 1 for Formalism.L2.SG.NormCut.Z_pair_Mo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:25:13.984191+00:00
-- url     : https://prove2.me/submissions/e06d3a8f-9320-4a8b-9d3a-7a8113d53b10

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeviColsPf
import Definitions.hex_07.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PhaseAtPf
import Theorems.hex_c6.hex_46.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mL_Qs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.NormCut
theorem _root_.solution {w : VA X.B.I} (hw : w ∈ X.B.I.Lf) {S : Set (VA X.B.I)}
    (hS : ∀ s ∈ S, ZMod' X.B.I X.B.g (hA X.B.I w s)) :
    ∀ v ∈ Mo X.B.I X.B.g S, ZMod' X.B.I X.B.g (hA X.B.I w v) := by
  have hmL : mL X.B.I X.B.g ≤ Qs X.B.I X.B.g w := by
    apply mL_Qs
    exact hw
  have hle : Mo X.B.I X.B.g S ≤ Qs X.B.I X.B.g w :=
    sup_le (Submodule.span_le.mpr (fun s hs => hS s hs)) hmL
  exact fun v hv => hle hv
end Formalism.L2.SG.NormCut
