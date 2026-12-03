-- Prove2me | solution 1 for Formalism.L2.SG.NormCut.ncong_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:23:52.253539+00:00
-- url     : https://prove2.me/submissions/a58d0f23-49f2-4f6d-8406-47ef6a6539f5

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeviColsPf
import Definitions.hex_07.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PhaseAtPf
import Theorems.hex_c0.hex_c2.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SE
import Theorems.hex_57.hex_3d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SR
import Theorems.hex_4a.hex_11.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mul_id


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
theorem _root_.solution {x y : X.B.I.Gf} (hx : x ∈ X.B.I.Kset) (hnx : NCong X x) (hny : NCong X y) :
    NCong X (x * y) := by
  obtain ⟨hx1, hx2⟩ := hnx
  obtain ⟨hy1, hy2⟩ := hny
  refine ⟨fun a => ?_, ?_⟩
  · rw [mul_id]
    refine Submodule.add_mem _ ?_ (hx1 a)
    apply SE (hx := hx) (hc := hx1)
    exact hy1 a
  · rw [mul_id]
    refine Submodule.add_mem _ ?_ hx2
    apply SR (hx := hx) (hc := hx1)
    exact hy2
end Formalism.L2.SG.NormCut
