-- Prove2me | solution 1 for Formalism.L2.SG.NormCut.inclE_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:56:22.70419+00:00
-- url     : https://prove2.me/submissions/85be8094-6051-4d4b-ac52-f6b62a02cecb

import Mathlib
import Definitions.hex_50.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianModuleBetaCongruence
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
import Theorems.hex_35.hex_8f.Thm_Formalism_L2_SG_Pf_unitaryCongruence_inclE_mem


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
theorem _root_.solution (ξ : 𝓞 D.host.E) :
    Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) (X.ιE.symm (ξ : D.host.E)) ∈ IntAf X.B.I.F X.B.I.E := by
  refine inclE_mem X.B.I ?_
  have hint : IsIntegral ℤ (X.ιE.symm (ξ : D.host.E)) := by
    have := (ξ.2 : IsIntegral ℤ (ξ : D.host.E))
    exact this.map (X.ιE.symm.toRingHom.toIntAlgHom)
  exact ⟨⟨_, hint⟩, rfl⟩
end Formalism.L2.SG.NormCut
