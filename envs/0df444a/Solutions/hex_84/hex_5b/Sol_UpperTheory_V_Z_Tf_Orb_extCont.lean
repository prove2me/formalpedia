-- Prove2me | solution 1 for UpperTheory.V.Z.Tf.Orb.extCont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:29:39.875464+00:00
-- url     : https://prove2.me/submissions/691619ab-f8ab-4587-ab5a-0753ee3cd9f0

import Definitions.hex_4b.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_QuotFubini
import Definitions.hex_42.hex_18.Def_GroundTheory_LocalFields_Unramified
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
import Definitions.hex_ff.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_ExtCont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel PositivityTheory.Rg.Tf.Loc
namespace UpperTheory.V.Z.Tf.Orb
theorem _root_.solution :
    UpperTheory.V.Z.Tf.Orb.ExtCont := by
  intro k _ _ _ _ E _ _ _ _ _ _ _
  let _ := GroundTheory.LocalField.nontriviallyNormedField k
  have := GroundTheory.LocalField.completeSpace_nontriviallyNormedField k
  have := GroundTheory.LocalField.t2Space_of_isNonarchimedeanLocalField E
  have h1 : Continuous (algebraMap k E) := (Algebra.linearMap k E).continuous_of_finiteDimensional
  have h2 : ∀ σ : E ≃ₐ[k] E, Continuous σ := fun σ => σ.toLinearMap.continuous_of_finiteDimensional
  refine ⟨h1, h2, fun n => ⟨?_, fun σ => ?_⟩⟩
  · exact Continuous.units_map ((algebraMap k E).mapMatrix (m := Fin n)).toMonoidHom (continuous_id.matrix_map h1)
  · exact Continuous.units_map ((σ.toAlgHom.toRingHom).mapMatrix (m := Fin n)).toMonoidHom (continuous_id.matrix_map (h2 σ))
end UpperTheory.V.Z.Tf.Orb
