-- Prove2me | solution 1 for UpperTheory.V.Z.Tf.Orb.locUnit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:50:34.156811+00:00
-- url     : https://prove2.me/submissions/2dd152ab-ce60-491e-98c8-bef17d9366ae

import Definitions.hex_da.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_BrMain
import Definitions.hex_f0.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_LocHeckeInert
import Definitions.hex_a8.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_LocUnit
import Theorems.hex_b8.hex_07.Thm_UpperTheory_V_Z_Tf_Orb_placeUniq_holds
import Theorems.hex_93.hex_f7.Thm_UpperTheory_V_Z_Tf_Orb_placeUnit_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Automorphic GroundTheory.Global GroundTheory.Global.SemiLocal PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.GM
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Tf UpperTheory.V.Z.Tf.Orb
namespace UpperTheory.V.Z.Tf.Orb
theorem _root_.solution (hU : PositivityTheory.Rg.Tf.Loc.BCFLUnit) (hS : UnitSplit) : LocUnit := by
  intro F E _ _ _ _ _ _ σ hσ hp n hn v hu
  by_cases h : Split E v
  · exact hS F E σ hσ hp n hn v h
  · obtain ⟨w, hw⟩ := placeUniq_holds F E hp v h
    exact placeUnit_holds hU F E σ hσ v w hw (hu w) n
end UpperTheory.V.Z.Tf.Orb
