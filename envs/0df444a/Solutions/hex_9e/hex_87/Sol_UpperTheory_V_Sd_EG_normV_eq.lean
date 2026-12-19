-- Prove2me | solution 1 for UpperTheory.V.Sd.EG.normV_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T14:43:21.522828+00:00
-- url     : https://prove2.me/submissions/34ed4b35-98a3-4b29-a609-a445dbe71540

import Definitions.hex_04.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolRep
import Definitions.hex_1d.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_SpanUnif
import Definitions.hex_6c.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ClosedHeckeCosets_HeckeIdealEnd
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual Polynomial UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.EG
namespace UpperTheory.V.Sd.EG
theorem _root_.solution (v : Pl ℚ) : normV v = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
end UpperTheory.V.Sd.EG
