-- Prove2me | solution 1 for GlobalTheory.T.equal_volume_on_objects
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:17:25.07868+00:00
-- url     : https://prove2.me/submissions/bbc0bb46-f739-45a8-a14f-baa420100504

import Mathlib
import Definitions.hex_87.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualVolumeOnObjects
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_49.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualVolumeOnObjectsStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun _ _ A _ _ _ => EqVol A := by
  first | exact @GlobalTheory.EqVolObj.eqVol_onObj | exact GlobalTheory.EqVolObj.eqVol_onObj | (intros; apply GlobalTheory.EqVolObj.eqVol_onObj <;> assumption)
end _root_.GlobalTheory.T
