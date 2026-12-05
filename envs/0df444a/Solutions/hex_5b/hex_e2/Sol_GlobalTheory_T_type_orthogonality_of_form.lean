-- Prove2me | solution 1 for GlobalTheory.T.type_orthogonality_of_form
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:55:51.688866+00:00
-- url     : https://prove2.me/submissions/d94275ff-73c5-42f3-b298-9452dfa78135

import Mathlib
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthogonalityOfForm
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_94.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthogonalityOfFormStatement
import Theorems.hex_cf.hex_8e.Thm_GlobalTheory_ThetaExh_typeOrth_of_pin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
theorem solution : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : Pin hL D), ∀ i : D.nd.Loc, MtForm D P.M i → GlobalTheory.ThetaExh.TypeOrth D.nd D.naut i := by
  first | exact @GlobalTheory.ThetaExh.typeOrth_of_pin | exact GlobalTheory.ThetaExh.typeOrth_of_pin | (intros; apply GlobalTheory.ThetaExh.typeOrth_of_pin <;> assumption)
