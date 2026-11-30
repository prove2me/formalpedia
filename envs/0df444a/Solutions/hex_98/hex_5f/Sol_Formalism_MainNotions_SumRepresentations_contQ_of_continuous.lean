-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.contQ_of_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:29:50.927578+00:00
-- url     : https://prove2.me/submissions/b5d27851-8b0d-460f-a34c-f97196fb4172

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_ab.hex_00.Thm_Formalism_MainNotions_SumRepresentations_continuous_iotaOQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc)
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution {a : ℕ} (ρ : G H.E N.Om →* GL (Fin a) (N.O i))
    (h : Continuous (fun g => ((ρ g : GL (Fin a) (N.O i)) : Matrix (Fin a) (Fin a) (N.O i)))) :
    At.ContQ N i (mapRep (iotaOQ N A i) ρ) :=
  h.matrix_map (continuous_iotaOQ N A i)
end Formalism.MainNotions.SumRepresentations
