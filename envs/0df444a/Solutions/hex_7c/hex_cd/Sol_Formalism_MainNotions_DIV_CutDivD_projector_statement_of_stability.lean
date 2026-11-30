-- Prove2me | solution 1 for Formalism.MainNotions.DIV.CutDivD.projector_statement_of_stability
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:36:35.60444+00:00
-- url     : https://prove2.me/submissions/c9c0cee4-054d-4114-8d20-7abfd383999e

import Mathlib
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_ce.hex_3d.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ProjectorStatementOfIntegrality
import Definitions.hex_34.hex_2b.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_LocalAdditiveCharacterExpansion
import Definitions.hex_69.hex_c7.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutDivD
import Theorems.hex_59.hex_a2.Thm_Formalism_MainNotions_DIV_projector_statement_of_integrality
import Theorems.hex_c9.hex_65.Thm_Formalism_MainNotions_IntegralHeckeForms_idempotent_scaled_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.CutDivD
open Finset
open Finset
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV.CutDivD
theorem _root_.solution (D : D7) (hS : ThetaNormsAndLinks.SupLatticeGroupStable D) : PDVN.ConjugationNormInvariance D :=
  Formalism.MainNotions.DIV.projector_statement_of_integrality D (fun i b => IntegralHeckeForms.idempotent_scaled_integral D i b) hS
end Formalism.MainNotions.DIV.CutDivD
