-- Prove2me | solution 1 for Formalism.MainNotions.TraceSpectra.restChain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:42:13.671725+00:00
-- url     : https://prove2.me/submissions/7bdade60-5b96-4744-a63c-09d91673ffab

import Definitions.hex_ce.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_MemSupportedOf
import Definitions.hex_f3.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_ValGen
import Definitions.hex_2a.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_PhMonomialMul
import Definitions.hex_c5.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_GeZSum
import Definitions.hex_2f.hex_65.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients
import Definitions.hex_bb.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation
import Theorems.hex_f7.hex_bc.Thm_Formalism_MainNotions_LetterSubstitution_compPh
import Theorems.hex_a1.hex_b2.Thm_Formalism_MainNotions_LetterSubstitution_fdigPh
import Theorems.hex_ca.hex_52.Thm_Formalism_MainNotions_LetterSubstitution_fdigSum
import Theorems.hex_3f.hex_0a.Thm_Formalism_MainNotions_LetterSubstitution_phMon
import Theorems.hex_68.hex_09.Thm_Formalism_MainNotions_LetterSubstitution_valNN
import Theorems.hex_94.hex_99.Thm_Formalism_MainNotions_TraceSpectra_restChain_of
import Theorems.hex_91.hex_a2.Thm_Formalism_MainNotions_TraceSpectra_valAeval
import Theorems.hex_35.hex_ce.Thm_Formalism_MainNotions_TraceSpectra_valFilt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.TraceSpectra
namespace Formalism.MainNotions.TraceSpectra
theorem _root_.solution : Formalism.MainNotions.PairMembershipBlocks.RestChain :=
  restChain_of valAeval valFilt Formalism.MainNotions.LetterSubstitution.valNN Formalism.MainNotions.LetterSubstitution.phMon Formalism.MainNotions.LetterSubstitution.compPh Formalism.MainNotions.LetterSubstitution.fdigPh
    Formalism.MainNotions.LetterSubstitution.fdigSum
end Formalism.MainNotions.TraceSpectra
