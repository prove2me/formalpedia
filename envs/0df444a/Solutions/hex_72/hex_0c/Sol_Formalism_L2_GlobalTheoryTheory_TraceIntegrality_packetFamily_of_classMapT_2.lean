-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.packetFamily_of_classMapT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T06:39:02.862598+00:00
-- url     : https://prove2.me/submissions/41fdc302-8f82-4f1f-8b38-a2644ece33fc

import Definitions.hex_50.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ThirdPropositionOfClass
import Definitions.hex_bf.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockNExtCNu
import Definitions.hex_e4.hex_bc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MuMaxLeMon
import Definitions.hex_14.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ShortAtMeanLog
import Definitions.hex_82.hex_54.Def_Formalism_LocalToGlobal_Columns_MaxSlopeSummandOfFock
import Definitions.hex_1c.hex_81.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ThirdLinkOfArchimedean
import Theorems.hex_99.hex_2b.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_third_link_of_archimedean
import Theorems.hex_1f.hex_1c.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_packet_of_third_proposition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (h : ∀ D, ClassMapT D) : KudlaFamilyOfMinkowskiTransference := packet_of_third_proposition (third_link_of_archimedean h)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
