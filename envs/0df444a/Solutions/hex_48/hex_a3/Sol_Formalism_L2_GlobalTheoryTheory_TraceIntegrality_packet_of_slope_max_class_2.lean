-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.packet_of_slope_max_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T06:40:23.307476+00:00
-- url     : https://prove2.me/submissions/df16eb44-cbde-4e89-b75d-a0d10933a63b

import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_50.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ThirdPropositionOfClass
import Theorems.hex_fe.hex_bd.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Link6F_of_class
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (h : ∀ D, SlopeMaxClass D) : KudlaFamilyOfMinkowskiTransference :=
  packet_of_third_proposition (Link6F_of_class h)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
