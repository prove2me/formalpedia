-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.PrimesInProgressions.pnt_progressions_relative_weak
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:51:27.962594+00:00
-- url     : https://prove2.me/submissions/bece2681-4c02-459e-9341-067ca37c8aca

import Definitions.hex_87.hex_d7.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTFinal
import Definitions.hex_8c.hex_41.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MSqFinal
import Definitions.hex_c1.hex_40.Def_Formalism_GL3MeanSquares_PrimePairOfPrimeNumberTheoremInProgressions
import Definitions.hex_00.hex_93.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTBridge
import Theorems.hex_20.hex_9d.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_pnt_progressions_relative_iff
import Theorems.hex_7f.hex_9d.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_pnt_progressions_relative_weak_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.PrimesInProgressions
namespace Formalism.HermitianLattices.Ext.PrimesInProgressions
theorem _root_.solution : Formalism.HermitianLattices.PrimeNumberTheoremConsequences.PNTAPRelW := pnt_progressions_relative_iff.1 pnt_progressions_relative_weak_holds
end Formalism.HermitianLattices.Ext.PrimesInProgressions
