-- Prove2me | solution 1 for GlobalTheory.Mass.siegelMassRatio_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:06:20.44223+00:00
-- url     : https://prove2.me/submissions/d6fd2d30-e62f-4812-822e-73c9801d68c1

import Mathlib
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_7e.hex_f0.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LiStatOf
import Definitions.hex_b5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BinaryHermitianRepresents
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelMassRatioUnimodularDefinite
import Theorems.hex_11.hex_e1.Thm_Formalism_HermitianLattices_Ext_L3_liStat
import Theorems.hex_ce.hex_5c.Thm_Formalism_HermitianLattices_Ext_L3_siegelMassRatio_of_LI
import Theorems.hex_07.hex_37.Thm_GlobalTheory_Mass_binary_hermitian_represents


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mass
namespace GlobalTheory.Mass
theorem _root_.solution : Formalism.HermitianLatticesTheory.SiegelMassRatio :=
  Formalism.HermitianLattices.Ext.L3.siegelMassRatio_of_LI binary_hermitian_represents Formalism.HermitianLattices.Ext.L3.liStat
end GlobalTheory.Mass
