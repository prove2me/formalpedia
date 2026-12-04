-- Prove2me | solution 1 for P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_LinkThIndep_of_arith__e47eec9de283
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:38:56.880376+00:00
-- url     : https://prove2.me/submissions/54836421-6733-43ee-9377-12d335df8c40

import Mathlib
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_f2.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CanonicalTranslateJets
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Theorems.hex_68.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_self_dual_lattice
import Theorems.hex_64.hex_8c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_LinkThIndep_of_arith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution (hA : HfArithRec) : LinkThIndep :=
  LinkThIndep_of_arith hA self_dual_lattice
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
