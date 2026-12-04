-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.genusMassAt_one_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:33:19.427427+00:00
-- url     : https://prove2.me/submissions/10aca7ff-68a3-4853-b882-710b6eaa8820

import Definitions.hex_e5.hex_ac.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UJClassFin
import Definitions.hex_f4.hex_01.Def_Formalism_PeriodIntegrals_UJClassMassAlt
import Definitions.hex_49.hex_ce.Def_Formalism_PeriodIntegrals_MassRankOne
import Definitions.hex_53.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteDimensionalOfOrtho
import Definitions.hex_7a.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassZero
import Definitions.hex_9a.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassSteps
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassItems
import Theorems.hex_62.hex_16.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_isIntegralLat_of_unimod
import Theorems.hex_d0.hex_de.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_isPosDef_of_sig
import Theorems.hex_fa.hex_fc.Thm_Formalism_HermitianLattices_Ext_L3_stdForm_isSymm
import Theorems.hex_70.hex_c2.Thm_Formalism_HermitianLattices_Ext_L3_stdLat_isOrtho
import Theorems.hex_f6.hex_1c.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_rank_eq
import Theorems.hex_28.hex_bf.Thm_Formalism_MainNotions_BridgeLemma_rank_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution (hR : PI.MassRankOne.MassRankOne) (D : D7) : GenusMassAt D 1 := by
  intro W hW hsig hrk
  unfold massI
  exact hR D.host.E D.sp.cm.cmUnram W.V (Fin 1 → D.host.E) W.hT (stdForm D.host.E 1) W.L0
    (stdLat D.host.E 1) W.herm (isPosDef_of_sig D W hW hsig) (W.rank_eq.trans hrk) W.standardTuple_isLattice
    (isIntegralLat_of_unimod W) (Formalism.HermitianLattices.Ext.L3.stdForm_isSymm D.host.E 1)
    (Formalism.HermitianLattices.Ext.L3.stdLat_isOrtho D.host.E 1)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
