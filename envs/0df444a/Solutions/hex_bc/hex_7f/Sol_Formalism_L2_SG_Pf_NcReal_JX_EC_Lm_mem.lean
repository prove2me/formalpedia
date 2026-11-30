-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.EC.Lm_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T14:24:31.910161+00:00
-- url     : https://prove2.me/submissions/a679d365-a814-441f-b939-ab24fd1ec224

import Definitions.hex_57.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXEC
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_c5.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXECPfA
import Theorems.hex_5b.hex_bd.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_chart_filtration_one
import Theorems.hex_be.hex_db.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_Lm_adj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.EC
open Formalism.QuantumDeterminants WlocSk.NB
open Formalism.MainNotions.BridgeCSB (Fil lieN adjH adjH_apply dg)
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.NcReal.JX.EC
theorem _root_.solution (t : (CI k r → ℂ) × (Fin r → ℝ)) : Lm t ∈ lieN k r := ⟨chart_filtration_one t, Lm_adj t⟩
end Formalism.L2.SG.Pf.NcReal.JX.EC
