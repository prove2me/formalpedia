-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocF.locFactor_of_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:28:25.333888+00:00
-- url     : https://prove2.me/submissions/0f926a7b-bcbf-47ef-a0f2-2ec065da7785

import Mathlib
import Definitions.hex_92.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocScalarPf
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniqGen
import Definitions.hex_fb.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuBesselLoc
import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4f.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorPf
import Theorems.hex_4c.hex_ed.Thm_Formalism_L2_SG_Pf_LocF_w_smooth
import Theorems.hex_01.hex_52.Thm_Formalism_L2_SG_Pf_LocF_muS_haar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open scoped InnerProductSpace ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocF
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
namespace Formalism.L2.SG.Pf.LocF
theorem _root_.solution (C : Choice X θ) (hC : ContClause C) (hE : EquivClause C) (hR : ReprodClause C)
    (hL : L2ChoiceCondition C) : LocFactor C :=
  fun u τ => ⟨w_smooth C τ, (X.low (vOf X τ)).1, muS_haar C u τ, hC u τ, hE u τ, hR u τ, (hL u τ).1, (hL u τ).2⟩
end Formalism.L2.SG.Pf.LocF
