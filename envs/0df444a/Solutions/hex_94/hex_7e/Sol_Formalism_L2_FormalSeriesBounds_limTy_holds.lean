-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.limTy_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:08:50.356235+00:00
-- url     : https://prove2.me/submissions/97c2a5fc-50a2-4330-84b0-aec75e0b75ea

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
import Definitions.hex_15.hex_95.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartFB
import Definitions.hex_68.hex_10.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLimTy
import Theorems.hex_eb.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_LimTy_lim_mem
import Theorems.hex_15.hex_95.Thm_Formalism_L2_FormalSeriesBounds_FBChart_chart_exp_constantCoeff
import Theorems.hex_ab.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_FBChart_chart_log_constantCoeff
import Theorems.hex_ba.hex_78.Thm_Formalism_L2_FormalSeriesBounds_FBChart_raw_exlg
import Theorems.hex_1f.hex_35.Thm_Formalism_L2_FormalSeriesBounds_FBChart_raw_lgex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ RowTiePE0
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : LimTySt := by
  unfold LimTySt AllFB
  intro C _ _ V O _ _ dd Y d _ I _ p g x x' hx hlim
  exact LimTy.lim_mem (Y.raw p) V.l_prime.two_le
    (fun i => FBChart.chart_log_constantCoeff (Y := Y) (p := p) i)
    (fun i => FBChart.chart_exp_constantCoeff (Y := Y) (p := p) i)
    (fun i => FBChart.raw_lgex (Y := Y) (p := p) i)
    (fun i => FBChart.raw_exlg (Y := Y) (p := p) i)
    g x x' hx hlim
end Formalism.L2.FormalSeriesBounds
