-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.limSelf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:08:54.666914+00:00
-- url     : https://prove2.me/submissions/941bb5bc-c1e5-43b9-a662-efc820c24b21

import Definitions.hex_a9.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelf
import Definitions.hex_f6.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCartSelfSt
import Definitions.hex_68.hex_10.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLimTy
import Definitions.hex_c8.hex_78.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLimSelf
import Theorems.hex_cb.hex_05.Thm_Formalism_L2_FormalSeriesBounds_FBChart_rawSelf_exlg
import Theorems.hex_47.hex_f7.Thm_Formalism_L2_FormalSeriesBounds_FBChart_rawSelf_lgex
import Theorems.hex_91.hex_6e.Thm_Formalism_L2_FormalSeriesBounds_FBChart_self_chart_exp_constantCoeff
import Theorems.hex_58.hex_6f.Thm_Formalism_L2_FormalSeriesBounds_FBChart_self_chart_log_constantCoeff
import Theorems.hex_eb.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_LimTy_lim_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : LimSelfSt := by
  unfold LimSelfSt AllSelf
  intro C _ _ V O _ _ dd Y d _ I0 _ p g x x' hx hlim
  exact LimTy.lim_mem (Y.rawSelf p) V.l_prime.two_le
    (fun i => FBChart.self_chart_log_constantCoeff (Y := Y) (p := p) i)
    (fun i => FBChart.self_chart_exp_constantCoeff (Y := Y) (p := p) i)
    (fun i => FBChart.rawSelf_lgex (Y := Y) (p := p) i)
    (fun i => FBChart.rawSelf_exlg (Y := Y) (p := p) i)
    g x x' hx hlim
end Formalism.L2.FormalSeriesBounds
