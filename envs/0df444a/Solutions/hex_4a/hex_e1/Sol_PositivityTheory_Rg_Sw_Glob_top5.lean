-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.top5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T00:35:02.881946+00:00
-- url     : https://prove2.me/submissions/106ad042-9ca9-4fa3-b7bc-ddfbfa5d865c

import Definitions.hex_f9.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_VanishTop2
import Definitions.hex_d7.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocInstTop
import Definitions.hex_63.hex_e2.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_Top4
import Theorems.hex_ac.hex_3b.Thm_PositivityTheory_Rg_Sw_Glob_locInst_of_away
import Theorems.hex_d0.hex_77.Thm_PositivityTheory_Rg_Sw_Glob_tensMem
import Theorems.hex_9e.hex_f1.Thm_PositivityTheory_Rg_Sw_Glob_top3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
namespace PositivityTheory.Rg.Sw.Glob
theorem _root_.solution (hLF : LocFact) (hAA : AwayAct) (hLC : LieComm) (hDO : DerivOne) (hId : GIdil) (hC : PositivityTheory.PfSWUS.CoefND) :
    ∀ D n V ψ χ θ μ ω H l s ν Φ, PositivityTheory.PfSWUS.Std D n V ψ χ θ μ ω H l s ν Φ → PositivityTheory.PfSWUS.InRange V n → 1 ≤ n →
      ∀ g, GlobalTheory.Cont.HolValueAt (PositivityTheory.PfSWUS.eis ω H Φ g) (GlobalTheory.StdUnn.s0 V n) (GlobalTheory.StdUnn.thetaInt ω ν Φ g) :=
  top3 hLF hAA (locInst_of_away hAA tensMem) hLC hDO hId hC
end PositivityTheory.Rg.Sw.Glob
