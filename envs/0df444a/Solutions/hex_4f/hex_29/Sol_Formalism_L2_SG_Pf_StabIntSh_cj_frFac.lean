-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabIntSh.cj_frFac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:37:01.882482+00:00
-- url     : https://prove2.me/submissions/ec446592-4369-483a-a9a5-353164ffdd8e

import Mathlib
import Definitions.hex_83.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfSk
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_f9.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfL
import Theorems.hex_cf.hex_b4.Thm_Formalism_L2_SG_Pf_StabIntSh_frFac_mul
import Theorems.hex_7a.hex_3d.Thm_Formalism_L2_SG_Pf_StabIntSh_cj_cc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
include δ M hA
namespace Formalism.L2.SG.Pf.StabIntSh
theorem _root_.solution (a : Fin (D.R.rS + 1)) : (D.s.atP p).cj (frFac δ p a) = frFac δ p a := by
  have h := frFac_mul δ M hA p a
  have h' : (D.s.atP p).cj (frFac δ p a) * cc δ p ^ (D.R.rS - a.val) = 1 := by
    rw [← cj_cc δ M hA p, ← map_pow, ← map_mul, h, map_one]
  calc (D.s.atP p).cj (frFac δ p a)
      = (D.s.atP p).cj (frFac δ p a) * (cc δ p ^ (D.R.rS - a.val) * frFac δ p a) := by
        rw [mul_comm (cc δ p ^ _), h, mul_one]
    _ = frFac δ p a := by rw [← mul_assoc, h', one_mul]
end Formalism.L2.SG.Pf.StabIntSh
