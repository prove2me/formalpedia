-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabIntSh.locMem_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:04:29.353689+00:00
-- url     : https://prove2.me/submissions/61b52480-3d07-41a4-88f8-8848152969b1

import Mathlib
import Definitions.hex_83.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfSk
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_f9.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfL
import Theorems.hex_7a.hex_3d.Thm_Formalism_L2_SG_Pf_StabIntSh_cj_cc
import Theorems.hex_b6.hex_a5.Thm_Formalism_L2_SG_Pf_StabIntSh_locMem_iff
import Theorems.hex_6a.hex_47.Thm_Formalism_L2_SG_Pf_LocFacts_lf_cj_mem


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
theorem _root_.solution {k : ℕ} (hk : k ≤ D.R.rS) {y : D.host.E} (h : LocMem D p (ddPow D k) y) :
    LocMem D p (ddPow D k) (D.conjF y) := by
  rw [locMem_iff δ M hA p hk] at *
  rw [← (D.s.atP p).cj_ιE, ← cj_cc δ M hA p, ← map_pow, ← map_mul]
  exact LocFacts.lf_cj_mem p _ h
end Formalism.L2.SG.Pf.StabIntSh
