-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ZsVolLat.conj_ddPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:47.145354+00:00
-- url     : https://prove2.me/submissions/783cd702-7852-485b-91f0-c958db10fe41

import Definitions.hex_4e.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZsVolFS
import Definitions.hex_a8.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FrameShapeHolds
import Theorems.hex_99.hex_bc.Thm_Formalism_HermitianLatticeCounting_P_IntegralityLocalGlobal_locGlob
import Theorems.hex_f9.hex_33.Thm_Formalism_L2_SG_Pf_StabIntSh_locGlob
import Theorems.hex_93.hex_7e.Thm_Formalism_L2_SG_Pf_StabIntSh_locMem_conj
import Theorems.hex_8c.hex_c9.Thm_Formalism_L2_SG_Pf_StabIntSh_shapeNZ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ZsVolLat
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Matrix
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.ZsVolLat
theorem _root_.solution (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hA : ∀ p, Agree δ M p) {k : ℕ} (hk : k ≤ D.R.rS) {x : D.host.E} (hx : x ∈ Formalism.L2.SG.Pf.StabIntSh.ddPow D k) :
    D.conjF x ∈ Formalism.L2.SG.Pf.StabIntSh.ddPow D k := by
  have hLG := Formalism.L2.SG.Pf.StabIntSh.locGlob (D := D)
  have hne := (Formalism.L2.SG.Pf.StabIntSh.shapeNZ (D := D)).1 k
  exact (hLG _ hne _).1 fun p => Formalism.L2.SG.Pf.StabIntSh.locMem_conj δ M hA p hk ((hLG _ hne _).2 hx p)
end Formalism.L2.SG.Pf.ZsVolLat
