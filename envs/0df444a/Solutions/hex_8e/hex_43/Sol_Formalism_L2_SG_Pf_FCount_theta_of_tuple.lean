-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FCount.theta_of_tuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:03:09.102615+00:00
-- url     : https://prove2.me/submissions/88efe1f1-b52f-4437-8db0-a012a4f28ef6

import Definitions.hex_1c.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCount
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
import Definitions.hex_8e.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCountTh
import Theorems.hex_5d.hex_64.Thm_Formalism_L2_SG_Pf_FCount_mem_kkOrb_self
import Theorems.hex_1f.hex_89.Thm_Formalism_L2_SG_Pf_FCount_thL_inv
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_a1.hex_21.Thm_Formalism_L2_SG_Pf_FCount_ptT_eq
import Theorems.hex_a4.hex_b4.Thm_Formalism_L2_SG_Pf_PCount_mem_kkOrb_self
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.PCount
open Classical ValuativeRel
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp)
variable (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u))
  (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
namespace Formalism.L2.SG.Pf.FCount
theorem _root_.solution : ThOfTup M δ u u' F0 what₂ := by
  intro hN hrows hRel γ w hγ Z hZ hloc
  funext p
  have hpt := ptT_eq hN hrows hγ (hRel γ w hγ)
  show thL M δ (D.mem u).A.T (D.mem u').A.T p (ptT γ) (CntLocal.ZZP (M := M) δ u u' p (zT γ)) =
    thL M δ (D.mem u).A.T (D.mem u').A.T p w (CntLocal.ZZP (M := M) δ u u' p Z)
  rw [hpt]
  have hl : kkOrb M p (CntLocal.ZZP (M := M) δ u u' p (zT γ) * sgnP p) =
      kkOrb M p (CntLocal.ZZP (M := M) δ u u' p Z * sgnP p) := congrFun hloc p
  have hmem : CntLocal.ZZP (M := M) δ u u' p Z * sgnP p ∈
      kkOrb M p (CntLocal.ZZP (M := M) δ u u' p (zT γ) * sgnP p) := by
    rw [hl]
    exact mem_kkOrb_self M p _
  rw [← thL_inv M δ _ _ p w _ _ hmem,
    thL_inv M δ _ _ p w _ _ (mem_kkOrb_self M p (CntLocal.ZZP (M := M) δ u u' p Z * sgnP p))]
end Formalism.L2.SG.Pf.FCount
