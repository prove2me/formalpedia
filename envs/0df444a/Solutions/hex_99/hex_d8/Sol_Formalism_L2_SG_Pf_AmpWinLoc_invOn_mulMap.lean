-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AmpWinLoc.invOn_mulMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:51:13.36881+00:00
-- url     : https://prove2.me/submissions/1da42dba-2179-4f2e-a24a-d33131fd497f

import Mathlib
import Definitions.hex_1d.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorAll
import Definitions.hex_ce.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BaseOfCore
import Definitions.hex_90.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2SGPhiOfNeZeroAndLtInfty
import Definitions.hex_9b.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinLoc
import Theorems.hex_c5.hex_fc.Thm_Formalism_L2_SG_Pf_AmpWinLoc_eT_emb
import Theorems.hex_8c.hex_6e.Thm_Formalism_L2_SG_Pf_AmpWinLoc_muNB_haarB
import Theorems.hex_37.hex_34.Thm_Formalism_L2_SG_Pf_AmpWinLoc_map_mulMap
import Theorems.hex_31.hex_1b.Thm_Formalism_L2_SG_Pf_BaseOf_muS_loc
import Theorems.hex_be.hex_fe.Thm_Formalism_L2_SG_Pf_Choice_Tr_pos
import Theorems.hex_16.hex_66.Thm_Formalism_L2_SG_Pf_LocF_local_dictionary_all
import Theorems.hex_67.hex_dd.Thm_Formalism_L2_SG_Pf_WuBL_theta_pos
import Theorems.hex_4a.hex_38.Thm_Formalism_L2_SG_Pf_WuDec_NHloc_eq
import Theorems.hex_14.hex_df.Thm_Formalism_L2_SG_Pf_zTr
import Theorems.hex_7e.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_Tr_pos
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_26.hex_1c.Thm_P2M_Formalism_L2_SG_Pf_Choice_n_eq__f352f3dbb958


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.QuantumDeterminants
  Formalism.L2.SG.Pf.Choice
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AmpWinLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ) (u : D.what₂.Word) (τ : D.what₂.Tau)
namespace Formalism.L2.SG.Pf.AmpWinLoc
theorem _root_.solution : QPK.InvOn (QPK.mulMap (muNl C τ (vOf X τ)) (muHl C u τ (vOf X τ)))
    (QPK.prodSet (Formalism.L2.SG.Pf.WuDec.Nloc X u (vOf X τ)) (Formalism.L2.SG.Pf.WuDec.Hfix X u (vOf X τ))) := by
  obtain ⟨h1, h2, hg, -⟩ := C.isT τ
  obtain ⟨hz, hTz⟩ := Formalism.L2.SG.Pf.zTr C u τ
  have hT : 0 < Tz D.R.k D.R.rS (zB X (C.Qi τ) u τ) := by rw [hTz]; exact Tr_pos D u
  obtain ⟨μS, hμS, hmap⟩ := Formalism.L2.SG.Pf.BaseOf.muS_loc (n_eq' X) (X.B.I.ε (vOf X τ)) h1 h2 hg hz hT
    (C.muW_haar u τ) (C.muW_one u τ) (muNB_haarB (D := D) (Formalism.L2.SG.Pf.WuBL.theta_pos C u τ))
  have he := eT_emb C τ (vOf X τ)
  have hmap' : μS.map (eT C τ (vOf X τ)) = Mb C u τ := hmap
  have heq : QPK.mulMap (muNl C τ (vOf X τ)) (muHl C u τ (vOf X τ)) = μS := by
    rw [← he.comap_map (QPK.mulMap _ _), ← he.comap_map μS, map_mulMap, hmap']
  have hset : {γ : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)) | Formalism.L2.SG.RealObj.trG (C.Q τ) (C.Qi τ) γ ∈
      Sset D.R.k D.R.rS (zB X (C.Qi τ) u τ)} =
      QPK.prodSet (Formalism.L2.SG.Pf.WuDec.Nloc X u (vOf X τ)) (Formalism.L2.SG.Pf.WuDec.Hfix X u (vOf X τ)) := by
    ext γ
    rw [Set.mem_setOf_eq, Formalism.L2.SG.Pf.LocF.local_dictionary_all D X θ C u τ γ, Formalism.L2.SG.Pf.WuDec.NHloc_eq]
  rw [heq, ← hset]
  exact hμS
end Formalism.L2.SG.Pf.AmpWinLoc
