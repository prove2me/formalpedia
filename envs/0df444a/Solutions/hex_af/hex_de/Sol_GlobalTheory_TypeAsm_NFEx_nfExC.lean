-- Prove2me | solution 1 for GlobalTheory.TypeAsm.NFEx.nfExC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:54:10.939718+00:00
-- url     : https://prove2.me/submissions/40b147bc-0afa-4702-885c-cad448c5027e

import Mathlib
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PerRowC
import Definitions.hex_96.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsInvLower
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_d7.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelevantSetZeroGNotIdentity
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
import Definitions.hex_34.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellFin
import Definitions.hex_96.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedNormalFormRelevantTermProof
import Theorems.hex_c6.hex_79.Thm_GlobalTheory_TypeAsm_NFEx_decomp
import Theorems.hex_1f.hex_66.Thm_GlobalTheory_TypeAsm_NFEx_zhat_eq
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_cc.hex_72.Thm_Formalism_L2_SG_KappaOffDiagonal_exists_nfFull_of_relevant_of_G_eq_zero
import Theorems.hex_bc.hex_22.Thm_Formalism_L2_SG_KappaOffDiagonal_index_eq_normalForm
import Theorems.hex_25.hex_e0.Thm_Formalism_L2_SG_KappaOffDiagonal_relRepC
import Theorems.hex_a5.hex_d7.Thm_Formalism_L2_SG_KappaOffDiagonal_relevantSet_zeroG_not_identity
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_42.hex_b7.Thm_Formalism_MainNotions_BridgeLemma_cell_bruhat
import Theorems.hex_9d.hex_0c.Thm_Formalism_MainNotions_BridgeLemma_cell_geom
import Theorems.hex_6c.hex_a5.Thm_Formalism_MainNotions_BridgeLemma_cell_inv
import Theorems.hex_41.hex_7b.Thm_Formalism_MainNotions_BridgeLemma_cell_mono
import Theorems.hex_a4.hex_55.Thm_Formalism_MainNotions_BridgeLemma_cell_of_matRel
import Theorems.hex_d6.hex_54.Thm_Formalism_MainNotions_BridgeLemma_cell_point
import Theorems.hex_c2.hex_ba.Thm_Formalism_MainNotions_BridgeLemma_cell_sign
import Theorems.hex_7d.hex_55.Thm_Formalism_MainNotions_BridgeLemma_tie_Tu_pos
import Theorems.hex_5f.hex_14.Thm_Formalism_MainNotions_BridgeLemma_tie_aniso
import Theorems.hex_0e.hex_07.Thm_Formalism_MainNotions_BridgeLemma_tie_trace
import Theorems.hex_58.hex_84.Thm_Formalism_MainNotions_KappaEndpoints_nf_Dl
import Theorems.hex_6b.hex_e5.Thm_Formalism_MainNotions_KappaEndpoints_nf_pos
import Theorems.hex_9b.hex_c7.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_posX
import Theorems.hex_59.hex_95.Thm_Formalism_MainNotions_LocalModelPeriodLattices_decomp
import Theorems.hex_5d.hex_5e.Thm_GlobalTheory_DegCnt_RatNormal_exists_nf
import Theorems.hex_cb.hex_96.Thm_P2M_Formalism_MainNotions_BridgeLemma_tie_Dl_eq__d13a5a252e5e
import Theorems.hex_35.hex_52.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_zhat_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.NFEx
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.MainNotions.S.Cnt
  Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.KappaEndpoints Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TypeAsm.NFEx
theorem _root_.solution (hHost : HostC) : NFExC := by
  intro D large₂ X Y u hStd t ht
  obtain ⟨hr, hG, -⟩ := relevantSet_zeroG_not_identity ht
  obtain ⟨j, hj, c, hN⟩ := exists_nfFull_of_relevant_of_G_eq_zero Y t hr hG
  have hjT := index_eq_normalForm t hN
  have hH := hHost D large₂ hStd
  obtain ⟨hrel, -⟩ := relRepC D X Y u u t hr hG
  have hTu := tie_Tu_pos D u
  have hj' : j ≤ D.R.rS + 1 := hj.trans (Nat.le_succ _)
  have geo := cell_geom D.host.F D.host.E (hS D) D.R.rS _ _ (lf D (X.Fu u)).fl (frq X t.rep).fl (tie_trace D.sp.cm)
    (tie_aniso D _ hTu (lf D (X.Fu u))) (tie_aniso D _ hTu (frq X t.rep)) hrel
  have hDG : Formalism.MainNotions.S.Dl (lf D (X.Fu u)).fl (frq X t.rep).fl j ≠ 0 := by
    rw [nf_Dl _ _ (fixedFlag_level_ne_zero D u) (nf_T_ne D u) j hj']
    exact star_ne_zero.2 hN.2.2.1
  obtain ⟨p, hp⟩ := cell_of_matRel cell_inv cell_sign cell_bruhat cell_mono cell_point hj'
    ((Formalism.MainNotions.S.Zhat (lf D (X.Fu u)).fl (frq X t.rep).fl).submatrix (Fin.castLE hj') (Fin.castLE hj'))
    (by rw [← tie_Dl_eq']; exact hDG) (geo j hj' (Or.inl ⟨hj, hDG⟩))
  obtain ⟨A, B, h0, h1, hZ⟩ := decomp _ p hp
  obtain ⟨N, hNj, -, hNT, hN𝔡, hF, hF'⟩ := GlobalTheory.DegCnt.RatNormal.exists_nf D.host.E (VS D).V (HV D) hH.1 D.R.rS
    (F0 X u) (Ft t) j hj c (Tu D u) (dI D) (toPt p) (fun b => sgnR D.R.rS b) A B hN rfl rfl
    (fun σ => nf_pos _ _ (p_posX D _ hTu _) σ) hH.2.2.2.2.2.2.2.1 hH.2.2.2.2.2.2.2.2.1 h0 h1
    (by rw [zhat_eq t j hj']; exact hZ)
  exact ⟨N, ⟨hN𝔡, hF, hF'⟩, hNj.trans hjT.symm, hNT⟩
end GlobalTheory.TypeAsm.NFEx
