-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Rig.tendsto_val_locU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:58:13.720789+00:00
-- url     : https://prove2.me/submissions/ea9bb2d0-e05b-4724-9b8c-331aaa169e80

import Mathlib
import Definitions.hex_72.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_SplitSatPre
import Definitions.hex_0d.hex_11.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_ResidualRigidity_SphLocProd
import Definitions.hex_51.hex_47.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_UnramB
import Definitions.hex_7f.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_SplitSph
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehDataUnique
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedOfSphericalVectorDictionary
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_23.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfIsCompAlongSplit
import Definitions.hex_65.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_LRSplit
import Theorems.hex_8b.hex_1f.Thm_PositivityTheory_Rg_BcB_F_Rig_tendsto_finAdele
import Theorems.hex_16.hex_a2.Thm_PositivityTheory_Rg_BcB_F_Rig_eventually_under_ne
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_43.hex_56.Thm_GlobalTheory_HeightCounting_Blocks_FrobFam_congr
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_8a.hex_7a.Thm_GlobalTheory_RowPar_FrobFam_congr
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_ae.hex_12.Thm_GlobalTheory_UnramDict_cLoc_entry_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rig
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.F.Rig
theorem _root_.solution (x : HeightOneSpectrum (𝓞 E) → UA E n) (hx : ∀ w, x w ∈ locU n w)
    (hK : ∀ w, cLoc w (x w) ∈ GlobalTheory.LFun.KGL w n) :
    Tendsto (fun w => (((x w : UA E n) : GA E n) : Matrix (Fin n) (Fin n) (Ad E))) cofinite (𝓝 1) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have h1 : ∀ w, ((((x w : UA E n) : GA E n) : Matrix (Fin n) (Fin n) (Ad E)) i j).1 =
      ((1 : Matrix (Fin n) (Fin n) (Ad E)) i j).1 := fun w => by
    have a := congrArg (fun g : GL (Fin n) (Cinf E) => (g : Matrix (Fin n) (Fin n) (Cinf E)) i j)
      (MonoidHom.mem_ker.1 (Subgroup.mem_inf.1 (hx w)).1)
    have b := congrArg (fun g : GL (Fin n) (Cinf E) => (g : Matrix (Fin n) (Fin n) (Cinf E)) i j)
      (map_one (cInf (E := E) (n := n)))
    exact (infEq E).symm.injective (a.trans b.symm)
  have h2 : Tendsto (fun w => ((((x w : UA E n) : GA E n) : Matrix (Fin n) (Fin n) (Ad E)) i j).2) cofinite
      (𝓝 ((1 : Matrix (Fin n) (Fin n) (Ad E)) i j).2) := by
    refine tendsto_finAdele _ _ (fun w u => GlobalTheory.UnramDict.cLoc_entry_mem (hx w) (hK w) u i j)
      (fun u => GlobalTheory.UnramDict.cLoc_entry_mem (one_mem (locU n u)) (by rw [map_one]; exact one_mem _) u i j)
      fun u => ?_
    filter_upwards [eventually_under_ne u] with w hw
    have a := congrArg (fun g : GL (Fin n) (u.adicCompletion E) => (g : Matrix (Fin n) (Fin n) (u.adicCompletion E)) i j)
      (MonoidHom.mem_ker.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 (hx w)).2 u) hw))
    have b := congrArg (fun g : GL (Fin n) (u.adicCompletion E) => (g : Matrix (Fin n) (Fin n) (u.adicCompletion E)) i j)
      (map_one (cLoc (E := E) (n := n) u))
    exact a.trans b.symm
  exact ((tendsto_const_nhds (x := ((1 : Matrix (Fin n) (Fin n) (Ad E)) i j).1)).congr
    fun w => (h1 w).symm).prodMk_nhds h2
end PositivityTheory.Rg.BcB.F.Rig
