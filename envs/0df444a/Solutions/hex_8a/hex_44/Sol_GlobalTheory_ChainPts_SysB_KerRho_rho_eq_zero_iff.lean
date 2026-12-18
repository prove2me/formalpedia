-- Prove2me | solution 1 for GlobalTheory.ChainPts.SysB.KerRho.rho_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T00:57:52.941342+00:00
-- url     : https://prove2.me/submissions/fb9293f3-660e-4534-8eef-ee1ae7471867

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_77.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeFiniteProjectiveReflexive
import Definitions.hex_b0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainExists
import Definitions.hex_82.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeNakayamaApproximation
import Definitions.hex_22.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfIsReflexive
import Definitions.hex_21.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapHodgeTate
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_4b.hex_f7.Thm_GlobalTheory_PerfdLat_ConstTate_mem_W
import Theorems.hex_9d.hex_aa.Thm_GlobalTheory_PerfdLat_FirstLattice_exact_seq
import Theorems.hex_36.hex_f0.Thm_GlobalTheory_PerfdLat_FirstLattice_isSMulRegular_of_isReflexive
import Theorems.hex_a4.hex_0a.Thm_GlobalTheory_PerfdLat_isSMulRegular_zeta_sub_one
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.GroupBplus (IsPropG TorsionMap dualVec EF_dualVec)
open GlobalTheory.RingChain (RChain IsOf)
open GlobalTheory.PDivGroup (muRoot omegaMap tateMap dualHom dlog hodgeTate)
open GlobalTheory.PerfdLat (PrismData ConstTate eps dualBaseChange bcTate bcChar)
open GlobalTheory.Published (CycPerfd)
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.KerRho
namespace GlobalTheory.ChainPts.SysB.KerRho
theorem _root_.solution {p : ℕ} [Fact p.Prime] {D : PrismData p} {S : CycPerfd p} {G : PDivGroup p S.R}
    {c : ConstTate (eps S) G} {A : Type} [CommRing A] [Algebra A S.R] {h o : ℕ} {e : G.height = h} {π : A} {γ : ℕ → A}
    {Lie Om : Type} [AddCommGroup Lie] [Module A Lie] [AddCommGroup Om] [Module A Om] {iL : Lie → G.Lie}
    {iO : Om → G.dual.omega} {C : RChain p A h o π γ Lie Om} (hC : IsOf D c e iL iO C)
    (hr : Module.IsReflexive S.R G.dual.omega) (w : Om) : C.ρ w = 0 ↔ iO w ∈ LinearMap.range c.al := by
  have hW := (PerfdLat.FirstLattice.exact_seq p D S G c hr).2.1
  have reg := PerfdLat.FirstLattice.isSMulRegular_of_isReflexive (M := G.dual.omega)
    (PerfdLat.isSMulRegular_zeta_sub_one S 0)
  have h0 : RingChain.toR (G := G) e ((0 : C.L 0) : Fin h → A) = 0 := funext fun i => map_zero (algebraMap A S.R)
  have k := hC.ρ w 0
  rw [Submodule.Quotient.mk_zero, Submodule.Quotient.mk_zero, h0] at k
  rw [k]
  constructor
  · rintro ⟨x, -, hx, hm⟩
    rw [zero_sub, neg_mem_iff] at hm
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hm
    obtain ⟨y, rfl⟩ := (PerfdLat.mem_base S u).1 hu
    rw [map_add, (c.mem_W v).1 (hW hv), add_zero, map_smul] at hx
    exact ⟨y, (reg hx).symm⟩
  · rintro ⟨y, hy⟩
    have hb := (PerfdLat.mem_base S _).2 ⟨y, rfl⟩
    refine ⟨_, PerfdLat.base_le_H D c 0 hb, by rw [map_smul, hy], ?_⟩
    rw [zero_sub, neg_mem_iff]
    exact Submodule.mem_sup_left hb
end GlobalTheory.ChainPts.SysB.KerRho
