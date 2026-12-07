-- Prove2me | solution 1 for PositivityTheory.ThKH.Evl.evVac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:00:41.870583+00:00
-- url     : https://prove2.me/submissions/8bcfd413-1131-4572-846a-758e464c9a23

import Definitions.hex_73.hex_29.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_EvlLoc
import Definitions.hex_6f.hex_c6.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_EvlDual
import Definitions.hex_28.hex_ba.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_EvlBridge
import Definitions.hex_83.hex_20.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_EvlMain
import Theorems.hex_ab.hex_ec.Thm_PositivityTheory_ThKH_Evl_psiAt_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_1e.hex_f0.Thm_GlobalTheory_CompanionTheory_LagFun_exists_invariant_form
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_56.hex_ca.Thm_GlobalTheory_LatVacArith_symp_add_left
import Theorems.hex_fb.hex_ce.Thm_GlobalTheory_LatVac_at_liftV
import Theorems.hex_0e.hex_68.Thm_GlobalTheory_LatVac_evFin_liftV
import Theorems.hex_3d.hex_4f.Thm_GlobalTheory_LatVac_latAtV_at_stable
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_d2.hex_91.Thm_PositivityTheory_ThKH_Evl_acts_iff
import Theorems.hex_f3.hex_6a.Thm_PositivityTheory_ThKH_Evl_at_mul
import Theorems.hex_b9.hex_99.Thm_PositivityTheory_ThKH_Evl_core
import Theorems.hex_ac.hex_ae.Thm_PositivityTheory_ThKH_Evl_exists_locCo
import Theorems.hex_0b.hex_96.Thm_PositivityTheory_ThKH_Evl_isEvAt_iff
import Theorems.hex_cf.hex_62.Thm_PositivityTheory_ThKH_Evl_lagr_iso
import Theorems.hex_79.hex_e2.Thm_PositivityTheory_ThKH_Evl_lat_split
import Theorems.hex_ab.hex_56.Thm_PositivityTheory_ThKH_Evl_mem_latAtV_of_dual
import Theorems.hex_fa.hex_e2.Thm_PositivityTheory_ThKH_Evl_psi_form
import Theorems.hex_db.hex_46.Thm_PositivityTheory_ThKH_Evl_space_split
import Theorems.hex_ce.hex_8e.Thm_PositivityTheory_ThKH_Evl_symp_lag
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Evl
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.LatVac (liftV psiAt locCo evFin_liftV at_liftV)
open PositivityTheory.ThK
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.ThKH.Evl
theorem _root_.solution : PositivityTheory.ThK.EvVac := by
  rintro F E _ _ _ _ _ σ n d B X W M om hP v ⟨w₀, hw₀⟩ m Cy hL ⟨Cx, hLx, hsp⟩
  obtain ⟨hc, hn, h1⟩ := psiAt_good hP.base.std v
  obtain ⟨r, s, hX⟩ := hP.herm
  obtain ⟨r', s', hW⟩ := hP.skew
  obtain ⟨l, ⟨φ, hφ, hlφ⟩, hl⟩ := GlobalTheory.CompanionTheory.LagFun.exists_invariant_form (Fv F v) (Fin n × Fin d) (psiAt B.ψ v) hc h1
    (lagr M v Cy) (lagr_iso M hL)
  refine ⟨l, (isEvAt_iff M hL B.ψ l).2 hl, fun h0 => hlφ ?_⟩
  obtain ⟨hS, hne, θ, -, hvac⟩ := hP.good.vac v
  have hat := (GlobalTheory.LatVac.latAtV_at_stable X W v).1
  refine core hc hn h1 hS hne (lagr M v Cy) l hl (fun w => ?_) h0 φ hφ
  obtain ⟨u, rfl⟩ := exists_locCo M.co w
  obtain ⟨z, z', e⟩ := space_split hX.lat hW.lat hsp u
  refine ⟨_, ⟨z, rfl⟩, locCo M.co v (z' * Cxᵀ), by rw [e, map_add], ?_⟩
  by_cases hz : z' * Cxᵀ ∈ latAtV X W v
  · exact Or.inl ⟨_, ((acts_iff M.co B.ψ (hat _ hz) hS).1 (hvac _ hz)).symm⟩
  · right
    by_contra hcon
    refine hz (mem_latAtV_of_dual hP.base hX hW (hP.base.inert v w₀ hw₀).2.2 (at_mul hLx.supp z') fun γ hγ => ?_)
    obtain ⟨y, y', hy, rfl⟩ := lat_split hsp hγ
    rw [GlobalTheory.LatVacArith.symp_add_left, symp_lag hLx, add_zero, psi_form M.co B.ψ (hat _ hy)]
    by_contra hne'
    refine hcon ⟨_, ⟨y, rfl⟩, ?_, hne'⟩
    have h := (acts_iff M.co B.ψ (hat _ hy) hS).1 (hvac _ hy)
    rw [symp_lag hL, mul_zero, AddChar.map_zero_eq_one, one_smul] at h
    exact h.symm
end PositivityTheory.ThKH.Evl
