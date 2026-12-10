-- Prove2me | solution 1 for GlobalTheory.LocM.ospan_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T11:18:56.574241+00:00
-- url     : https://prove2.me/submissions/f5e7afbf-a53c-4212-859a-f7679cf71412

import Mathlib
import Definitions.hex_89.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsGrpPullbackAbVarModel
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PairVEqZeroOfMemLieSpan
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField
open scoped TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.ShFam Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM
namespace GlobalTheory.LocM
theorem _root_.solution {C V : Type} [NormedField C] [IsUltrametricDist C] [AddCommGroup V] [Module C V]
    [Module ↥(intO C) V] [IsScalarTower ↥(intO C) C V] (s : Set V) :
    Ospan (C := C) s = (Submodule.span ↥(intO C) s).toAddSubgroup := by
  refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) fun v hv => ?_
  · rintro _ ⟨a, ha, x, hx, rfl⟩
    have h := Submodule.smul_mem (Submodule.span ↥(intO C) s) (⟨a, ha⟩ : ↥(intO C)) (Submodule.subset_span hx)
    rw [← algebraMap_smul C] at h
    exact h
  · replace hv : v ∈ Submodule.span ↥(intO C) s := hv
    obtain ⟨n, a, x, rfl⟩ := Submodule.mem_span_set'.1 hv
    exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.subset_closure
      ⟨a i, (a i).2, x i, (x i).2, (algebraMap_smul C (a i) (x i : V)).symm⟩
end GlobalTheory.LocM
