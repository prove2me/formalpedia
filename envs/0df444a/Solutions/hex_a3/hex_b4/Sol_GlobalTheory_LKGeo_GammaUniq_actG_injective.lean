-- Prove2me | solution 1 for GlobalTheory.LKGeo.GammaUniq.actG_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:06:47.31311+00:00
-- url     : https://prove2.me/submissions/223cd899-e76e-44ab-9f42-9553c73d68fc

import Mathlib
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Classify
import Definitions.hex_44.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSimSys
import Definitions.hex_c1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeActionAdelicLatticeStatement
import Definitions.hex_b3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndIsogenyAlgebraInjectiveClearDenom
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_52.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramFiberMeasuresChangeOfForm
import Theorems.hex_7a.hex_22.Thm_GlobalTheory_LKGeo_GammaUniq_actOn_injective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_05.hex_ba.Thm_GlobalTheory_LKTrip_mem_uGroup
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open GlobalTheory.UPel.HT.TateCompare
open scoped TensorProduct
open scoped Classical
open GlobalTheory GlobalTheory.LKGeo GlobalTheory.LKGeo.GammaUniq
variable {p : ℕ} [Fact p.Prime] {D : Datum p}
variable {G : HTGroup p} (L : Link D G)
namespace GlobalTheory.LKGeo.GammaUniq
theorem _root_.solution : Function.Injective L.actG := by
  intro g h e
  have := D.finLa
  have h₁ : (g.1.1 : AfP p ⊗[ℚ] G.C) = h.1.1 := actOn_injective L.rep L.rep_inj (AfP p) e
  have h₁' : g.1.1 = h.1.1 := Units.ext h₁
  refine Subtype.ext (Prod.ext h₁' (Units.ext ?_))
  have hg := mem_uGroup.1 g.2
  have hh := mem_uGroup.1 h.2
  rw [h₁, hh] at hg
  have hinj : Function.Injective (algebraMap (AfP p) (AfP p ⊗[ℚ] G.C)) :=
    Algebra.TensorProduct.includeLeft_injective (S := ℚ) (algebraMap ℚ G.C).injective
  exact (hinj hg).symm
end GlobalTheory.LKGeo.GammaUniq
