-- Prove2me | solution 1 for GlobalTheory.HoweLocal.NormLift.norm_liftU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:17:56.723889+00:00
-- url     : https://prove2.me/submissions/84c00d78-9dc2-475c-af32-443ef39934c5

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_d5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftECompFinOfAt
import Definitions.hex_a7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapLiftEEqZero
import Theorems.hex_6d.hex_4b.Thm_GlobalTheory_HoweLocal_NormLift_adele_ext
import Theorems.hex_f9.hex_b1.Thm_GlobalTheory_HoweLocal_NormLift_evFin_liftV_ne
import Theorems.hex_83.hex_8b.Thm_GlobalTheory_HoweLocal_NormLift_evInf_liftV
import Theorems.hex_32.hex_b1.Thm_GlobalTheory_HoweLocal_NormLift_comp_away
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_f7.hex_be.Thm_GlobalTheory_Doubling_adele_ext
import Theorems.hex_ac.hex_0c.Thm_GlobalTheory_HoweLocal_liftUF_val
import Theorems.hex_7e.hex_ff.Thm_GlobalTheory_HoweLocal_liftU_val
import Theorems.hex_6f.hex_b1.Thm_GlobalTheory_HoweLocal_norm_map_tensor
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_0e.hex_68.Thm_GlobalTheory_LatVac_evFin_liftV
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_d9.hex_d8.Thm_GlobalTheory_PlaceIdem_adele_ext
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d3.hex_19.Thm_GlobalTheory_SplitScalar_adele_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HoweLocal
open scoped TensorProduct Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.HoweLocal GlobalTheory.HoweLocal.NormLift
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.HoweLocal.NormLift
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F)
    (z : (Fv F v ⊗[F] E)ˣ) :
    Units.map (Algebra.norm (AF F) : AE F E →* AF F) (GlobalTheory.HoweLocal.liftU v z) =
      GlobalTheory.HoweLocal.liftUF v (Units.map (Algebra.norm (Fv F v) : Fv F v ⊗[F] E →* Fv F v) z) := by
  refine Units.ext ?_
  rw [Units.coe_map, GlobalTheory.HoweLocal.liftU_val, GlobalTheory.HoweLocal.liftUF_val, Units.coe_map]
  refine adele_ext (fun u => ?_) (fun w => comp_away _ v (evInf_liftV w v) _ _)
  by_cases h : u = v
  · subst h
    have h1 := GlobalTheory.HoweLocal.norm_map_tensor (evFin F u)
      (1 + GlobalTheory.HoweLocal.liftE u ((z : Fv F u ⊗[F] E) - 1) : AF F ⊗[F] E)
    have h2 : Algebra.TensorProduct.map (evFin F u) (AlgHom.id F E)
        (GlobalTheory.HoweLocal.liftE u ((z : Fv F u ⊗[F] E) - 1)) = (z : Fv F u ⊗[F] E) - 1 :=
      GlobalTheory.HoweLocal.LocCoords.compFin_liftE u _
    rw [map_add, map_one, h2, add_sub_cancel] at h1
    rw [map_add (evFin F u), map_one, GlobalTheory.LatVac.evFin_liftV, add_sub_cancel]
    exact h1.symm
  · exact comp_away _ v (evFin_liftV_ne h) _ _
end GlobalTheory.HoweLocal.NormLift
