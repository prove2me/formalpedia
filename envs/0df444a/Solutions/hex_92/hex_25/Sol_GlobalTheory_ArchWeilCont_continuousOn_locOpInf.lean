-- Prove2me | solution 1 for GlobalTheory.ArchWeilCont.continuousOn_locOpInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:22:47.505336+00:00
-- url     : https://prove2.me/submissions/0a7847e2-baed-459c-80cd-a6158df0366a

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_88.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousAtOfPointwiseOfBounded
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartProduct
import Theorems.hex_c0.hex_c3.Thm_GlobalTheory_ArchWeilCont_continuous_of_weak
import Theorems.hex_36.hex_51.Thm_GlobalTheory_ArchWeilCont_exists_adm
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_b8.hex_ac.Thm_GlobalTheory_ArchLocalityX_acts_arch_left
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_d2.hex_ba.Thm_GlobalTheory_ThK_acts_locOpInf
import Theorems.hex_ae.hex_ff.Thm_GlobalTheory_ThK_exists_rest_inf
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_30.hex_16.Thm_GlobalTheory_UnipCT_topFacts
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ArchWeilCont
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open Classical
namespace GlobalTheory.ArchWeilCont
theorem _root_.solution (hP : GlobalTheory.FunPr.Hypotheses₂) {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W)
    {ψ : AddChar (AF F) ℂ} {χX χW : Chr F E} {om : Rep σ X W} (hcm : IsCMExt F E σ) (hψ : IsStd ψ)
    (hW : M.IsWeil ψ χX χW om) (f : SInf F (Fin n × Fin d)) :
    ContinuousOn (fun x : UA σ X.J => locOpInf (om (x, 1)) f) (UAt σ X (evI F)) := by
  obtain ⟨_, _, _, _⟩ := GlobalTheory.UnipCT.topFacts σ X.J
  haveI : LocallyCompactSpace (UAt σ X (evI F)) := (isClosed_UAtSub X (evI F)).locallyCompactSpace
  rw [continuousOn_iff_continuous_restrict]
  refine continuous_of_weak _ fun T => ?_
  obtain ⟨r, h0, hr⟩ := exists_rest_inf F (Fin n × Fin d)
  obtain ⟨l, hl, hlT⟩ := exists_adm T
  have hc := (IsUWeilPair.isUSplitting hW).cont l hl _ (hr f).2
  have h1 : Continuous fun x : UAt σ X (evI F) => ((x.1, 1) : UA σ X.J × UA σ W.J) :=
    continuous_subtype_val.prodMk continuous_const
  refine ((hc.comp h1).const_mul (r 0)⁻¹).congr fun x => ?_
  have ha := acts_locOpInf (GlobalTheory.ArchLocalityX.acts_arch_left hP F E σ n d X W M ψ χX χW om hcm hψ hW x.1 x.2 f) r (hr f)
  change (r 0)⁻¹ * l (om (x.1, 1) (tens (evI F) f r)) = T (locOpInf (om (x.1, 1)) f)
  rw [ha, hlT r (hr f).1, inv_mul_cancel_left₀ h0]
end GlobalTheory.ArchWeilCont
