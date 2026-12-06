-- Prove2me | solution 2 for PositivityTheory.ThK.PT.isSplitPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:51:50.740879+00:00
-- url     : https://prove2.me/submissions/eeffedf5-c8b8-4c1a-b52e-fe34a7133405

import Definitions.hex_21.hex_24.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleLoc
import Definitions.hex_ff.hex_29.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsEigenLift
import Definitions.hex_81.hex_98.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTriple
import Theorems.hex_49.hex_62.Thm_PositivityTheory_ThK_PT_splA
import Theorems.hex_49.hex_5c.Thm_PositivityTheory_ThK_PT_isEv_of
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_01.hex_8c.Thm_GlobalTheory_CompanionTheory_FinHeis_Implements_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_d6.hex_e0.Thm_PositivityTheory_ThK_PT_isField_Ev
import Theorems.hex_ce.hex_a7.Thm_PositivityTheory_ThK_PT_isHerm_loc
import Theorems.hex_c0.hex_71.Thm_PositivityTheory_ThK_PT_isLagr_loc
import Theorems.hex_0e.hex_31.Thm_PositivityTheory_ThK_PT_isQuad_Ev
import Theorems.hex_b0.hex_00.Thm_PositivityTheory_ThK_PT_isSkew_loc
import Theorems.hex_e1.hex_44.Thm_PositivityTheory_ThK_PT_resEtaPow_loc
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
open PositivityTheory.ThK.PT
attribute [local instance] GlobalTheory.LocalData.complRel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
attribute [local instance] PositivityTheory.ThK.PT.locField
attribute [local instance] PositivityTheory.ThK.PT.charZeroFv
attribute [local instance] PositivityTheory.ThK.PT.invTwoFv
attribute [local instance] PositivityTheory.ThK.PT.modTopEv
variable {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {ψ : AddChar (AF F) ℂ} {χX χW : Chr F E} {om : Rep σ X W} {v : Pl F}
  {ψv : AddChar (Fv F v) ℂ} {dv : Darboux (symp (R := Fv F v) (cV σ v) (-1) (locM X.J v) (locM W.J v)) (Fin n × Fin d)}
  {χXv χWv : (Ev E v)ˣ →* Circle} {omv : UG (cV σ v) (locM X.J v) × UG (cV σ v) (locM W.J v) →* Module.End ℂ (Fn F n d v)}
  (L : IsLocPair M ψ χX χW om v ψv dv χXv χWv omv)
include L
namespace PositivityTheory.ThK.PT
theorem _root_.solution (h2 : SiegelTransport) (h3 : LinearAct) {B : Base F E} (hσ : IsCMExt F E σ) {w} (hw : IsInertAt F E v w)
    {r s r' s' : ℕ} (hX : X.IsHerm σ B r s) (hW : W.IsSkew σ B r' s') (hc : Continuous ψv) (h1 : ψv ≠ 1)
    (hres : ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χX n) (hone : χWv = 1) {m : ℕ}
    {Cy : Matrix (Fin d) (Fin m) (AE F E)} (hL : IsLagAt σ W v Cy) {l : Fn F n d v →ₗ[ℂ] ℂ} (hl : IsEvAt M ψ v Cy l)
    (h0 : ∃ φ ∈ SB _, l φ ≠ 0) : IsSplitPair (cV σ v) ψv (locM X.J v) (locM W.J v) dv χXv (Cy.map (compFin F E v))
      (omv.comp (MonoidHom.inl _ _)) (omv.comp (MonoidHom.inr _ _)) l := by
  subst hone
  have a1 := isHerm_loc (v := v) hX
  have a2 := isSkew_loc (v := v) hW
  have a3 := isLagr_loc hσ hw hW hL
  have a4 := isEv_of L hL.supp hl h0
  exact ⟨a1, a2, a3, (Fintype.card_fin n).symm ▸ resEtaPow_loc hσ.2.2.1 hres L.chX, L.weil.1.1,
    h2 _ _ _ ψv (isField_Ev hw) (isQuad_Ev hσ v) hc h1 _ _ _ _ _ _ dv _ _ _ a1 a2 a3 L.weil.1, splA L, a4,
    h3 _ _ _ ψv (isField_Ev hw) (isQuad_Ev hσ v) hc h1 _ _ _ _ _ _ dv _ _ _ l a1 a2 a3 L.weil a4⟩
end PositivityTheory.ThK.PT
