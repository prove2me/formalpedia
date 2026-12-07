-- Prove2me | solution 1 for PositivityTheory.ThKH.Locpair.locUPairEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:36:07.841468+00:00
-- url     : https://prove2.me/submissions/96c2fb6f-d265-4b33-804d-ffe5c61d43c1

import Definitions.hex_ea.hex_9e.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locpair
import Definitions.hex_2b.hex_7f.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairUnit
import Definitions.hex_88.hex_f9.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_MaxDef
import Definitions.hex_e9.hex_ce.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairU
import Theorems.hex_22.hex_32.Thm_PositivityTheory_ThKH_Locpair_cont_loc
import Theorems.hex_71.hex_d4.Thm_PositivityTheory_ThKH_Locpair_uweilB_loc
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_01.hex_8c.Thm_GlobalTheory_CompanionTheory_FinHeis_Implements_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_91.hex_76.Thm_PositivityTheory_ThKH_Locpair_continuous_liftU
import Theorems.hex_54.hex_92.Thm_PositivityTheory_ThKH_Locpair_exists_locD
import Theorems.hex_81.hex_04.Thm_PositivityTheory_ThKH_Locpair_locPair_core
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Locpair
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK PositivityTheory.ThKH.Locrep
open MeasureTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ] {ψ : AddChar (AF F) ℂ}
  [LocallyCompactSpace (Fv F v)]
variable [IsModuleTopology (Fv F v) (Ev E v)] {JA : Matrix α α (AE F E)} {JB : Matrix β β (AE F E)}
  {JAv : Matrix α α (Ev E v)} {JBv : Matrix β β (Ev E v)} {co : Darboux (symp (R := AF F) (cA σ) (-1) JA JB) κ}
  {dv : Darboux (symp (R := Fv F v) (cV σ v) (-1) JAv JBv) κ} {om : UG (cA σ) JB →* Module.End ℂ ((κ → AF F) → ℂ)}
  {omv : UG (cV σ v) JBv →* Module.End ℂ ((κ → Fv F v) → ℂ)}
namespace PositivityTheory.ThKH.Locpair
theorem _root_.solution : PositivityTheory.ThKF.LocUPairEx := by
  intro F E _ _ _ _ _ σ n d B X W M om χX χW hP hw v _ i2 _
  obtain rfl : i2 = GlobalTheory.VacAny.invTwoV v := Subsingleton.elim _ _
  have hψ := hP.base.std
  obtain ⟨dv, omv, hd, ho, o1, o2, h⟩ := locPair_core (v := v) hψ hw
  obtain ⟨w1, ⟨d', hd', w2⟩, w3⟩ := hw
  obtain ⟨dv', hdv'⟩ := exists_locD (comp_incM (v := v) W.J) (comp_incM X.J) d'
  have hc : Continuous ((liftU (σ := σ) (comp_incM (v := v) X.J)).prodMap (liftU (σ := σ) (comp_incM (v := v) W.J))) :=
    Continuous.prodMap (continuous_liftU (σ := σ) (comp_incM (v := v) X.J)) (continuous_liftU (σ := σ) (comp_incM (v := v) W.J))
  refine ⟨_, dv, _, _, omv, h, uweilB_loc hψ (comp_incM X.J) (comp_incM W.J) hd o1 w1,
    ⟨dv', fun x => ?_, uweilB_loc hψ (comp_incM W.J) (comp_incM X.J) hdv' o2 w2⟩, cont_loc ho (w3.comp hc)⟩
  rw [← comp_up v x, ← Matrix.transpose_map, hdv', hd, hd']
end PositivityTheory.ThKH.Locpair
