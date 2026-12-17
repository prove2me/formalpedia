-- Prove2me | solution 1 for GlobalTheory.AV.EffPos.interNumRed_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:11:10.486487+00:00
-- url     : https://prove2.me/submissions/b18d71cd-4b12-473a-8f2e-e22ba3dac9b6

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_4c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIntersectionEqLineBundleIntersectiStatement
import Definitions.hex_b0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyAmpleClassCechPicardClassIffAmple
import Definitions.hex_1a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIsIntegralNoetherianCompact
import Definitions.hex_67.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqDim
import Definitions.hex_cd.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrHomEqAndIsProjOver
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberGlobalSectionEqSumCycle
import Definitions.hex_2f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberZeroSmallImage
import Definitions.hex_cb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumMultResCycIndicatorSymm
import Definitions.hex_d2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimClosureOfCoheightField
import Definitions.hex_e5.hex_c0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_NefEffectiveCones_EventuallyEvalNegOfCoeffNeg
import Definitions.hex_cc.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffectiveDivisorPosDegreeAmpleClass
import Theorems.hex_a8.hex_4f.Thm_GlobalTheory_AV_AbVarProj_strHom_eq_and_isProjOver
import Theorems.hex_63.hex_f7.Thm_GlobalTheory_AV_AbVar_isIntegral_isLocallyNoetherian_compactSpace
import Theorems.hex_59.hex_ce.Thm_GlobalTheory_AV_AbVar_topologicalKrullDim_eq_dim
import Theorems.hex_5e.hex_90.Thm_GlobalTheory_CompanionTheory_NefKleiman_interNum_top_pos_of_isAmpleLB
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_a1.hex_48.Thm_GlobalTheory_IsAmpleLB_pull_of_isClosedImmersion
import Theorems.hex_fc.hex_5a.Thm_GlobalTheory_IsNef_pull_of_isClosedImmersion
import Theorems.hex_f5.hex_b0.Thm_GlobalTheory_PullVanish_isProjOver_red
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_0e.hex_94.Thm_GlobalTheory_VdmRec_CutSec_dim_closure_of_coheight_field
import Theorems.hex_57.hex_93.Thm_GlobalTheory_interNumRed_def
import Theorems.hex_0f.hex_0c.Thm_GlobalTheory_interNumSub_def
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.EffPos
open TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.Cartier
namespace GlobalTheory.AV.EffPos
theorem _root_.solution {K : Type} [Field K] (A : AbVar K) (n : ℕ) (hdim : A.dim = n + 1)
    (L : LB A.X.left) (hL : L.IsLB) (hLa : IsAmpleLB L) {w : A.X.left} (hw : Order.coheight w = 1) :
    letI := A.algΓ
    0 < interNumRed K (⟨closure {w}, isClosed_closure⟩ : Closeds A.X.left) (fun _ : Fin n => L) := by
  letI := A.algΓ
  obtain ⟨hint, hnoeth, -⟩ := isIntegral_isLocallyNoetherian_compactSpace K A
  obtain ⟨hstr, hproj⟩ := AbVarProj.strHom_eq_and_isProjOver K A
  have hp : IsProjOver (strHom K A.X.left) := hstr ▸ hproj
  have hX : topologicalKrullDim A.X.left = ((n + 1 : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_eq_dim, hdim]
  have : LocallyOfFiniteType (strHom K A.X.left) := by
    obtain ⟨N, j, _, h⟩ := hp
    exact h ▸ inferInstance
  set C : Closeds A.X.left := ⟨closure {w}, isClosed_closure⟩ with hC
  haveI : IsIntegral (Scheme.IdealSheafData.vanishingIdeal C).subscheme :=
    isIntegral_red isIrreducible_singleton.closure
  letI := algebraΓAlong K (redι C)
  rw [interNumRed_def, interNumSub_def,
    interNumOn_eq_interNum_pull (k := K) (f := redι C) (fun _ => rfl) (fun _ => hL)]
  have hd : topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal C).subscheme = (n : WithBot ℕ∞) := by
    rw [topologicalKrullDim_red]
    exact VdmRec.CutSec.dim_closure_of_coheight_field (strHom K A.X.left) hX hw
  exact CompanionTheory.NefKleiman.interNum_top_pos_of_isAmpleLB K _ (PullVanish.isProjOver_red hp C) n hd _
    (hLa.pull_of_isClosedImmersion (redι C))
end GlobalTheory.AV.EffPos
