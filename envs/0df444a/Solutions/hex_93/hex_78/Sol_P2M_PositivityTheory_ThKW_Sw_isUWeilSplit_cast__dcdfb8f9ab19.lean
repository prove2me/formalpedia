-- Prove2me | solution 1 for P2M_PositivityTheory_ThKW_Sw_isUWeilSplit_cast__dcdfb8f9ab19
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:34:39.454187+00:00
-- url     : https://prove2.me/submissions/563e170a-8534-47b2-8530-0f95e68f986f

import Mathlib
import Definitions.hex_86.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_Imports
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_96.hex_f8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousDualG
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_1f.hex_c7.Thm_GlobalTheory_FinWeilO_IsLatRep_unit
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Sw
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E] (c : E →ₐ[R] E)
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable [Invertible (2 : R)]
namespace PositivityTheory.ThKW.Sw
theorem _root_.solution [TopologicalSpace R] [TopologicalSpace E] [IsModuleTopology R E] {C : GlobalTheory.WeilM.TestClass R}
    {ψ : AddChar R ℂ} {ξ ξ' : E} {J J' : Matrix β β E} (h : ξ • J = ξ' • J') {K : Matrix α α E} {κ : Type} [Fintype κ]
    {d : GlobalTheory.WeilM.Darboux (GlobalTheory.WeilM.symp c ξ' K J') κ} {χ : Eˣ →* Circle} {ν : Type} [Fintype ν] [DecidableEq ν]
    {Cy : Matrix β ν E} {om : GlobalTheory.WeilM.UG c J' →* Module.End ℂ ((κ → R) → ℂ)}
    (hle : GlobalTheory.WeilM.UG c J ≤ GlobalTheory.WeilM.UG c J') (hL : GlobalTheory.WeilM.IsLagr c J Cy)
    (H : GlobalTheory.WeilM.IsUWeilSplit c C ψ ξ' K J' d χ Cy om) :
    GlobalTheory.WeilM.IsUWeilSplit c C ψ ξ K J (castD₂ c h d) χ Cy (om.comp (Subgroup.inclusion hle)) :=
  ⟨hL, ⟨⟨fun g => H.2.1.pres (Subgroup.inclusion hle g), fun g => H.2.1.impl (Subgroup.inclusion hle g),
    fun g => H.2.1.adm (Subgroup.inclusion hle g)⟩, H.2.1.unit.comp _,
    H.2.1.cont.comp (continuous_subtype_val.subtype_mk _)⟩,
    fun l hl hinv p t hp => H.2.2 l hl hinv (Subgroup.inclusion hle p) t hp⟩
end PositivityTheory.ThKW.Sw
