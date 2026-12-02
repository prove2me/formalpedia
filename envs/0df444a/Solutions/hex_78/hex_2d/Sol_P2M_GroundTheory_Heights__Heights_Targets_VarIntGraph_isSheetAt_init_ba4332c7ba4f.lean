-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_isSheetAt_init_ba4332c7ba4f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:15:50.846488+00:00
-- url     : https://prove2.me/submissions/cd98c12e-fa14-4b42-9159-c4847a29ae05

import Mathlib
import Definitions.hex_ed.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StVarIntGraphInt
import Definitions.hex_8f.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarIntAdd
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_c8.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PVarIntGraph
import Theorems.hex_8c.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_graphProj_mulVec_fce5ab89453a
import Theorems.hex_6a.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_graphProj_mulVec_graphPt_7e3e883c325a
import Theorems.hex_2d.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_differentiable_graphPt_a9934f044891
import Theorems.hex_e0.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_differentiable_init_5cf7291fcd13
import Theorems.hex_3b.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_Targets_graphPt_init_8aea41c255c8
import Theorems.hex_16.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Targets_graphPt_mem_zeroSet_f6842dd73243
import Theorems.hex_ad.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Targets_init_mem_zeroSet_874e3cb9df4e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory Matrix Filter Topology
open GroundTheory.Heights₂.Heights (varInt SmoothNear chartInt chartDens chartAbsDens sheetSum IsSheetAt)
open GroundTheory.Heights₂.Heights.ComplexSets (zeroSet fibre IsFiniteProjection projHom pullback linPoly)
open GroundTheory.Heights₂.Heights.Targets.VarIntGraph
variable {n e : ℕ}
namespace GroundTheory.Heights₂.Heights.Targets.VarIntGraph
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin e) (Fin n) ℂ}
    {p : MvPolynomial (Fin n) ℂ} {x : Fin n → ℂ} {s : (Fin e → ℂ) → Fin (n + 1) → ℂ}
    (hs : IsSheetAt (graphIdeal J p) (graphProj A) (graphPt p x) s) :
    IsSheetAt J A x (fun y => Fin.init (s y)) := by
  obtain ⟨U, hU, hxU, hsd, hsx, hsZ, V, hV, hsV⟩ := hs
  rw [graphProj_mulVec_graphPt] at hxU hsx
  refine ⟨U, hU, hxU, differentiable_init.comp_differentiableOn hsd,
    by show Fin.init (s (A *ᵥ x)) = x; rw [hsx, graphPt_init],
    fun y hy => ⟨?_, init_mem_zeroSet p (hsZ y hy).2⟩, graphPt p ⁻¹' V,
    (differentiable_graphPt p).continuous.continuousAt.preimage_mem_nhds hV, ?_⟩
  · have h := (hsZ y hy).1
    rwa [graphProj_mulVec] at h
  · rintro x' ⟨hx', hx'V⟩ hx'U
    have h := hsV (graphPt p x') ⟨graphPt_mem_zeroSet p hx', hx'V⟩ (by rwa [graphProj_mulVec_graphPt])
    rw [graphProj_mulVec_graphPt] at h
    show x' = Fin.init (s (A *ᵥ x'))
    rw [← h, graphPt_init]
end GroundTheory.Heights₂.Heights.Targets.VarIntGraph
