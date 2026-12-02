-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_graphProj_mulVec_graphPt_7e3e883c325a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:05:46.728159+00:00
-- url     : https://prove2.me/submissions/b5def00c-e3d0-4c54-bfd6-0144b021b384

import Mathlib
import Definitions.hex_ed.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StVarIntGraphInt
import Definitions.hex_8f.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarIntAdd
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_c8.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PVarIntGraph
import Theorems.hex_8c.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_graphProj_mulVec_fce5ab89453a
import Theorems.hex_3b.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_Targets_graphPt_init_8aea41c255c8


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
theorem _root_.solution (A : Matrix (Fin e) (Fin n) ℂ) (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    graphProj A *ᵥ graphPt p x = A *ᵥ x := by
  rw [graphProj_mulVec, graphPt_init]
end GroundTheory.Heights₂.Heights.Targets.VarIntGraph
