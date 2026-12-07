-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.TiK.weyl_delta_ti_maxCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:50:06.896601+00:00
-- url     : https://prove2.me/submissions/528900ea-2dfe-45cd-a165-f1fb4162e559

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_a2.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxCompactTransposeInvWeyl
import Theorems.hex_a5.hex_4d.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiK_ti_mem_maxCompact
import Theorems.hex_46.hex_07.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiK_weyl_eq_rational_GL3
import Theorems.hex_4d.hex_24.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiK_weyl_eq_rational_GL2
import Theorems.hex_48.hex_d3.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiK_rational_weyl_mem_maxCompact_GL3
import Theorems.hex_9d.hex_a5.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiK_rational_weyl_mem_maxCompact_GL2
import Theorems.hex_78.hex_60.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiK_rational_sign_mem_maxCompact_GL3
import Theorems.hex_7c.hex_9e.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiK_rational_sign_mem_maxCompact_GL2
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply



set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TiK
open GroundTheory.Automorphic.Reduction (archCompact euclidNorm infAt_apply finAt_apply infAt_inv finAt_inv)
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.TiK
theorem _root_.solution : (w3 : G3) ∈ (maxCompact : Subgroup G3) ∧ dia dl3 ∈ (maxCompact : Subgroup G3) ∧
    (w2 : G2) ∈ (maxCompact : Subgroup G2) ∧ dia2 dl2 ∈ (maxCompact : Subgroup G2) ∧
    (∀ k ∈ (maxCompact : Subgroup G3), ti k ∈ (maxCompact : Subgroup G3)) ∧
    (∀ k ∈ (maxCompact : Subgroup G2), ti k ∈ (maxCompact : Subgroup G2)) ∧
    (w3 : G3) = dia w3 ∧ (w2 : G2) = dia2 w2 :=
  ⟨weyl_eq_rational_GL3 ▸ rational_weyl_mem_maxCompact_GL3, rational_sign_mem_maxCompact_GL3, weyl_eq_rational_GL2 ▸ rational_weyl_mem_maxCompact_GL2, rational_sign_mem_maxCompact_GL2,
    fun _ hk => ti_mem_maxCompact hk, fun _ hk => ti_mem_maxCompact hk, weyl_eq_rational_GL3, weyl_eq_rational_GL2⟩
end GlobalTheory.CompanionTheory.UnfoldingAlt.TiK
