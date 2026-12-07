-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.TiK.ti_mem_maxCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:46:41.733832+00:00
-- url     : https://prove2.me/submissions/b5028670-5005-495b-959d-d46ec7e35506

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_a2.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxCompactTransposeInvWeyl
import Theorems.hex_3d.hex_10.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiK_infAt_ti
import Theorems.hex_b3.hex_06.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiK_finAt_ti
import Theorems.hex_6e.hex_61.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiK_mem_archCompact_iff
import Theorems.hex_eb.hex_d0.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiK_ti_eq_self_of_orthogonal
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_11.hex_5f.Thm_GroundTheory_Automorphic_Reduction_mem_maxCompact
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
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.TiK
theorem _root_.solution {k : AdelicGLn.AdelicGL ℚ n}
    (hk : k ∈ (maxCompact : Subgroup (AdelicGLn.AdelicGL ℚ n))) :
    ti k ∈ (maxCompact : Subgroup (AdelicGLn.AdelicGL ℚ n)) := by
  obtain ⟨h1, h2⟩ := Reduction.mem_maxCompact.1 hk
  refine Reduction.mem_maxCompact.2 ⟨fun w => ?_, fun v => ?_⟩
  · rw [infAt_ti, ti_eq_self_of_orthogonal _ ((mem_archCompact_iff w _).1 (h1 w))]
    exact h1 w
  · rw [finAt_ti]
    obtain ⟨ha, hb⟩ := (GLnLocal.mem_integralGL_iff _ _).1 (h2 v)
    exact (GLnLocal.mem_integralGL_iff _ _).2 ⟨fun i j => hb j i, fun i j => ha j i⟩
end GlobalTheory.CompanionTheory.UnfoldingAlt.TiK
