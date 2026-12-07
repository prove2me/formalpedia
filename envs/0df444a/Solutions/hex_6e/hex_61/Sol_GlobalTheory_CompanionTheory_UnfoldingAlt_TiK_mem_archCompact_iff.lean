-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.TiK.mem_archCompact_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:17.506033+00:00
-- url     : https://prove2.me/submissions/c7b6aa65-d765-4a3a-9e08-8f8f14f85cf1

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_a2.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxCompactTransposeInvWeyl
import Theorems.hex_1d.hex_c4.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiK_norm_preserving_iff
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_bf.hex_68.Thm_GroundTheory_Automorphic_Reduction_mem_archCompact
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
theorem _root_.solution (w : InfinitePlace ℚ) (k : GL (Fin n) w.Completion) :
    k ∈ archCompact w ↔ k.val * k.valᵀ = 1 := by
  have hw : w.IsReal := RationalIdeles.isReal_infinitePlace w
  rw [Reduction.mem_archCompact]
  exact norm_preserving_iff (InfinitePlace.Completion.ringEquivRealOfIsReal hw)
    (fun x => (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
      (map_zero _) x) k.val
end GlobalTheory.CompanionTheory.UnfoldingAlt.TiK
