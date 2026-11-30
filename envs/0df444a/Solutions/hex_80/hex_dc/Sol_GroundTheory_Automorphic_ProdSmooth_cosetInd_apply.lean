-- Prove2me | solution 1 for GroundTheory.Automorphic.ProdSmooth.cosetInd_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:43:19.787112+00:00
-- url     : https://prove2.me/submissions/c4ca9ed9-7a4c-4335-86ac-1ae9c1a61645

import Mathlib
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_c1.hex_ae.Def_GroundTheory_AutomorphicForms_AdelicDixmierMalliavinProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open scoped Manifold ContDiff Topology
open Set MeasureTheory Measure Topology Pointwise
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory.Automorphic.ProdSmooth
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {A : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
  {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (V : Subgroup B)
open scoped Classical
namespace GroundTheory.Automorphic.ProdSmooth
theorem _root_.solution (b y : B) : cosetInd V b y = if b⁻¹ * y ∈ V then 1 else 0 := by
  unfold cosetInd
  by_cases h : b⁻¹ * y ∈ V
  · rw [indicator_of_mem (mem_leftCoset_iff b |>.2 h), if_pos h]; rfl
  · rw [indicator_of_notMem (fun h' => h ((mem_leftCoset_iff b).1 h')), if_neg h]
end GroundTheory.Automorphic.ProdSmooth
