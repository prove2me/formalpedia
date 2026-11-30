-- Prove2me | solution 1 for GroundTheory.Automorphic.ProdSmooth.t2Space_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:42:46.422397+00:00
-- url     : https://prove2.me/submissions/89336123-5cb2-4bb6-bdca-6e5f297a7b5f

import Mathlib
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_c1.hex_ae.Def_GroundTheory_AutomorphicForms_AdelicDixmierMalliavinProduct
import Theorems.hex_f8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_t2Space
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
variable [T2Space G]
namespace GroundTheory.Automorphic.ProdSmooth
theorem _root_.solution (e : G ≃ₜ* A × B) : T2Space A :=
  (e.symm.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkLeft (1 : B))).t2Space
end GroundTheory.Automorphic.ProdSmooth
