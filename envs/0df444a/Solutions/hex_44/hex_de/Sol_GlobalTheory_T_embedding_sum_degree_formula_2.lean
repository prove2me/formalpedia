-- Prove2me | solution 2 for GlobalTheory.T.embedding_sum_degree_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:29:08.976675+00:00
-- url     : https://prove2.me/submissions/fa55c960-3fff-42c6-a2ee-b699087c25be

import Mathlib
import Definitions.hex_f5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingSumDegreeFormula
import Mathlib
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
import Definitions.hex_84.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingSumDegreeFormulaStatement
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_25.hex_98.Thm_GlobalTheory_finrank_mul_sum_embeddings_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] (i : k →+* k') (f : (k →+* ℂ) → ℝ), (Module.finrank ℚ k : ℝ) * ∑ σ : k' →+* ℂ, f (σ.comp i) = (Module.finrank ℚ k' : ℝ) * ∑ σ : k →+* ℂ, f σ := by
  first | exact @GlobalTheory.finrank_mul_sum_embeddings_comp | exact GlobalTheory.finrank_mul_sum_embeddings_comp | (intros; apply GlobalTheory.finrank_mul_sum_embeddings_comp <;> assumption)
end _root_.GlobalTheory.T
