-- Prove2me | solution 1 for GlobalTheory.T.tridiagonal_module_local_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:08:37.98419+00:00
-- url     : https://prove2.me/submissions/11dfe71c-f0a8-4489-9cbf-dfe2c9fad9c6

import Mathlib
import Definitions.hex_2a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TridiagonalModuleLocalGenerators
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_c7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TridiagonalModuleLocalGeneratorsStatement
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_c2.hex_42.Thm_GlobalTheory_LatChain_lc_gens_of_triMod
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (N : ℕ) (R : Subring K) (γ b : K) (A : Matrix (Fin N) (Fin N) K) (d y : Fin N → K), γ ∈ R → b ∈ R → A ∈ R.matrix → (∀ l, y l ∈ R) → TriMod R (γ * b) A d → (∀ i : Fin N, d i ∈ R ∧ Lc R (gens γ y i.succ) ((A.mulVec y) i - d i * y i)) ∧ ∀ i s, Lc R (gens γ y i) (gens γ (A.mulVec y) i s) := by
  first | exact @GlobalTheory.LatChain.lc_gens_of_triMod | exact GlobalTheory.LatChain.lc_gens_of_triMod | (intros; apply GlobalTheory.LatChain.lc_gens_of_triMod <;> assumption)
end _root_.GlobalTheory.T
