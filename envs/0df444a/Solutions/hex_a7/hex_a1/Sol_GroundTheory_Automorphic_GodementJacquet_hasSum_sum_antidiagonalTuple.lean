-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.hasSum_sum_antidiagonalTuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:12:03.424468+00:00
-- url     : https://prove2.me/submissions/e6dd2124-890b-4b3c-bc96-81e7e9be0df4

import Mathlib
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified
import Theorems.hex_65.hex_1f.Thm_GroundTheory_Automorphic_GodementJacquet_hasSum_prod_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa MeasureTheory Polynomial Spherical HeckeAlgebra
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {m : ℕ} {b : Fin m → ℂ} (h : ∀ i, ‖b i‖ < 1) :
    HasSum (fun k : ℕ => ∑ l ∈ Finset.Nat.antidiagonalTuple m k, ∏ i, b i ^ l i)
      (∏ i, (1 - b i)⁻¹) := by
  have H := hasSum_prod_pow m h
  rw [← (Finset.Nat.sigmaAntidiagonalTupleEquivTuple m).hasSum_iff] at H
  refine H.sigma fun k => ?_
  have h1 := hasSum_fintype
    (fun c : Finset.Nat.antidiagonalTuple m k => ∏ i, b i ^ (c : Fin m → ℕ) i)
  rw [Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple m k)
    (fun l : Fin m → ℕ => ∏ i, b i ^ l i)] at h1
  exact h1
end GroundTheory.Automorphic.GodementJacquet
