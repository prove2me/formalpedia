-- Prove2me | solution 2 for GlobalTheory.UnitaryDense.eq_zero_of_rat_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:31:05.861764+00:00
-- url     : https://prove2.me/submissions/f6680726-b8e7-480f-8d03-bab7064bad6f

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CayleyTransformMemRationalUnitaryGroup
import Definitions.hex_2b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinBasisCoeffsEmbeddingsEvalStatement
import Definitions.hex_aa.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormOneCmFieldDetOneAddNeZeroCharZeroStatement
import Definitions.hex_f5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ZariskiDenseRationalPointsDefiniteUnitaryCharZer
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.UnitaryDense
open Matrix
namespace GlobalTheory.UnitaryDense
theorem _root_.solution {V K : Type} [Field K] [CharZero K] (q : MvPolynomial V K)
    (h : ∀ x : V → ℚ, MvPolynomial.eval (fun v => (x v : K)) q = 0) : q = 0 := by
  refine MvPolynomial.funext_set (p := q) (q := 0) (fun _ => Set.range (Rat.cast : ℚ → K))
    (fun _ => Set.infinite_range_of_injective Rat.cast_injective) ?_
  intro x hx
  choose y hy using fun v => hx v (Set.mem_univ v)
  rw [map_zero]
  have hxy : x = fun v => (y v : K) := funext fun v => (hy v).symm
  subst hxy
  exact h y
end GlobalTheory.UnitaryDense
