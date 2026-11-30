-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Adelic.OrthHaar.scale_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T21:31:10.76594+00:00
-- url     : https://prove2.me/submissions/cc0e921d-5014-4909-8fb4-a996ba1d8ef8

import Mathlib
import Definitions.hex_38.hex_71.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_MatrixInductionTransvectionDiagonalStatement
import Definitions.hex_45.hex_c5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_MapMulVecEqOfTransposeMulMulEq
import Theorems.hex_13.hex_50.Thm_GlobalTheory_CompanionTheory_Adelic_OrthHaar_scale_mul
import Theorems.hex_5f.hex_d4.Thm_GlobalTheory_CompanionTheory_Adelic_OrthHaar_scale_transvection
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_CompanionTheory_Adelic_OrthHaar_transpose_transvection
import Theorems.hex_c9.hex_f8.Thm_GlobalTheory_T_matrix_induction_transvection_diagonal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Adelic GlobalTheory.CompanionTheory.Adelic.OrthHaar
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.Adelic.OrthHaar
theorem _root_.solution (hsr : ∀ a b : R, IsCoprime a b → ∃ t, IsUnit (a + t * b))
    (A : Matrix ι ι R) (hA : IsUnit A.det) : scale Aᵀ = scale A := by
  refine GlobalTheory.T.matrix_induction_transvection_diagonal R hsr ι (fun A => scale Aᵀ = scale A) ?_ ?_ ?_ A hA
  · intro i j c hij
    simp only [transpose_transvection]
    rw [scale_transvection hij, scale_transvection hij.symm]
  · intro D _
    simp only [Matrix.diagonal_transpose]
  · intro A B hA hB (eA : scale Aᵀ = scale A) (eB : scale Bᵀ = scale B)
    show scale (A * B)ᵀ = scale (A * B)
    rw [Matrix.transpose_mul, scale_mul (by rwa [Matrix.det_transpose])
      (by rwa [Matrix.det_transpose]), scale_mul hA hB, eA, eB, mul_comm]
end GlobalTheory.CompanionTheory.Adelic.OrthHaar
