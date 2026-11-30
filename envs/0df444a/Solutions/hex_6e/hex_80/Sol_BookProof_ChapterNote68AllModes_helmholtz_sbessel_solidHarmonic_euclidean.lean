-- Prove2me | solution 1 for BookProof.ChapterNote68AllModes.helmholtz_sbessel_solidHarmonic_euclidean
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-08T14:56:22.81006+00:00
-- url     : https://prove2.me/submissions/72f9bb91-b8c4-4202-90e1-8dd57a98a176

-- Generated from ChapterNote68AllModes.lean — solution of BookProof.ChapterNote68AllModes.helmholtz_sbessel_solidHarmonic_euclidean
import Mathlib
import Definitions.hex_e5.hex_d6.Def_ChapterNote68AllModes
import Theorems.hex_fc.hex_76.Thm_BookProof_ChapterNote68AllModes_helmholtz_sbessel_solidHarmonic
import Theorems.hex_9c.hex_81.Thm_BookProof_ChapterNote68AllModes_inner_stdVec
import Theorems.hex_72.hex_3a.Thm_BookProof_ChapterNote68AllModes_norm_stdVec
import Theorems.hex_30.hex_0e.Thm_BookProof_ChapterNote68AllModes_finrank_euclidean_three
open BookProof.ChapterNote68AllModes




open Laplacian InnerProductSpace Polynomial
open BookProof.ChapterSphericalBessel BookProof.ChapterBesselHarmonic
open BookProof.ChapterSolidHarmonic
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1000000 in
theorem solution {l μ : ℕ} (hμ : μ ≤ l)
    {x : EuclideanSpace ℝ (Fin 3)} {p : ℝ} (hp : p ≠ 0) (hx : x ≠ 0) :
    -(Δ fun y : EuclideanSpace ℝ (Fin 3) =>
        (sbessel l (p * ‖y‖) / ‖y‖ ^ l) * solidHarmonic (stdVec 0) (stdVec 1) (stdVec 2) l μ y) x
      = p ^ 2 * ((sbessel l (p * ‖x‖) / ‖x‖ ^ l)
          * solidHarmonic (stdVec 0) (stdVec 1) (stdVec 2) l μ x) :=
  helmholtz_sbessel_solidHarmonic (norm_stdVec 0) (norm_stdVec 1) (norm_stdVec 2)
      (inner_stdVec (by decide)) (inner_stdVec (by decide)) (inner_stdVec (by decide))
      finrank_euclidean_three hμ hp hx
