-- Prove2me | solution 1 for BookProof.ChapterSolidHarmonic.contDiff_angularIm
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T10:45:30.412812+00:00
-- url     : https://prove2.me/submissions/eac3d5a6-c66b-4a36-b837-bd50d3db2bd7

-- Generated from ChapterSolidHarmonic.lean — solution of BookProof.ChapterSolidHarmonic.contDiff_angularIm
import Mathlib
import Definitions.hex_71.hex_b7.Def_ChapterSolidHarmonic
import Theorems.hex_e6.hex_e4.Thm_BookProof_ChapterSolidHarmonicTools_contDiff_clmPow
import Definitions.hex_ac.hex_20.Def_ChapterRadialLaplacian
import Definitions.hex_25.hex_b8.Def_ChapterLaplacianProduct
import Definitions.hex_99.hex_1d.Def_ChapterSolidHarmonicTools
import Definitions.hex_43.hex_db.Def_ChapterLegendrePolynomial
open BookProof.ChapterSolidHarmonic




open Laplacian InnerProductSpace Polynomial
open BookProof.ChapterRadialLaplacian BookProof.ChapterLaplacianProduct
open BookProof.ChapterSolidHarmonicTools BookProof.ChapterLegendrePolynomial
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1000000 in
theorem solution (u v : E) (μ : ℕ) : ContDiff ℝ 2 (angularIm u v μ) := Complex.imCLM.contDiff.comp (contDiff_clmPow (nullCLM u v) μ)
