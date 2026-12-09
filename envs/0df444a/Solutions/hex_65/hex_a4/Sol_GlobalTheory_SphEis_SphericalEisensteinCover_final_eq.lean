-- Prove2me | solution 1 for GlobalTheory.SphEis.SphericalEisensteinCover.final_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:42:35.712548+00:00
-- url     : https://prove2.me/submissions/b91b43b9-f24b-4353-86fa-b558a1129304

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_a0.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFrameCoordsOfMemIsotropicUnipotenStatement
import Definitions.hex_2c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentRadicalPointWithCoordsStatement
import Definitions.hex_53.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCoordinatesGroupLawStatement
import Definitions.hex_0a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRationalPointsOfUnipotentCoordsRationalStatement
import Definitions.hex_41.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompactOfUnipotentCoordinatesMemStatement
import Definitions.hex_1c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRectangularAdelicMatricesShrunkCompactStatement
import Definitions.hex_7e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverSkewHermitianAdelicMatricesShrunkCompactStatement
import Definitions.hex_a4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicUnipotentRadicalCoveredByLeviConjugates
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
open GlobalTheory GlobalTheory.SphEis GlobalTheory.SphEis.SphericalEisensteinCover
variable {k A : Type} [Field k] [CharZero k] [CommRing A] [Algebra k A] (s : A →+* A)
variable {j m : ℕ} (K : Matrix (Fin m) (Fin m) A)
namespace GlobalTheory.SphEis.SphericalEisensteinCover
theorem _root_.solution (X y p : Matrix (Fin j) (Fin m) A) (c r z ws : Matrix (Fin j) (Fin j) A)
    (hR : c + X * (K * cT s (X + (y + p))) - (2⁻¹ : k) • (X * (K * cT s X)) + (2⁻¹ : k) • (y * (K * cT s y)) +
      (2⁻¹ : k) • (p * (K * cT s p)) + y * (K * cT s p) = r + (z + ws)) :
    (-((2⁻¹ : k) • (X * (K * cT s X))) - r) + c - (-X) * (K * cT s (X + (y + p))) =
      (z - (2⁻¹ : k) • (y * (K * cT s y))) + (ws - (2⁻¹ : k) • (p * (K * cT s p))) - y * (K * cT s p) := by
  have h := sub_eq_zero.2 hR
  rw [← sub_eq_zero]
  rw [← h, Matrix.neg_mul]
  module
end GlobalTheory.SphEis.SphericalEisensteinCover
