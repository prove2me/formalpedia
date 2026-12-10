-- Prove2me | solution 1 for GlobalTheory.SphEis.SphericalEisensteinCover.rel_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:14:12.340485+00:00
-- url     : https://prove2.me/submissions/6c783a9b-5799-4d22-9ec6-282a7ad73da3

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
import Theorems.hex_b5.hex_bc.Thm_GlobalTheory_SphEis_SphericalEisensteinCover_cT_sub
import Theorems.hex_49.hex_f6.Thm_GlobalTheory_SphEis_SphericalEisensteinCover_cT_smul
import Theorems.hex_b5.hex_42.Thm_GlobalTheory_SphEis_SphericalEisensteinCover_cT_pair
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_17.hex_ec.Thm_GlobalTheory_Core_Rk_IwArch_cT_sub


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
theorem _root_.solution (hs : ∀ x, s (s x) = x) (hk : ∀ (c : k) x, s (c • x) = c • s x) (hK : cT s K = K)
    (b : Matrix (Fin j) (Fin m) A) (z : Matrix (Fin j) (Fin j) A) (hz : cT s z = -z) :
    (z - (2⁻¹ : k) • (b * (K * cT s b))) + cT s (z - (2⁻¹ : k) • (b * (K * cT s b))) + b * (K * cT s b) = 0 := by
  rw [cT_sub, cT_smul s hk, cT_pair s K hs hK, hz]
  module
end GlobalTheory.SphEis.SphericalEisensteinCover
