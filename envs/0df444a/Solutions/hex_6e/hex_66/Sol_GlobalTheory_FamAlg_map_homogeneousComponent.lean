-- Prove2me | solution 1 for GlobalTheory.FamAlg.map_homogeneousComponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:46:56.667124+00:00
-- url     : https://prove2.me/submissions/03022ad2-4397-49e2-b621-894b05974793

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomogeneousComponentMemVanIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.FamAlg
open Module MvPolynomial GlobalTheory.Semicont
namespace GlobalTheory.FamAlg
theorem _root_.solution {σ R K : Type} [CommRing R] [CommRing K] (x : R →+* K) (e : ℕ)
    (F : MvPolynomial σ R) : homogeneousComponent e (map x F) = map x (homogeneousComponent e F) := by
  ext u
  simp only [coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp
end GlobalTheory.FamAlg
