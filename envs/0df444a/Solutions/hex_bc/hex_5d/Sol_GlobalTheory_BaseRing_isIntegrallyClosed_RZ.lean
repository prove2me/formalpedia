-- Prove2me | solution 1 for GlobalTheory.BaseRing.isIntegrallyClosed_RZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:57:35.234482+00:00
-- url     : https://prove2.me/submissions/1e9e8d8b-a141-4f6f-8651-7c655837ae2d

import Mathlib
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_7a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientInclusionsEtaleOpenImmersion
import Theorems.hex_1c.hex_ef.Thm_GlobalTheory_BaseRing_isIntegrallyClosed_RZ_one
import Theorems.hex_7e.hex_89.Thm_GlobalTheory_BaseRing_etale_RZ
import Theorems.hex_25.hex_3a.Thm_GlobalTheory_isIntegrallyClosed_of_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.BaseRing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E)
namespace GlobalTheory.BaseRing
theorem _root_.solution {S A e : ℕ} (hS : 0 < S) (hA : 0 < A) (he : A ∣ S ^ e) :
    IsIntegrallyClosed (RZ H S A) := by
  have := isIntegrallyClosed_RZ_one H hS
  letI := (Subring.inclusion (RZ_le H hS hA dvd_rfl (one_dvd A))).toAlgebra
  have := (etale_RZ H hS hA (one_dvd A) he).1
  exact GlobalTheory.isIntegrallyClosed_of_smooth (RZ H S 1) (RZ H S A)
end GlobalTheory.BaseRing
