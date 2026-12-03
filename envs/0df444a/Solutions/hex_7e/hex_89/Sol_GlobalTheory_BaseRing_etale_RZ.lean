-- Prove2me | solution 1 for GlobalTheory.BaseRing.etale_RZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:31:37.332738+00:00
-- url     : https://prove2.me/submissions/a62b3c58-96b0-4698-98d9-5300a435e2c7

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
import Theorems.hex_bc.hex_04.Thm_GlobalTheory_BaseRing_etale_of_adjoin_root_of_unity
import Theorems.hex_15.hex_c0.Thm_GlobalTheory_BaseRing_adjoin_eq_top_of_closure
import Theorems.hex_8c.hex_0a.Thm_GlobalTheory_BaseRing_zeta_pow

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
theorem _root_.solution {S A A' e : ℕ} (hS : 0 < S) (hA' : 0 < A') (hA : A ∣ A') (he : A' ∣ S ^ e)
    [IsIntegrallyClosed (RZ H S A)] :
    letI := (Subring.inclusion (RZ_le H hS hA' dvd_rfl hA)).toAlgebra
    Algebra.Etale (RZ H S A) (RZ H S A') ∧ Module.Finite (RZ H S A) (RZ H S A') := by
  letI := (Subring.inclusion (RZ_le H hS hA' dvd_rfl hA)).toAlgebra
  have hS0 : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  refine etale_of_adjoin_root_of_unity (Subring.inclusion_injective _) ⟨zeta A', zeta_mem H S A'⟩
    (adjoin_eq_top_of_closure _ _ _ rfl ?_) A' hA' (Subtype.ext (zeta_pow A' hA')) ?_
  · rintro g (rfl | rfl | rfl)
    · exact Or.inl (w_mem H _ _)
    · exact Or.inl (inv_mem H _ _)
    · exact Or.inr rfl
  · have hu : IsUnit (S : RZ H S A') :=
      IsUnit.of_mul_eq_one ⟨_, inv_mem H S A'⟩ (Subtype.ext (by simp [hS0]))
    exact isUnit_of_dvd_unit (by exact_mod_cast Nat.cast_dvd_cast (α := RZ H S A') he) (hu.pow e)
end GlobalTheory.BaseRing
