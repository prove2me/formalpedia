-- Prove2me | solution 1 for GlobalTheory.KS.AdjDlog.alg_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:33:40.480545+00:00
-- url     : https://prove2.me/submissions/4cba9980-2b42-4a4d-8dbe-fc916ab40388

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_6b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsAlongGroupHom
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructure
import Definitions.hex_a9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangent
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_0d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CohomologyLogDerivativeAdjointEndomorphisms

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
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.AdjDlog
variable {R S : Type} [CommRing R] [CommRing S] (r : R →+* S) (e : S)
namespace GlobalTheory.KS.AdjDlog
theorem _root_.solution (he : e * e = 0) (inj : ∀ a b a' b', r a + e * r b = r a' + e * r b' → a = a' ∧ b = b')
    (sur : ∀ F, ∃ a b, F = r a + e * r b) (F : S) (hF : IsUnit F) :
    ∃ a β, IsUnit a ∧ F = r a + e * r (a * β) := by
  obtain ⟨F', hF'⟩ := hF.exists_right_inv
  obtain ⟨a, b, rfl⟩ := sur F
  obtain ⟨a', b', rfl⟩ := sur F'
  have h := (inj (a * a') (a * b' + b * a') 1 0 (by
    simp only [map_mul, map_add, map_one, map_zero]
    linear_combination hF' - (r b * r b') * he)).1
  refine ⟨a, a' * b, IsUnit.of_mul_eq_one _ h, ?_⟩
  rw [← _root_.mul_assoc, h, _root_.one_mul]
end GlobalTheory.KS.AdjDlog
