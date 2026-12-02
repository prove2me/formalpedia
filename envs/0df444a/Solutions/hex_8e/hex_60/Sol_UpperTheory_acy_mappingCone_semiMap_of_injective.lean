-- Prove2me | solution 1 for UpperTheory.acy_mappingCone_semiMap_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:06:35.289514+00:00
-- url     : https://prove2.me/submissions/17d3c6d5-27ca-4986-af64-cccad2d8d711

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_50.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsInjectiveSheafAcyclicStatement
import Definitions.hex_ef.hex_20.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SubsingletonHypercohomologyFreeOfSubsingletonCoh
import Definitions.hex_e7.hex_46.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AcyMiddleOfShortExact
import Definitions.hex_70.hex_39.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AcyMappingConeSemiMapOfInjective
import Theorems.hex_55.hex_dd.Thm_GlobalTheory_T_restrictScalars_injective_sheaf_acyclic
import Theorems.hex_b3.hex_a7.Thm_UpperTheory_acy_middle_of_shortExact
import Theorems.hex_3a.hex_08.Thm_UpperTheory_subsingleton_hypercohomology_free_of_subsingleton_cohomology


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc
set_option backward.isDefEq.respectTransparency false
namespace UpperTheory
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] (L B : Cx R), (∀ s, Injective (L.X s)) → (∀ s, Injective (B.X s)) → ∀ (ρ : SemiMap L B) (Q : Scheme.{0} → Prop) (s : ℤ), Acy Q ((mappingCone ρ.toZ).X s) := by
  intro R _ L B hL hB ρ Q s
  have key : ∀ (I : Shv R), Injective I → Acy Q ((restr (Int.castRingHom R)).obj I) := by
    intro I hI P _ n hn
    exact UpperTheory.subsingleton_hypercohomology_free_of_subsingleton_cohomology _ P n (GlobalTheory.T.restrictScalars_injective_sheaf_acyclic ℤ R _ I P n hn)
  exact UpperTheory.acy_middle_of_shortExact Q _ (mappingCone.triangleRotateShortComplexSplitting ρ.toZ s).shortExact
    (key _ (hB s)) (key _ (hL (s + 1)))
end UpperTheory
