-- Prove2me | solution 1 for GlobalTheory.SS.PrincIsog.exists_isogeny_kTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:25:46.755499+00:00
-- url     : https://prove2.me/submissions/f6da860f-a858-425f-bdda-2922c566c930

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_4b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsQuotientAbelianByFinitePoints
import Definitions.hex_d5.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfMemKL
import Definitions.hex_10.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RelAmpleOfFiniteEtaleIsogeny
import Definitions.hex_28.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemKLOfHom
import Definitions.hex_9c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteMulKTriv
import Definitions.hex_f5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsMonHomFactorOfFlatSurjective
import Definitions.hex_04.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSymmetricVeryAmple
import Definitions.hex_90.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothOfRelativeDimensionDescendsEtaleCover
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_8b.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsogenyOfNcard
import Theorems.hex_1f.hex_80.Thm_GlobalTheory_SS_PrincIsog_exists_isogeny_of_ncard
import Theorems.hex_a8.hex_b6.Thm_GlobalTheory_SymVeryAmple_exists_symmetric_veryAmple
import Theorems.hex_50.hex_0d.Thm_GlobalTheory_isAmpleLB_of_veryAmpleBy
import Theorems.hex_d5.hex_70.Thm_GlobalTheory_relAmple_iff_isAmpleLB_of_isAffine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.PrincIsog
namespace GlobalTheory.SS.PrincIsog
theorem _root_.solution : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (A : Over (Sp k)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∃ (B : Over (Sp k)) (_ : GrpObj B) (M : LB B.left) (i : A ⟶ B) (r : B ⟶ A) (m : ℕ), IsAbelianScheme B ∧ SmoothOfRelativeDimension g B.hom ∧ M.IsLB ∧ Out.RelAmple B M ∧ Out.KTriv B M ∧ IsMonHom i ∧ IsMonHom r ∧ 1 ≤ m ∧ r ≫ i = 𝟙 _ ^ m := by
  intro k _ _ _ A _ g hA hg
  obtain ⟨L, m, s, hL, hs, -⟩ := GlobalTheory.SymVeryAmple.exists_symmetric_veryAmple k A hA
  have := hA.proper
  exact exists_isogeny_of_ncard k g _ A L hA hg hL
    ((GlobalTheory.relAmple_iff_isAmpleLB_of_isAffine A hL).2 (GlobalTheory.isAmpleLB_of_veryAmpleBy hs)) rfl
end GlobalTheory.SS.PrincIsog
