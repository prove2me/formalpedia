-- Prove2me | solution 1 for GlobalTheory.SS.AmpSub.exists_chart_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:46:11.459243+00:00
-- url     : https://prove2.me/submissions/9eb91590-50a7-44f4-bc25-e250ad1812db

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulPullOfCubeOfSymm
import Definitions.hex_89.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AmpleCubPullAndPullPow
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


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
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.AmpSub
namespace GlobalTheory.SS.AmpSub
theorem _root_.solution {X S : Scheme.{0}} {L : LB X} (hL : L.IsLB) [IsAffine S] [IsLocalRing Γ(S, ⊤)]
    (f : S ⟶ X) : ∃ i, ∀ y, f y ∈ L.U i := by
  obtain ⟨i, hi⟩ := exists_chart hL ((S.isoSpec.inv ≫ f) (IsLocalRing.closedPoint Γ(S, ⊤)))
  have e : (S.isoSpec.inv ≫ f) ⁻¹ᵁ L.U i = ⊤ := (IsLocalRing.closedPoint_mem_iff _).1 hi
  refine ⟨i, fun y => ?_⟩
  have : S.isoSpec.hom y ∈ (S.isoSpec.inv ≫ f) ⁻¹ᵁ L.U i := by rw [e]; trivial
  have h2 : (S.isoSpec.hom ≫ S.isoSpec.inv ≫ f) y ∈ L.U i := this
  rwa [Iso.hom_inv_id_assoc] at h2
end GlobalTheory.SS.AmpSub
