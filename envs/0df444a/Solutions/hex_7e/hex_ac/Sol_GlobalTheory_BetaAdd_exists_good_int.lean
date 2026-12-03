-- Prove2me | solution 1 for GlobalTheory.BetaAdd.exists_good_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:25:47.698301+00:00
-- url     : https://prove2.me/submissions/a8734039-d0ea-4738-b0f6-4cb51fdbbe0f

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValPsiZero
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Theorems.hex_19.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_DVR_eq_top_of_closedPoint_mem
import Theorems.hex_b3.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isDominant_jK
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BetaAdd
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.BetaAdd
theorem _root_.solution [IsLocalRing R] (D : DegPre R) (z : (TK R).left) :
    ∃ J, Good D.P.L z J ∧ ∀ x : Spec (CommRingCat.of R) ⟶ D.P.A.left, x ≫ D.P.A.hom = 𝟙 _ →
      ⊤ ≤ x ⁻¹ᵁ D.P.L.U (J (jK R ≫ x)) := by
  have : IsProper D.P.A.hom := D.P.isAb.proper
  have : IsDominant (jK R) := DVR.isDominant_jK
  choose pick hpk using fun x : Spec (CommRingCat.of R) ⟶ D.P.A.left => exists_chart D.P.isLB (x (closedPoint R))
  have htop : ∀ x : Spec (CommRingCat.of R) ⟶ D.P.A.left, ⊤ ≤ x ⁻¹ᵁ D.P.L.U (pick x) := fun x =>
    (DVR.eq_top_of_closedPoint_mem _ (hpk x)).ge
  obtain ⟨J, hJ, eJ⟩ := exists_good D.P.L D.P.isLB z
    (K := {x : Spec (CommRingCat.of R) ⟶ D.P.A.left // x ≫ D.P.A.hom = 𝟙 _}) (fun x => jK R ≫ x.1) (fun x => pick x.1)
    (fun a b h => congrArg pick (ext_of_isDominant_of_isSeparated D.P.A.hom (a.2.trans b.2.symm) (jK R) h))
    (fun x => htop x.1 (show jK R z ∈ (⊤ : (Spec (CommRingCat.of R)).Opens) from trivial))
  exact ⟨J, hJ, fun x hx => (eJ ⟨x, hx⟩).symm ▸ htop x⟩
end GlobalTheory.BetaAdd
