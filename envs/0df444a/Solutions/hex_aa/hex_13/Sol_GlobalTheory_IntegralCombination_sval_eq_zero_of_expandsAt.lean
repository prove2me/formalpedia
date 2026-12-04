-- Prove2me | solution 1 for GlobalTheory.IntegralCombination.sval_eq_zero_of_expandsAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:06:47.272903+00:00
-- url     : https://prove2.me/submissions/0064aeca-cccd-4a32-a2ac-91e4a1cd07ba

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPivot
import Definitions.hex_61.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralBasis
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_16.hex_96.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SvalEqZeroOfExpandsAt
import Theorems.hex_94.hex_44.Thm_GlobalTheory_IntegralCombination_expandsAt_zero
import Theorems.hex_63.hex_8c.Thm_GlobalTheory_FieldBaseChange_secScal_iff
import Theorems.hex_d4.hex_2f.Thm_GlobalTheory_FieldBaseChange_secScal_iff_val
import Theorems.hex_5f.hex_c2.Thm_GlobalTheory_FieldBaseChange_sval_pullOver
import Theorems.hex_55.hex_05.Thm_P2M_GlobalTheory_FieldBaseChange_gs_zero__47fb152d3439
import Theorems.hex_07.hex_f5.Thm_P2M_GlobalTheory_FieldBaseChange_sval_zero__c17798940263
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IntegralCombination
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange GlobalTheory.PullbackValuation
variable {V : Type} [CommRing V] [IsDomain V] {I : Ideal V} {D : DegData V I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing V)))} {G : Over (Spec (CommRingCat.of V))} [GrpObj G]
  [IsCommMonObj G]
namespace GlobalTheory.IntegralCombination
theorem _root_.solution (U : Unif I D A G) {k : ℕ} (hk : 1 ≤ k) (σ : SecG U.toUnifPre k)
    (h : ∀ e, U.ExpandsAt e k σ (fun α => (0 : SecAb D.toPre k α))) {Z : Scheme.{0}}
    (r : Z ⟶ pullback G.hom (jK V)) (z : Z) {J} (hJ : Good U.LG.L z J) :
    sval σ (r ≫ pullback.fst G.hom (jK V)) z J = 0 := by
  have hp : pullback.fst G.hom (jK V) ≫ G.hom = pullback.snd G.hom (jK V) ≫
      Spec.map (CommRingCat.ofHom (algebraMap V (FractionRing V))) := pullback.condition
  let π := pullOver U.LG.L (fun _ : Fin 1 => (k : ℤ)) hp (φ := fun _ => 𝟙 G.left)
    (φ' := fun _ => pullback.fst G.hom (jK V)) (fun _ => (Category.comp_id _).symm)
  have E : ∀ τ : SecG U.toUnifPre k, (∀ e, U.ExpandsAt e k τ (fun α => (0 : SecAb D.toPre k α))) →
      U.Expands k (π τ) 0 := fun τ hτ => by
    refine ⟨1, one_ne_zero, τ, _, ?_, fun α => ?_, hτ⟩
    · exact (secScal_iff hp _ U.LG.isLB _ _ _ (algebraMap V (FractionRing V)) rfl 1).2
        (by rw [map_one, one_smul])
    · refine (secScal_iff_val D.toPre.P.isLB _ _ _ _).2 fun y J hJ => ?_
      have e : sval ((0 : Fam D.toPre (FractionRing V) k).s α) (𝟙 _) y J = 0 := gs_zero' _ y _ (hJ.mem _ _)
      rw [e, mul_zero]
      exact sval_zero' (π := D.toPre.P.A.hom) hJ _
  have e : π σ = π 0 := ((U.expand k hk).2 0).unique (E σ h) (E 0 fun e => expandsAt_zero _ e k)
  rw [← sval_pullOver hp (φ' := fun _ => pullback.fst G.hom (jK V)) (fun _ => (Category.comp_id _).symm) σ r hJ]
  show sval (π σ) r z J = 0
  rw [e, map_zero, sval_zero' hJ]
end GlobalTheory.IntegralCombination
