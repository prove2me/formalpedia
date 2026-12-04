-- Prove2me | solution 1 for P2M_GlobalTheory_ArcDataDescent_pmaps_psi__8b62b1f848ed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T12:18:49.679156+00:00
-- url     : https://prove2.me/submissions/1bb0974b-0664-4396-9da6-79c7c557d42b

import Mathlib
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfPoints
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsQkPullEquiv
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_85.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsWitOfPull
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_c6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcDataSpecialiseAtUniformiser
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_32.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRingActionOfIsPullDeg
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_7e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPelUnifPull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9e.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pmaps_psi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ArcDataDescent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.ArcDataDescent
theorem _root_.solution {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {g : R →+* R'}
    {D : DegPre R} {D' : DegPre R'} (hD : IsPullDeg g D D') {F : Type} [Field F] [Algebra (FractionRing R) F]
    [Algebra (FractionRing R') F] (hj : jFK (R := R') F ≫ jK R' ≫ spMap g = jFK (R := R) F ≫ jK R) {χ' : D'.X} {χ : D.X}
    (e : hD.xe χ' = χ) :
    (jFK (R := R') F ≫ D'.xK χ') ≫ hD.e.hom.left ≫ pullback.fst D.P.A.hom (specOf g) = 𝟙 _ ≫ jFK (R := R) F ≫ D.xK χ ∧
    PMaps hD.w (K := PUnit) (fun _ => jFK (R := R') F ≫ D'.xK χ') (fun _ => jFK (R := R) F ≫ D.xK χ)
      (fun _ => -1) (LB.pullGen _ _ _ (D'.psi χ') (jFK (R := R') F))
      (LB.pullGen _ _ _ (D.psi χ) (jFK (R := R) F)) (𝟙 _) := by
  subst e
  refine ⟨?_, pmaps_psi hD F hj χ'⟩
  have hx : D'.xK χ' ≫ hD.e.hom.left ≫ pullback.fst D.P.A.hom (specOf g) =
      jK R' ≫ specOf g ≫ (D.c (hD.xe χ')).left := by
    rw [← hD.c_pr, ← Category.assoc]; rfl
  rw [Category.id_comp, Category.assoc, hx, ← Category.assoc (jK R'), ← Category.assoc]
  exact (congrArg (· ≫ _) hj).trans (Category.assoc _ _ _)
end GlobalTheory.ArcDataDescent
