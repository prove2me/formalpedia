-- Prove2me | solution 1 for GlobalTheory.ValuesTorsion.norm_valF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:48:34.405152+00:00
-- url     : https://prove2.me/submissions/86e972ac-de73-4a14-8a04-7badd2d01ffd

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_e6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePointsStatement
import Definitions.hex_d8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorsionLift
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGeneratorNeZero
import Definitions.hex_83.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingHenselianAndSmoothPointsLift
import Definitions.hex_ba.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalPolarisationVolumeFormSymmetricAmple
import Definitions.hex_42.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsProjectiveRep
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_bc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesTorsionPairingSeparationIntegra
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_19.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_DVR_eq_top_of_closedPoint_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ValuesTorsion
open IsLocalRing GlobalTheory.UT.ExactTerm
variable {C : Type} [NormedField C] (S : ValuationSubring C)
variable {S} (hS : ∀ x, x ∈ S ↔ ‖x‖ ≤ 1)
include hS
namespace GlobalTheory.ValuesTorsion
theorem _root_.solution {X : Scheme.{0}} (x : Sp S ⟶ X) (U : X.Opens) (a : Γ(X, U))
    (ha : x (closedPoint S) ∈ X.basicOpen a) : ‖valF (spMap S.subtype ≫ x) U a‖ = 1 := by
  have h₁ : x ⁻¹ᵁ X.basicOpen a = ⊤ := DVR.eq_top_of_closedPoint_mem _ ha
  have ht : ⊤ ≤ x ⁻¹ᵁ U := fun q _ => X.basicOpen_le a (h₁.ge (Set.mem_univ q))
  have h' : ⊤ ≤ (spMap S.subtype ≫ x) ⁻¹ᵁ U := fun q _ => ht (Set.mem_univ (spMap S.subtype q))
  have hu : IsUnit ((x.appLE U ⊤ ht).hom a) := by
    refine (Sp S).toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy => ((Sp S).mem_basicOpen _ y hy).1 ?_
    rw [Scheme.basicOpen_appLE, h₁]
    exact ⟨trivial, trivial⟩
  obtain ⟨u, hu⟩ := hu.map (Scheme.ΓSpecIso (CommRingCat.of S)).hom.hom
  have e : (spMap S.subtype ≫ x).appLE U ⊤ h' ≫ (Scheme.ΓSpecIso (CommRingCat.of C)).hom =
      x.appLE U ⊤ ht ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom ≫ CommRingCat.ofHom S.subtype := by
    rw [← Scheme.ΓSpecIso_naturality, ← Scheme.Hom.appLE_comp_appLE (spMap S.subtype) x U ⊤ ⊤ ht le_rfl,
      Category.assoc]
    rfl
  have e' : valF (spMap S.subtype ≫ x) U a = S.subtype u.val := by
    rw [valF, dif_pos h', hu]
    exact congrArg (fun g => g.hom a) e
  have m : ‖S.subtype u.val‖ * ‖S.subtype u.inv‖ = 1 := by
    rw [← norm_mul, ← map_mul]
    exact (congrArg (fun q => ‖S.subtype q‖) u.val_inv).trans (by rw [map_one, norm_one])
  have b₁ : ‖S.subtype u.val‖ ≤ 1 := (hS _).1 (show S from u.val).2
  have b₂ : ‖S.subtype u.inv‖ ≤ 1 := (hS _).1 (show S from u.inv).2
  rw [e']
  nlinarith [norm_nonneg (S.subtype u.val), norm_nonneg (S.subtype u.inv)]
end GlobalTheory.ValuesTorsion
