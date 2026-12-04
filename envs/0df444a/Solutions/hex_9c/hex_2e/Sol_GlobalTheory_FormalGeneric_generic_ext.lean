-- Prove2me | solution 1 for GlobalTheory.FormalGeneric.generic_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:18:29.149244+00:00
-- url     : https://prove2.me/submissions/87848825-e8b1-46fe-a4d0-dcbe8f64bcce

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtOfSecPullEq
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_e3.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePoints
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FormalGeneric_hom_ext_of_germs
import Theorems.hex_d9.hex_d8.Thm_GlobalTheory_Algebraise_exists_cover
import Theorems.hex_84.hex_bb.Thm_GlobalTheory_Algebraise_exists_down
import Theorems.hex_ee.hex_76.Thm_GlobalTheory_Algebraise_exists_swap
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a8.hex_3d.Thm_GlobalTheory_SectionRingIso_mem_ch
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3f.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_down
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalGeneric
open SectionRingIso (vl ch mem_ch)
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))}
  [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.FormalGeneric
theorem _root_.solution (hA : AmpleSt) (U : UnifPre I D A G) {Z : Scheme.{0}} (q₁ q₂ : Z ⟶ pullback G.hom (jK R))
    (H : ∀ z : Z, ∃ (j₁ j₂ : U.LG.L.ι) (u : (Z.presheaf.stalk z)ˣ), pullback.fst G.hom (jK R) (q₁ z) ∈ U.LG.L.U j₁ ∧
      pullback.fst G.hom (jK R) (q₂ z) ∈ U.LG.L.U j₂ ∧
      ∀ k : ℕ, 1 ≤ k → ∀ s : U.SecK k, vK s q₁ z j₁ = (u ^ k).val * vK s q₂ z j₂) : q₁ = q₂ := by
  have : IsProper A.A.hom := A.isAb.proper
  have : CompactSpace A.A.left := QuasiCompact.compactSpace_of_compactSpace A.A.hom
  have : QuasiSeparatedSpace A.A.left := quasiSeparatedSpace_of_quasiSeparated A.A.hom
  obtain ⟨gn, hgn, w, hw⟩ : ∃ (gn : pullback G.hom (jK R) ⟶ A.A.left) (_ : Mono gn)
      (w : LB.Iso (A.L.pull gn) (U.LG.L.pull (pullback.fst G.hom (jK R)))), w.IsGen :=
    ⟨U.gen.hom.left, inferInstanceAs (Mono ((Over.forget _).map U.gen.hom)), U.ext⟩
  obtain ⟨w', hw', -⟩ := Algebraise.exists_swap _ _ w hw (𝟙 _) _ _ (Category.id_comp _) (Category.id_comp _)
  obtain ⟨κ, t, hcov, haff⟩ := Algebraise.exists_cover hA A 4 le_rfl
  rw [← cancel_mono gn]
  refine (hom_ext_of_germs A.isLB (by norm_num) t hcov haff (q₂ ≫ gn) (q₁ ≫ gn) fun z j j' hj hj' => ?_).symm
  obtain ⟨j₁, j₂, u, m₁, m₂, hu⟩ := H z
  refine ⟨Geo.Tor.gw w' q₁ z j (fun _ => j₁) * u * (Geo.Tor.gw w' q₂ z j' (fun _ => j₂))⁻¹, fun n hn a => ?_⟩
  obtain ⟨s, hs⟩ := Algebraise.exists_down A.isLB U.LG.isLB gn _ w' hw' a
  have key : ∀ {T : Type} [CommRing T] (a b c : Tˣ) (x : T),
      a.val ^ n * ((b ^ n).val * x) = ((a * b * c⁻¹) ^ n).val * (c.val ^ n * x) := fun a b c x => by
    rw [mul_pow, mul_pow, inv_pow, Units.val_mul, Units.val_mul, ← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val, _root_.mul_assoc, Units.inv_mul_cancel_left, _root_.mul_assoc]
  exact (hs Z q₁ z j j₁ hj m₁).trans ((congrArg (_ * ·) (hu n hn s)).trans ((key _ _ _ _).trans
    (congrArg (_ * ·) (hs Z q₂ z j' j₂ hj' m₂).symm)))
end GlobalTheory.FormalGeneric
