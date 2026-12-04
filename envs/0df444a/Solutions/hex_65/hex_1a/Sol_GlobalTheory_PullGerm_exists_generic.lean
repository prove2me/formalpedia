-- Prove2me | solution 1 for GlobalTheory.PullGerm.exists_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:18:42.887695+00:00
-- url     : https://prove2.me/submissions/e902beaf-20a0-41d1-821f-ceda7501d6cb

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_65.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Jets_SurjectiveAppTopSqCube
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThreePointSeriesExponentialOfDefect
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StalkMapInjectiveOfFlat
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SurjectiveAppTop
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_PullGerm_endK_gK
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_1f.hex_16.Thm_GlobalTheory_FrameGeo_powGen_isGen
import Theorems.hex_8a.hex_66.Thm_GlobalTheory_FrameGeo_val_powGen
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_GenericCross_gs_scal
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PullGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt FB ev pt)
open GlobalTheory.FieldBaseChange (constVal gs_scal)
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G]
omit [IsDomain V] [IsDiscreteValuationRing V] [IsCommMonObj G]
namespace GlobalTheory.PullGerm
theorem _root_.solution (Lr : RigLB G) (f : G ⟶ G) (N k : ℕ)
    (mu : LB.Gen (LB.LinComb Lr.L (K := Fin 2) ![𝟙 G.left, f.left] ![(N : ℤ), -1])) (hmu : mu.IsGen)
    (hn : ∀ (Z : Scheme.{0}) (r : Z ⟶ Spec (CommRingCat.of V)) (z : Z) (J), Good Lr.L z J →
      val mu (r ≫ eSec G) z J = val (GeneratorPullback.powGen Lr.L _ _ Lr.rig (N - 1)) r z J) :
    ∃ u : LB.Gen (LB.LinComb Lr.L (K := Fin 2) ![gK, endK f ≫ gK] ![((k * N : ℕ) : ℤ), -(k : ℤ)]), u.IsGen ∧
      LB.Gen.Corr Lr.L _ _ _ _ (LB.pullGen Lr.L _ _ u unitK)
        (LB.pullGen Lr.L _ _ (GeneratorPullback.powGen Lr.L _ _ Lr.rig (k * (N - 1))) (jK V)) ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ pullback G.hom (jK V)) (z : Z) (J), Good Lr.L z J →
        val u r z J = val mu (r ≫ gK) z J ^ k := by
  obtain ⟨u, hu, vu⟩ := exists_gen Lr.isLB (K' := Fin 2) (φ' := ![gK, endK f ≫ gK])
    (ε' := ![((k * N : ℕ) : ℤ), -(k : ℤ)]) (fun U _ g => by
      rw [Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Category.comp_id, endK_gK, Nat.cast_mul, mul_neg,
        _root_.mul_one])
    (LB.pullGen Lr.L _ _ (GeneratorPullback.powGen Lr.L _ _ mu k) gK)
    (DVR.pullGen_isGen _ _ _ _ (FrameGeo.powGen_isGen _ _ _ _ hmu k) _)
  have vu' : ∀ (Z : Scheme.{0}) (r : Z ⟶ pullback G.hom (jK V)) (z : Z) (J), Good Lr.L z J →
      val u r z J = val mu (r ≫ gK) z J ^ k := fun Z r z J hJ => by
    rw [vu Z r z J hJ, val_pull hJ, FrameGeo.val_powGen]
  refine ⟨u, hu, corr_of_val Lr.isLB fun y J hJ => ?_, vu'⟩
  have e : (𝟙 _ ≫ unitK) ≫ (gK : _ ⟶ G.left) = (𝟙 _ ≫ jK V) ≫ eSec G := by
    rw [Category.id_comp, Category.id_comp]; exact pullback.lift_fst _ _ _
  rw [val_pull hJ, val_pull hJ, vu' _ _ y J hJ, e, hn _ _ y J hJ, FrameGeo.val_powGen, FrameGeo.val_powGen,
    ← pow_mul, mul_comm]
end GlobalTheory.PullGerm
