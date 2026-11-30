-- Prove2me | solution 1 for GlobalTheory.UT.ExactTerm.exists_gen_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:17:01.49044+00:00
-- url     : https://prove2.me/submissions/1a517f1a-7ab1-4e59-851b-c6f764d0c797

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGeneratorNeZero
import Theorems.hex_8b.hex_90.Thm_GlobalTheory_UT_ExactTerm_isUnit_gs_iff
import Theorems.hex_23.hex_11.Thm_P2M_GlobalTheory_UT_CoefBasic_exists_good__0c0484e460d1
import Theorems.hex_60.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_pullSec
import Theorems.hex_19.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_DVR_eq_top_of_closedPoint_mem
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ad.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_pullSec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.ExactTerm
open GlobalTheory.ThetaPtMove
namespace GlobalTheory.UT.ExactTerm
theorem _root_.solution {X Y : Scheme.{0}} {L : LB X} (hL : L.IsLB) {K : Type} [Fintype K] {φ : K → (Y ⟶ X)}
    {ε : K → ℤ} (s : LB.Sec (LB.LinComb L φ ε)) {O : Type} [CommRing O] [IsLocalRing O]
    (m : Spec (CommRingCat.of O) ⟶ Y)
    (h : ∀ z J, Good L z J → IsUnit (sval s (Spec.map (CommRingCat.ofHom (residue O)) ≫ m) z J)) :
    ∃ t : LB.Gen (LB.LinComb L (fun k => m ≫ φ k) ε), t.IsGen ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Spec (CommRingCat.of O)) (z : Z) (J), Good L z J →
        (val t r z J).val = sval s (r ≫ m) z J := by
  let s' := pullSec L φ ε s m
  let z₀ : Spec (CommRingCat.of (ResidueField O)) := closedPoint (ResidueField O)
  obtain ⟨J₀, hJ₀⟩ := CoefBasic.exists_good' hL z₀
  have h₀ := h z₀ J₀ hJ₀
  rw [← SectionScalarValuation.sval_pullSec φ ε s m _ z₀ hJ₀] at h₀
  have h₁ := (isUnit_gs_iff _ z₀ _ (hJ₀.mem (fun k => m ≫ φ k) _) _).1 h₀
  have e : Spec.map (CommRingCat.ofHom (residue O)) z₀ = closedPoint O := IsLocalRing.comap_closedPoint (residue O)
  rw [e] at h₁
  have h₂ := eq_top_of_closedPoint_mem _ h₁
  have hu : ∀ j, IsUnit (s'.f j) := fun j => (Spec (CommRingCat.of O)).toRingedSpace.isUnit_of_isUnit_germ _ _
    fun y hy => by
      have hy₀ := h₂.ge (Set.mem_univ y)
      have hy₁ := Scheme.basicOpen_le _ _ hy₀
      have q := sec_trans s' (𝟙 _) y hy hy₁
      exact (congrArg IsUnit ((gs_eq (𝟙 _) y (LB.wchart L (fun k => m ≫ φ k) j) hy _).symm.trans q)).mpr
        ((Units.isUnit _).mul ((isUnit_gs_iff (𝟙 _) y _ hy₁ _).2 hy₀))
  refine ⟨⟨fun j => (hu j).unit⟩, fun i j => Units.ext (s'.compat i j), fun Z r z J hJ => ?_⟩
  exact (gs_unit r z _ (hJ.mem (fun k => m ≫ φ k) r) _).symm.trans (SectionScalarValuation.sval_pullSec φ ε s m r z hJ)
end GlobalTheory.UT.ExactTerm
