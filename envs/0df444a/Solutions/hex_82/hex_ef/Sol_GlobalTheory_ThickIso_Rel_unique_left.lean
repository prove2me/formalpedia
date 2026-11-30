-- Prove2me | solution 1 for GlobalTheory.ThickIso.Rel.unique_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:29:21.671811+00:00
-- url     : https://prove2.me/submissions/86dc7db2-451a-4f67-af03-53e8672dab72

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPull
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
import Theorems.hex_cf.hex_33.Thm_P2M_GlobalTheory_ThickIso_O__congr_43baebe4417b
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_de.hex_03.Thm_GlobalTheory_LevelCompat_mono_fstG
import Theorems.hex_8a.hex_89.Thm_GlobalTheory_TorusCoord_appTop_eq_of_gm
import Theorems.hex_b0.hex_67.Thm_GlobalTheory_TorusCoord_exists_torus
import Theorems.hex_f4.hex_da.Thm_GlobalTheory_TorusCoord_val_torus
import Theorems.hex_bd.hex_52.Thm_P2M_GlobalTheory_TorusCoordPull_exists_good__38f148e1dff0
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ThickIso
open GlobalTheory.TorusCoord GlobalTheory.TorusCoordPull
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegPre R}
variable (hD : IsPullDeg (RingHom.id R) D D')
private theorem gtCoord_point_ext' {e : ℕ} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
    (g : GtCoord I D e G) {W : Scheme.{0}} {x y : W ⟶ (thickObj R I e G).left}
    (hA : x ≫ g.pG.left = y ≫ g.pG.left)
    (hV : ∀ (χ : D.X) (w : W) J, Good D.P.L w J → val (g.t χ) x w J = val (g.t χ) y w J) : x = y := by
  have hq : x ≫ g.q.left = y ≫ g.q.left := by
    have : Mono (DegPre.prBe I D e).left := GlobalTheory.LevelCompat.mono_fstG I e D.P.A
    rw [← cancel_mono (DegPre.prBe I D e).left]
    simpa [GtCoord.pG, Category.assoc] using hA
  have hxy : x ≫ (thickObj R I e G).hom = y ≫ (thickObj R I e G).hom := by
    rw [← Over.w g.q]
    simp only [← Category.assoc, hq]
  let Z : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) := Over.mk (y ≫ (thickObj R I e G).hom)
  let a : Z ⟶ thickObj R I e G := Over.homMk x hxy
  let b : Z ⟶ thickObj R I e G := Over.homMk y
  obtain ⟨τ, hτ⟩ := exists_torus g a b (by ext; exact hq)
  have := g.i_hom
  have h1i : (1 : Z ⟶ WeightPf.Te D I e) ≫ g.i = 1 := by simp
  have hc : ∀ (χ : D.X) (z : W),
      gm τ.left z ⊤ (charUnit _ D.X χ) = gm (1 : Z ⟶ WeightPf.Te D I e).left z ⊤ (charUnit _ D.X χ) := by
    intro χ z
    obtain ⟨J, hJ⟩ := TorusCoordPull.exists_good' D.P.isLB z
    have e1 := val_torus g χ hJ τ b
    have e0 := val_torus g χ hJ 1 b
    rw [← hτ] at e1
    rw [h1i, _root_.one_mul] at e0
    have ex : val (g.t χ) a.left z J = val (g.t χ) b.left z J := hV χ z J hJ
    rw [ex] at e1
    exact (mul_eq_right.mp e1.symm).trans (mul_eq_right.mp e0.symm).symm
  have hc' : ∀ χ : D.X, τ.left.appTop.hom (charUnit _ D.X χ).val =
      (1 : Z ⟶ WeightPf.Te D I e).left.appTop.hom (charUnit _ D.X χ).val := fun χ =>
    appTop_eq_of_gm _ _ _ (hc χ)
  have hτ1 : τ = 1 := by
    ext1
    apply pullback.hom_ext
    · have key : ∀ χ : D.X, (τ.left ≫ pullback.fst _ _).appTop.hom
            ((Scheme.ΓSpecIso (torusRing ZU D.X)).inv.hom (AddMonoidAlgebra.single χ 1)) =
          ((1 : Z ⟶ WeightPf.Te D I e).left ≫ pullback.fst _ _).appTop.hom
            ((Scheme.ΓSpecIso (torusRing ZU D.X)).inv.hom (AddMonoidAlgebra.single χ 1)) := by
        intro χ
        have hz := appTop_eq_of_gm (τ.left ≫ pullback.fst _ _) ((1 : Z ⟶ WeightPf.Te D I e).left ≫ pullback.fst _ _)
          (Units.map (Scheme.ΓSpecIso (torusRing ZU D.X)).inv.hom.toMonoidHom
            (Units.map (AddMonoidAlgebra.of ZU D.X) (toUnits (Multiplicative.ofAdd χ)))) (fun z => by
            have h := hc χ z
            unfold charUnit at h
            erw [gm_res, gm_res, gm_pull, gm_pull] at h
            · exact h
            all_goals simp)
        simpa using hz
      have : IsAffine (splitTorusAff ZU D.X).left := by
        unfold splitTorusAff
        exact inferInstanceAs (IsAffine (Spec _))
      apply ext_of_isAffine
      refine (cancel_epi (Scheme.ΓSpecIso (torusRing ZU D.X)).inv).mp ?_
      apply CommRingCat.hom_ext
      apply AddMonoidAlgebra.ringHom_ext
      · intro b
        obtain ⟨n⟩ := b
        have hn : (AddMonoidAlgebra.single 0 (ULift.up n) : AddMonoidAlgebra (ULift.{0} ℤ) D.X) =
            ((n : ℤ) : AddMonoidAlgebra (ULift.{0} ℤ) D.X) := by
          rw [AddMonoidAlgebra.intCast_def]
          rfl
        simp only [hn, map_intCast]
      · intro χ
        exact key χ
    · exact (Over.w τ).trans (Over.w (1 : Z ⟶ WeightPf.Te D I e)).symm
  have hab : a = b := by rw [hτ, hτ1, h1i, _root_.one_mul]
  exact congrArg Over.Hom.left hab
section Level
variable {e : ℕ} {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  (g : GtCoord I D e G) (g' : GtCoord I D' e G')
variable {hD g g'}
variable (hD g g')
variable {hD g g'}
end Level
end GlobalTheory.ThickIso
namespace GlobalTheory
open NumberField ThickIso TorusCoordPull
end GlobalTheory
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThickIso
open GlobalTheory.TorusCoord GlobalTheory.TorusCoordPull
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegPre R}
variable (hD : IsPullDeg (RingHom.id R) D D')
variable {e : ℕ} {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  (g : GtCoord I D e G) (g' : GtCoord I D' e G')
variable {hD g g'}
namespace GlobalTheory.ThickIso
namespace Rel
theorem _root_.solution {W : Scheme.{0}} {x' y' : W ⟶ (thickObj R I e G').left} {x : W ⟶ (thickObj R I e G).left}
    (h₁ : Rel hD g g' x' x) (h₂ : Rel hD g g' y' x) : x' = y' := by
  have hA : x' ≫ g'.pG.left = y' ≫ g'.pG.left := (cancel_mono (abMap hD)).mp (h₁.1.trans h₂.1.symm)
  have hV : ∀ (χ : D'.X) (w : W) J', Good D'.P.L w J' → val (g'.t χ) x' w J' = val (g'.t χ) y' w J' := by
    intro χ w J' hJ'
    obtain ⟨J, hJ⟩ := TorusCoordPull.exists_good' D.P.isLB w
    have e1 := h₁.2 χ w J J' hJ hJ'
    have e2 := h₂.2 χ w J J' hJ hJ'
    have hp : ∀ k, x' ≫ D'.Oφ g'.pG χ k = y' ≫ D'.Oφ g'.pG χ k := fun k => Oφ_congr g'.pG g'.pG x' y' hA χ k
    simp only [hp] at e1
    exact mul_left_cancel (e1.symm.trans e2)
  exact gtCoord_point_ext' g' hA hV
end Rel
end GlobalTheory.ThickIso
