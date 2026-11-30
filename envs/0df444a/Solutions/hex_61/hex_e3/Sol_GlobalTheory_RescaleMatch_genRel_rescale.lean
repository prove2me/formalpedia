-- Prove2me | solution 1 for GlobalTheory.RescaleMatch.genRel_rescale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:15:20.634346+00:00
-- url     : https://prove2.me/submissions/78627d8c-0334-402f-9c03-d85652ba79ac

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_32.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRingActionOfIsPullDeg
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
import Definitions.hex_8a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcWitPsiOnBasicOpen
import Definitions.hex_e9.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDatumPullbackRescaledMatches
import Theorems.hex_e6.hex_de.Thm_GlobalTheory_ArcPsiOn_genRel_iff_val
import Theorems.hex_45.hex_de.Thm_GlobalTheory_ArcPull_psi_val
import Theorems.hex_b1.hex_56.Thm_GlobalTheory_TauTwist_unitAt_spMap
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_76.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_val
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open GlobalTheory.ModelData
open GlobalTheory GlobalTheory.RescaleMatch
namespace GlobalTheory.RescaleMatch
theorem _root_.solution {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {f : R →+* R'}
    {D : DegPre R} {D' : DegPre R'} (hD : IsPullDeg f D D') (q : D'.X → (FractionRing R')ˣ) (F : Type) [Field F]
    [Algebra (FractionRing R') F] [Algebra (FractionRing R) F]
    (hF : ∀ x, algebraMap (FractionRing R) F (algebraMap R _ x) = algebraMap (FractionRing R') F (algebraMap R' _ (f x)))
    (x : D'.X) :
    GenRel hD.w (LB.pullGen _ _ _ ((TauTwist.rescale D' q).psi x) (jFK (R := R') F))
      (LB.pullGen _ _ _ (D.psi (hD.xe x)) (jFK (R := R) F)) (algebraMap (FractionRing R') F (q x)) := by
  have hj : jFK (R := R') F ≫ jK R' ≫ spMap f = jFK (R := R) F ≫ jK R :=
    (congrArg (_ ≫ ·) (Geo.Tor.spMap_comp f _).symm).trans ((Geo.Tor.spMap_comp _ _).symm.trans
      ((congrArg spMap (RingHom.ext fun x => (hF x).symm)).trans (Geo.Tor.spMap_comp _ _)))
  have hx : D'.xK x ≫ PsiEvenPull.proj hD = jK R' ≫ specOf f ≫ (D.c (hD.xe x)).left := by
    rw [← hD.c_pr x, ← Category.assoc]; rfl
  have hpt : (jFK (R := R') F ≫ D'.xK x) ≫ PsiEvenPull.proj hD = jFK (R := R) F ≫ D.xK (hD.xe x) := by
    rw [Category.assoc, hx, ← Category.assoc (jK R'), ← Category.assoc]
    exact (congrArg (· ≫ _) hj).trans (Category.assoc _ _ _)
  have z : Sp F := (default : PrimeSpectrum F)
  refine (ArcPsiOn.genRel_iff_val D'.P.isLB D.P.isLB hD.w _ _ _ z).2 ⟨hpt, fun J J' hJ hJ' => ?_⟩
  have e := ArcPull.psi_val hD (jFK (R := R) F) (jFK (R := R') F) hj hJ hJ' x
  have e₁ := TauTwist.val_psi_rescale q x (jFK (R := R') F) hJ'
  have e₂ := TauTwist.unitAt_spMap (𝟙 (Sp F)) (algebraMap (FractionRing R') F) z (q x)
  rw [Category.id_comp] at e₂
  have e₃ : (TauTwist.unitAt (𝟙 (Sp F)) z (Units.map (algebraMap (FractionRing R') F).toMonoidHom (q x))).val =
      toStk z (algebraMap (FractionRing R') F (q x)) := gm_val _ z ⊤ trivial _
  rw [zpow_neg_one, ← e₃, ← Units.val_mul]
  exact congrArg Units.val ((congrArg₂ (· * ·) rfl (((val_pull hJ' _ _ _).trans (by rw [Category.id_comp])).trans e₁)).trans
    ((mul_left_comm _ _ _).trans (congrArg₂ (· * ·) e₂
      (e.symm.trans ((val_pull hJ _ _ _).trans (by rw [Category.id_comp])).symm))))
end GlobalTheory.RescaleMatch
