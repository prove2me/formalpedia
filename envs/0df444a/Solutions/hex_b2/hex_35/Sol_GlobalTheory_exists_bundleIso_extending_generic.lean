-- Prove2me | solution 1 for GlobalTheory.exists_bundleIso_extending_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:22:01.688408+00:00
-- url     : https://prove2.me/submissions/9f559755-856c-4711-9c81-ef9a3c6b816c

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_8a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompletedPointOfThickenings
import Definitions.hex_81.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePointsStatement
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_99.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsBundleIsoExtendingGeneric
import Theorems.hex_36.hex_09.Thm_GlobalTheory_BundleExt_exists_iso_of_flat
import Theorems.hex_ce.hex_ad.Thm_GlobalTheory_BundleExt_square_of_flat
import Theorems.hex_9f.hex_01.Thm_GlobalTheory_BundleExt_range_thick
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_0b.hex_32.Thm_GlobalTheory_GenericExt_eq_closedPoint_of_not_mem_range
import Theorems.hex_da.hex_38.Thm_GlobalTheory_GenericExt_isOpenImmersion_jK
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_fd.hex_c9.Thm_GlobalTheory_T_generic_iso_agrees_on_complete_points_alt
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_21.hex_55.Thm_GlobalTheory_exists_completed_point_of_thickenings
import Theorems.hex_5c.hex_75.Thm_GlobalTheory_isIntegral_left_of_isSemiAbelian
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_b3.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isDominant_jK
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory.BundleExt
namespace GlobalTheory
theorem _root_.solution : Laws → Laws2 → ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (I : Ideal R), AdmBase R I → I = IsLocalRing.maximalIdeal R → ∀ (D D' : DegData R I) (A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G G' : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ (U : Unif I D A G) (U' : Unif I D' A' G') (hD : IsPullDeg (RingHom.id R) D.toPre D'.toPre) (j : ∀ e : ℕ, thickObj R I e G' ≅ thickObj R I e G), (∀ e : ℕ, IsMonHom (j e).hom ∧ thickMap R I e G' ≫ (j (e + 1)).hom.left = (j e).hom.left ≫ thickMap R I e G ∧ (U'.gt e).pG.left ≫ (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf (RingHom.id R))) = (j e).hom.left ≫ (U.gt e).pG.left ∧ ∀ x : D'.toPre.X, (∀ κ : Fin 4, D'.toPre.Oφ (U'.gt e).pG x κ ≫ (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf (RingHom.id R))) = (j e).hom.left ≫ D.toPre.Oφ (U.gt e).pG (hD.xe x) κ) ∧ PMaps hD.w (D'.toPre.Oφ (U'.gt e).pG x) (D.toPre.Oφ (U.gt e).pG (hD.xe x)) Oinvε ((U'.gt e).t x) ((U.gt e).t (hD.xe x)) (j e).hom.left) → ∀ (ΦK : (Over.pullback (jK R)).obj G' ≅ (Over.pullback (jK R)).obj G) (wK : LB.Iso (U'.LG.L.pull (pullback.fst G'.hom (jK R))) (U.LG.L.pull (ΦK.hom.left ≫ pullback.fst G.hom (jK R)))), (wK.IsGen ∧ ∀ (k : ℕ), 1 ≤ k → ∀ (σ' : H0 U'.LG.L k) (σ : H0 U.LG.L k), (∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e G').left) (z : Z) (jM : D.toPre.P.L.ι) (jM' : D'.toPre.P.L.ι) (jL : U.LG.L.ι) (jL' : U'.LG.L.ι), (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf (RingHom.id R))) ((U'.gt e).pG.left (r z)) ∈ D.toPre.P.L.U jM → (U'.gt e).pG.left (r z) ∈ D'.toPre.P.L.U jM' → (fstG I e G).left ((j e).hom.left (r z)) ∈ U.LG.L.U jL → (fstG I e G').left (r z) ∈ U'.LG.L.U jL' → (Geo.Tor.gw (U.w e) (r ≫ (j e).hom.left) z jM (fun _ => jL) ^ k).val * gs (r ≫ (j e).hom.left ≫ (fstG I e G).left) z (LB.wchart U.LG.L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => jL)) (σ.f (fun _ => jL)) = ((Geo.Tor.gw hD.w (r ≫ (U'.gt e).pG.left) z jM jM' * Geo.Tor.gw (U'.w e) r z jM' (fun _ => jL')) ^ k).val * gs (r ≫ (fstG I e G').left) z (LB.wchart U'.LG.L (fun _ : Fin 1 => 𝟙 G'.left) (fun _ => jL')) (σ'.f (fun _ => jL'))) → ∀ (Z : Scheme.{0}) (r : Z ⟶ ((Over.pullback (jK R)).obj G').left) (z : Z) (jL : U.LG.L.ι) (jL' : U'.LG.L.ι), (r ≫ ΦK.hom.left ≫ pullback.fst G.hom (jK R)) z ∈ U.LG.L.U jL → (r ≫ pullback.fst G'.hom (jK R)) z ∈ U'.LG.L.U jL' → gs (r ≫ ΦK.hom.left ≫ pullback.fst G.hom (jK R)) z (LB.wchart U.LG.L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => jL)) (σ.f (fun _ => jL)) = (Geo.Tor.gw wK r z jL (fun _ => jL') ^ k).val * gs (r ≫ pullback.fst G'.hom (jK R)) z (LB.wchart U'.LG.L (fun _ : Fin 1 => 𝟙 G'.left) (fun _ => jL')) (σ'.f (fun _ => jL'))) → ∀ ψ : G' ≅ G, (IsMonHom ψ.hom ∧ (Over.pullback (jK R)).map ψ.hom = ΦK.hom ∧ ∀ e : ℕ, (fstG I e G').left ≫ ψ.hom.left = (j e).hom.left ≫ (fstG I e G).left) → ∃ wL : LB.Iso U'.LG.L (U.LG.L.pull ψ.hom.left), wL.IsGen ∧ ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e G').left) (z : Z) (jM : D.toPre.P.L.ι) (jM' : D'.toPre.P.L.ι) (jL : U.LG.L.ι) (jL' : U'.LG.L.ι), (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf (RingHom.id R))) ((U'.gt e).pG.left (r z)) ∈ D.toPre.P.L.U jM → (U'.gt e).pG.left (r z) ∈ D'.toPre.P.L.U jM' → (fstG I e G).left ((j e).hom.left (r z)) ∈ U.LG.L.U jL → (fstG I e G').left (r z) ∈ U'.LG.L.U jL' → Geo.Tor.gw hD.w (r ≫ (U'.gt e).pG.left) z jM jM' * Geo.Tor.gw (U'.w e) r z jM' (fun _ => jL') = Geo.Tor.gw (U.w e) (r ≫ (j e).hom.left) z jM (fun _ => jL) * Geo.Tor.gw wL (r ≫ (fstG I e G').left) z jL jL' := by
  intro h₁ h₂ R _ _ _ I hI hIm D D' A A' G G' _ _ _ _ hG hG' U U' hD j hj ΦK wK hw ψ ⟨_, hψ, hψe⟩
  have := hG'.smooth
  have : IsIntegral G'.left := GlobalTheory.isIntegral_left_of_isSemiAbelian G'
  have : IsLocallyNoetherian G'.left := LocallyOfFiniteType.isLocallyNoetherian G'.hom
  have := GlobalTheory.GenericExt.isOpenImmersion_jK R
  have : IsDominant (jK R) := DVR.isDominant_jK
  have := IsSchemeTheoreticallyDominant.of_isDominant (jK R)
  have : IsDominant (pullback.fst G'.hom (jK R)) := inferInstance
  have hF : ΦK.hom.left ≫ pullback.fst G.hom (jK R) = pullback.fst G'.hom (jK R) ≫ ψ.hom.left := by
    rw [← hψ]
    exact pullback.lift_fst _ _ _
  have hsp : ∀ y : G'.left, G'.hom y ∈ PrimeSpectrum.zeroLocus (I : Set R) → ∃ x, (fstG I 0 G').left x = y :=
    fun y hy => by
      rw [← range_thick R I 0] at hy
      exact (Scheme.Pullback.range_fst G'.hom (thick R I 0)).ge hy
  have pts := GlobalTheory.exists_completed_point_of_thickenings R I hI hIm D D' A A' G G' hG hG' U U' hD j hj
  have fml := GlobalTheory.T.generic_iso_agrees_on_complete_points_alt h₁ h₂ R I hI hIm D D' A A' G G' hG hG' U U' hD j hj ΦK wK hw
  obtain ⟨wL, hwL, hv⟩ := exists_iso_of_flat (pullback.fst G'.hom (jK R)) U.LG.isLB U'.LG.isLB ψ.hom.left _ hF wK
    hw.1 fun y hy => by
      obtain ⟨x, rfl⟩ := hsp y (by
        have h₀ := GlobalTheory.GenericExt.eq_closedPoint_of_not_mem_range R (G'.hom y) fun h => hy (by
          rw [Scheme.Pullback.range_fst]; exact h)
        exact (hIm.trans (congrArg PrimeSpectrum.asIdeal h₀).symm).le)
      obtain ⟨B, _, _, g', g, jL, jL', hB, -, hg', ⟨p, hp⟩, H⟩ := pts x
      obtain ⟨v, hv, -⟩ := fml B g' g jL jL' hB H
      refine ⟨_, g', jL, jL', v, hg', ⟨p, hp⟩, ?_, ?_, fun Z ρ r h => (hv Z ρ r h).2⟩
      · obtain ⟨z, rfl, rfl⟩ :=
          Scheme.Pullback.exists_preimage_pullback (f := (fstG I 0 G').left) (g := g') x p hp.symm
        have e := H.2.2.2.2 0 _ _ _ (pullback.condition (f := (fstG I 0 G').left) (g := g'))
        have e' := congrArg (fun f => f z) ((congrArg (_ ≫ ·) (hψe 0)).trans e)
        exact (congrArg (· ∈ U.LG.L.U jL) e').mpr (H.2.2.2.1 trivial)
      · rw [← hp]; exact H.2.2.1 trivial
  refine ⟨wL, hwL, fun e Z r z jM jM' jL jL' m₁ m₂ m₃ m₄ => ?_⟩
  obtain ⟨x, hx⟩ := hsp ((fstG I e G').left (r z)) (by
    rw [← range_thick R I e]
    exact (Scheme.Pullback.range_fst G'.hom (thick R I e)).le ⟨r z, rfl⟩)
  obtain ⟨B, _, _, g', g, j₀, k₀, hB, -, hg', hp, H⟩ := pts x
  obtain ⟨v, hv₁, hv₂⟩ := fml B g' g j₀ k₀ hB H
  exact square_of_flat D.toPre.P.isLB D'.toPre.P.isLB (hψe e) hD.w (U.w_gen e) (U'.w_gen e) hwL (hj e).2.2.1
    g' g j₀ k₀ v H.2.2.1 H.2.2.2.1 (H.2.2.2.2 e) (hv _ g' j₀ k₀ v hg' fun Z ρ r h => (hv₁ Z ρ r h).2) (hv₂ e)
    r z (hx ▸ hp) jM jM' jL jL' m₁ m₂ m₃ m₄
end GlobalTheory
