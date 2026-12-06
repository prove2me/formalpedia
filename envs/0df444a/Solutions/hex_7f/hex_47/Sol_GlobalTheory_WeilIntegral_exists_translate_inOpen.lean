-- Prove2me | solution 1 for GlobalTheory.WeilIntegral.exists_translate_inOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:57:11.911484+00:00
-- url     : https://prove2.me/submissions/83ff1039-cd64-4978-89bc-4617310bfdd9

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_83.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingHenselianAndSmoothPointsLift
import Definitions.hex_a5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslatesIntoHolds
import Theorems.hex_63.hex_da.Thm_GlobalTheory_WeilIntegral_exists_point_in_all
import Theorems.hex_c7.hex_7c.Thm_GlobalTheory_WeilIntegral_point_comp_transl
import Theorems.hex_1e.hex_39.Thm_GlobalTheory_WeilIntegral_transl_inv_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_fe.hex_8c.Thm_GlobalTheory_geometricallyIntegral_of_smooth_of_geometricallyConnected_fibres
import Theorems.hex_ff.hex_b6.Thm_GlobalTheory_valuationRing_henselian_and_lift_of_isAlgClosed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.HTLat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WeilIntegral
namespace GlobalTheory.WeilIntegral
theorem _root_.solution (O K : Type) [CommRing O] [IsDomain O] [ValuationRing O] [Field K]
    [IsAlgClosed K] [Algebra O K] [IsFractionRing O K] (G : Over (Sp O)) [GrpObj G] [Smooth G.hom]
    [GeometricallyConnected G.hom] (U : G.left.Opens) (x : G.left) (hx : x ∈ U)
    (hx' : G.hom x = IsLocalRing.closedPoint O) (J : Type) [Finite J] (a : J → (specO O O ⟶ G)) :
    ∃ z : specO O O ⟶ G, ∀ i, InOpen U (z * a i) := by
  obtain ⟨-, hk, hlift⟩ := valuationRing_henselian_and_lift_of_isAlgClosed O K
  have := geometricallyIntegral_of_smooth_of_geometricallyConnected_fibres G.hom
  have hr : spMap (IsLocalRing.residue O) (IsLocalRing.closedPoint (IsLocalRing.ResidueField O)) =
      IsLocalRing.closedPoint O := IsLocalRing.comap_closedPoint (IsLocalRing.residue O)
  obtain ⟨g, hg, hgU⟩ := exists_point_in_all G.hom (spMap (IsLocalRing.residue O))
    (fun i => (transl (a i)).left ⁻¹ᵁ U) fun i => ⟨(transl (a i)⁻¹).left x, by
      show (transl (a i)).left ((transl (a i)⁻¹).left x) ∈ U
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, transl_inv_comp]
      exact hx, by
      rw [← Scheme.Hom.comp_apply, Over.w, hx', hr]⟩
  obtain ⟨y, hy, hy'⟩ := hlift _ G.hom inferInstance g hg
  refine ⟨Over.homMk y (hy.trans specO_self_hom.symm), fun i => ?_⟩
  rw [← point_comp_transl]
  have h1 : (y ≫ (transl (a i)).left) (IsLocalRing.closedPoint O) ∈ U := by
    have e : g (IsLocalRing.closedPoint (IsLocalRing.ResidueField O)) = y (IsLocalRing.closedPoint O) := by
      rw [← hy', ← hr]
      rfl
    have := hgU i
    rw [e] at this
    exact this
  exact eq_top_iff.2 fun q _ =>
    ((IsLocalRing.specializes_closedPoint (R := O) q).map
      (y ≫ (transl (a i)).left).continuous).mem_open U.isOpen h1
end GlobalTheory.WeilIntegral
