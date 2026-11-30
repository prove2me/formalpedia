-- Prove2me | solution 1 for GlobalTheory.TorusCoord.val_t_mul_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:55:10.961799+00:00
-- url     : https://prove2.me/submissions/59d50cce-704b-4b1b-a740-8d7e2fbc35bc

import Mathlib
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_b3.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ESecStruct
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Theorems.hex_23.hex_bd.Thm_GlobalTheory_TorusCoord_indep_fst
import Theorems.hex_28.hex_88.Thm_GlobalTheory_TorusCoord_im_one
import Theorems.hex_8b.hex_28.Thm_GlobalTheory_TorusCoord_im_congr
import Theorems.hex_e8.hex_d8.Thm_GlobalTheory_TorusCoord_val_unit
import Theorems.hex_f4.hex_da.Thm_GlobalTheory_TorusCoord_val_torus
import Theorems.hex_8a.hex_89.Thm_GlobalTheory_TorusCoord_appTop_eq_of_gm
import Theorems.hex_c2.hex_d0.Thm_GlobalTheory_TorusCoord_gm_eq_of_appTop
import Theorems.hex_2c.hex_06.Thm_GlobalTheory_TorusCoord_snd_surj
import Theorems.hex_b0.hex_67.Thm_GlobalTheory_TorusCoord_exists_torus
import Theorems.hex_cc.hex_a9.Thm_GlobalTheory_TorusCoord_exists_univ_ratio
import Theorems.hex_37.hex_5c.Thm_GlobalTheory_TorusCoord_cancel_torus
import Theorems.hex_1b.hex_f8.Thm_GlobalTheory_TorusCoord_cancel_unit
import Theorems.hex_a2.hex_74.Thm_GlobalTheory_TorusCoord_val_congr
import Theorems.hex_0d.hex_27.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__8d4277abb339
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_d8.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_idx_exists
import Theorems.hex_3b.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_isAb_pullback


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusCoord
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (g : GtCoord I D e G)
namespace GlobalTheory.TorusCoord
theorem _root_.solution (hGF : GlobalFnsSt) {Z : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))}
    (χ : D.X) (a b : Z ⟶ thickObj R I e G) (z : Z.left) (J : (Z.left ⟶ D.P.A.left) → D.P.L.ι)
    (hJ : Good D.P.L z J) :
    val (g.t χ) (a * b).left z J * cubeVal g χ z J a b =
      val (g.t χ) a.left z J * val (g.t χ) b.left z J := by
  obtain ⟨ρ, key⟩ := exists_univ_ratio g χ
  have := g.q_flat
  have := g.q_surj
  have := g.q_affine
  have hinv : ∀ (Z : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))))
      (a a' b : Z ⟶ thickObj R I e G), a ≫ g.q = a' ≫ g.q →
      (lift a b).left.appTop.hom ρ.val = (lift a' b).left.appTop.hom ρ.val := by
    intro Z a a' b h
    obtain ⟨τ, ha⟩ := exists_torus g a a' h
    have hab : a * b = (τ ≫ g.i) * (a' * b) := by rw [← _root_.mul_assoc, ← ha]
    refine appTop_eq_of_gm _ _ ρ fun z => ?_
    obtain ⟨J, hJ'⟩ := TLinPf.idx_exists D.P.L D.P.isLB z
    have hJ : Good D.P.L z J := hJ'
    have k₁ := key Z a b z J hJ
    have k₂ := key Z a' b z J hJ
    have t₁ := val_torus g χ hJ τ a'
    have t₂ := val_torus g χ hJ τ (a' * b)
    have c : cubeVal g χ z J a b = cubeVal g χ z J a' b := by
      unfold cubeVal
      rw [im_congr g h]
    exact cancel_torus k₁ k₂ ((val_congr g χ ha z J).trans t₁)
      ((val_congr g χ hab z J).trans t₂) c
  have hind := indep_fst g.q (snd_surj hGF _ _ (TLinPf.isAb_pullback _ _ D.P.isAb)) ρ.val hinv a 1 b
  have k₁ := key Z 1 b z J hJ
  have c : cubeVal g χ z J 1 b = 1 := by
    unfold cubeVal
    rw [im_one]
    exact (isCub_cubV D.cub (T := (Over.map (thick R I e)).obj Z) hJ).face₂ _ _
  have h1 := cancel_unit k₁
    (val_congr g χ (_root_.one_mul b) z J) c (val_unit g χ hJ)
  exact (key Z a b z J hJ).trans ((congrArg (· * _)
    ((gm_eq_of_appTop _ _ ρ hind z).trans h1)).trans (_root_.one_mul _))
end GlobalTheory.TorusCoord
