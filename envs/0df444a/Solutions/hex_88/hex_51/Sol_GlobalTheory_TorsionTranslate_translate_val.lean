-- Prove2me | solution 1 for GlobalTheory.TorsionTranslate.translate_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:48:44.851452+00:00
-- url     : https://prove2.me/submissions/c52dc48e-d1d4-4894-a9bf-dc9a54183728

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_e3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTranslateTorsion
import Theorems.hex_e1.hex_86.Thm_GlobalTheory_TorsionTranslate_cubN_transfer
import Theorems.hex_ba.hex_cf.Thm_GlobalTheory_TorusCoord_val_t_mul_points
import Theorems.hex_11.hex_19.Thm_GlobalTheory_TorusInvariance_cube_val
import Theorems.hex_b3.hex_ee.Thm_GlobalTheory_TorusInvariance_prod_psum
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.TorsionTranslate
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R}
variable {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
open TorusInvariance TorusCoord
namespace GlobalTheory.TorsionTranslate
theorem _root_.solution (hGF : GlobalFnsSt) {e : ℕ} (k : ℕ) {T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))}
    (y ξ : T ⟶ thickObj R I e G) (hξ : ξ ^ k = 1) {z : T.left} {J : (T.left ⟶ D.toPre.P.A.left) → D.toPre.P.L.ι}
    {N : (T.left ⟶ G.left) → U.LG.L.ι} (hJ : Good D.toPre.P.L z J) (hN : Good U.LG.L z N)
    {n n' : (T.left.presheaf.stalk z)ˣ}
    (hn : n = n' * (wVal U e z J N (1 : T ⟶ thickObj R I e G).left ^ (k : ℤ) * wVal U e z J N ξ.left ^ (-(k : ℤ))))
    (α : D.toPre.X) :
    wVal U e z J N y.left ^ k * (cubN (cubT U.cubG T z N) k 1 (toG I G e T ξ)
        (toG I G e T y) * n') * val ((U.gt e).t α) (y * ξ).left z J =
      wVal U e z J N (y * ξ).left ^ k * (cubN (cubT D.toPre.cub T z J) k 1
        (toB U e T ξ) (toB U e T y) * n * (cubT D.toPre.cub T z J
          (DVR.cP D.toPre _ α) (toB U e T y) (toB U e T ξ))⁻¹ * val ((U.gt e).t α) ξ.left z J) *
        val ((U.gt e).t α) y.left z J := by
  have h₁ := cubN_transfer (toB U e T) (toG I G e T) (cubT D.toPre.cub T z J)
    (cubT U.cubG T z N) (fun a => wVal U e z J N a.left)
    (fun a b c => (cube_val U ![a, b, c] hJ hN).trans (congrArg₂ (· * ·) (prod_psum a b c (wVal U e z J N)) rfl)) ξ y k
  have h₂ : val ((U.gt e).t α) (y * ξ).left z J * cubT D.toPre.cub T z J
      (DVR.cP D.toPre _ α) (toB U e T y) (toB U e T ξ) =
      val ((U.gt e).t α) y.left z J * val ((U.gt e).t α) ξ.left z J := val_t_mul_points (U.gt e) hGF α y ξ z J hJ
  rw [hξ, _root_.one_mul, mul_comm ξ y] at h₁
  rw [h₁, hn, eq_mul_inv_of_mul_eq h₂]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_zpow]
  module
end GlobalTheory.TorsionTranslate
