-- Prove2me | solution 1 for GlobalTheory.EvenTriv.compat_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:07:26.958728+00:00
-- url     : https://prove2.me/submissions/aeb92aff-b4e2-4e8b-ab7e-b8286e79cf1a

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsValueEq
import Definitions.hex_2b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsUniqueNormPrim
import Definitions.hex_be.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalStructureAndSymmetricOfCubeGen
import Definitions.hex_89.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RangeSubsetAbLocusOfIsProper
import Definitions.hex_df.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTrivDeltaAndEvenUnique
import Definitions.hex_a1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SurjectiveCubeOfGeneric
import Theorems.hex_c9.hex_9e.Thm_GlobalTheory_EvenTriv_prod_u
import Theorems.hex_6c.hex_8f.Thm_GlobalTheory_EvenTriv_rep_pull
import Theorems.hex_b6.hex_a5.Thm_GlobalTheory_EvenTriv_rep_unique
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_3e.hex_00.Thm_GlobalTheory_PairingLevels_Rep_cube
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.EvenTriv
open GlobalTheory.PairingLevels
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]
variable {L : LB G.left} {Y : Over S}
namespace GlobalTheory.EvenTriv
theorem _root_.solution (h3 : Function.Surjective (G3 G).hom.appTop.hom) (P : CP G) (w : G ⟶ G) [IsMonHom w]
    {u : LB.Gen (LB.LinComb P.L.L (uφ (𝟙 G) w) uε)} (hu : u.IsGen)
    (h1 : ∀ (T : Over S) (z : T.left) (J), Good P.L.L z J → val u (1 : T ⟶ G).left z J = 1)
    (T : Over S) (z : T.left) (J) (hJ : Good P.L.L z J) :
    Compat (cubV P.c z J) (fun x : T ⟶ G => val P.sym x.left z J) id (· ≫ w) (fun x => val u x.left z J) := by
  have C : ∀ a b d : G3 G ⟶ G, Rep P.L.L
      (pt (a * b * d) - pt (a * b) - pt (a * d) - pt (b * d) + pt a + pt b + pt d - pt (1 : G3 G ⟶ G))
      (fun Z r z J => cubV P.c z J (r ≫ a) (r ≫ b) (r ≫ d)) := fun a b d => Rep.cube P.c.isGen a b d
  have Ru : ∀ p : G3 G ⟶ G, Rep P.L.L (pt (p * (p ≫ w)) - (2 : ℤ) • pt p - pt (p ≫ w) + (2 : ℤ) • pt (1 : G3 G ⟶ G))
      (fun Z r z J => val u (r ≫ p).left z J) := fun p => rep_pull hu p (by
    rw [prod_u (𝟙 G) w p (fun q => Multiplicative.ofAdd (FreeAbelianGroup.of q))]
    simp only [ofAdd_sub, ofAdd_add, div_eq_mul_inv, zpow_neg, ofAdd_zsmul, pt, Category.comp_id])
  have Rs : ∀ p : G3 G ⟶ G, Rep P.L.L (pt p⁻¹ - pt p) (fun Z r z J => val P.sym (r ≫ p).left z J) := fun p =>
    rep_pull P.sym_gen p (by
      rw [prod_sym p (fun q => Multiplicative.ofAdd (FreeAbelianGroup.of q))]
      simp only [ofAdd_sub, div_eq_mul_inv, pt])
  obtain ⟨a, ha⟩ : ∃ a, a = x3 G 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = x3 G 1 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = x3 G 2 := ⟨_, rfl⟩
  have r₀ : ∀ {Z : Over S} (x y v : Z ⟶ G), lift x (lift y v) ≫ a = x := fun x y v => by simp [ha, x3]
  have r₁ : ∀ {Z : Over S} (x y v : Z ⟶ G), lift x (lift y v) ≫ b = y := fun x y v => by simp [hb, x3]
  have r₂ : ∀ {Z : Over S} (x y v : Z ⟶ G), lift x (lift y v) ≫ d = v := fun x y v => by simp [hd, x3]
  constructor
  · intro x y v
    have e := rep_unique P.L.isLB h3 (lift 1 (lift 1 1))
      (((((((((((C (a * b) d ((a ≫ w) * (b ≫ w) * (d ≫ w))).mul (C a b ((a ≫ w) * (b ≫ w) * (d ≫ w)))).mul
        (C a ((a ≫ w) * (b ≫ w)) (d ≫ w))).mul (C a (a ≫ w) (b ≫ w))).mul
        (C b ((a ≫ w) * (b ≫ w)) (d ≫ w))).mul (C b (a ≫ w) (b ≫ w))).mul
        (C d ((a ≫ w) * (b ≫ w)) (d ≫ w))).mul (C d (a ≫ w) (b ≫ w))).mul (Ru (a * b))).mul (Ru (a * d))).mul
        (Ru (b * d)))
      ((((((((((((((C a b d).mul (C a b ((a ≫ w) * (b ≫ w)))).mul (C a (a ≫ w) (b ≫ w))).mul
        (C b (a ≫ w) (b ≫ w))).mul (C a d ((a ≫ w) * (d ≫ w)))).mul (C a (a ≫ w) (d ≫ w))).mul
        (C d (a ≫ w) (d ≫ w))).mul (C b d ((b ≫ w) * (d ≫ w)))).mul (C b (b ≫ w) (d ≫ w))).mul
        (C d (b ≫ w) (d ≫ w))).mul (Ru (a * b * d))).mul (Ru a)).mul (Ru b)).mul (Ru d))
      (by simp only [MonObj.mul_comp, ← _root_.mul_assoc]; abel)
      (fun y I hI => by
        simp only [MonObj.comp_mul, ← Category.assoc, r₀, r₁, r₂, MonObj.one_comp, _root_.mul_one,
          (isCub_cubV P.c hI).face, h1 _ y I hI]) (lift x (lift y v)) hJ
    simpa only [MonObj.comp_mul, ← Category.assoc, r₀, r₁, r₂, id] using e
  · intro x
    have e := rep_unique P.L.isLB h3 (lift 1 (lift 1 1))
      (((Ru a⁻¹).mul (Rs a)).mul (C a⁻¹ (a ≫ w) (a ≫ w)⁻¹)) ((Ru a).mul (C a a⁻¹ (a ≫ w)))
      (by
        simp only [GrpObj.inv_comp, mul_inv_cancel_right, mul_inv_cancel, _root_.one_mul]; abel)
      (fun y I hI => by
        simp only [GrpObj.comp_inv, ← Category.assoc, r₀, MonObj.one_comp, _root_.mul_one, inv_one,
          (isCub_cubV P.c hI).face, h1 _ y I hI, P.val_sym_one hI]) (lift x (lift 1 1)) hJ
    simpa only [GrpObj.comp_inv, ← Category.assoc, r₀, id] using e
end GlobalTheory.EvenTriv
