-- Prove2me | solution 1 for GlobalTheory.EvenTriv.exists_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:45:09.046134+00:00
-- url     : https://prove2.me/submissions/d43f5b64-3752-41ad-8df7-a361dce56bc4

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
import Theorems.hex_4f.hex_61.Thm_GlobalTheory_EvenTriv_formEq_of_sum
import Theorems.hex_6c.hex_8f.Thm_GlobalTheory_EvenTriv_rep_pull
import Theorems.hex_79.hex_91.Thm_GlobalTheory_CubeGen_exists_gen_of_lbIso
import Theorems.hex_96.hex_33.Thm_GlobalTheory_JetSer_exists_gen_of_lbIso
import Theorems.hex_42.hex_d2.Thm_GlobalTheory_JetSer_prod_lam
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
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
theorem _root_.solution (hL : L.IsLB) (w : G ⟶ G) [IsMonHom w] (H : LBIso L (cubeLB G ![𝟙 G, w] L)) :
    ∃ u : LB.Gen (LB.LinComb L (uφ (𝟙 G) w) uε), u.IsGen ∧
      ∀ (T : Over S) (z : T.left) (J), Good L z J → val u (1 : T ⟶ G).left z J = 1 := by
  obtain ⟨t, ht⟩ := JetSer.exists_gen_of_lbIso L _ _ H
  have R : ∀ p : G ⟶ G, Rep L (pt (p * (p ≫ w)) - pt p - pt (p ≫ w) + pt (1 : G ⟶ G) - pt p)
      (fun Z r z J => val t (r ≫ p).left z J) := fun p => rep_pull ht p (by
    have e : ∀ I : ULift.{0} (Finset (Fin 2)), p.left ≫ (psum G ![𝟙 G, w] I.down).left =
        (psum G ![p, p ≫ w] I.down).left := fun I =>
      congrArg (fun q => q.left) ((psum_hom (preHom p) ![𝟙 G, w] I.down).trans
        (congrArg (fun q => psum G q I.down) (funext fun i => by fin_cases i <;> simp [preHom])))
    rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, e, Category.comp_id, Fintype.prod_unique]
    rw [JetSer.prod_lam p (p ≫ w) (fun q => Multiplicative.ofAdd (FreeAbelianGroup.of q))]
    simp only [ofAdd_sub, ofAdd_add, div_eq_mul_inv, zpow_neg_one, pt])
  obtain ⟨K, _, φ, ε, t', ht', hs, hv⟩ := (R (𝟙 G)).mul (R 1).inv
  obtain ⟨u, hu, hu'⟩ := exists_gen hL (φ' := uφ (𝟙 G) w) (ε' := uε) (formEq_of_sum (hs.trans (by
    rw [Fin.sum_univ_four, MonObj.one_comp, _root_.mul_one, Category.id_comp]
    show _ = (1 : ℤ) • pt (𝟙 G * w) + (-2 : ℤ) • pt (𝟙 G) + (-1 : ℤ) • pt w + (2 : ℤ) • pt (1 : G ⟶ G)
    abel))) t' ht'
  refine ⟨u, hu, fun T z J hJ => ?_⟩
  rw [hu' _ _ z J hJ, hv T 1 z J hJ]
  simp only [Category.comp_id, MonObj.comp_one, mul_inv_cancel]
end GlobalTheory.EvenTriv
