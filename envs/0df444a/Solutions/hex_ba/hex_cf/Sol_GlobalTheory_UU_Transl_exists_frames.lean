-- Prove2me | solution 1 for GlobalTheory.UU.Transl.exists_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:09:57.584876+00:00
-- url     : https://prove2.me/submissions/f2ea2391-9399-4b8a-a824-859e45bfabd9

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordAdd
import Definitions.hex_2e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniquePullB
import Definitions.hex_5b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFLinear
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitLevels
import Definitions.hex_9d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGrpActIterateEqOfPowEqOne
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenOfIso
import Definitions.hex_9d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLevelPoint
import Definitions.hex_68.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfWeightSum
import Definitions.hex_f1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombBijective
import Definitions.hex_5c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FourierJacobiExpansionOverFieldInjective
import Definitions.hex_ec.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionTranslationActsOnExpansions
import Theorems.hex_c7.hex_86.Thm_GlobalTheory_UU_Transl_wv_succ
import Theorems.hex_3a.hex_6b.Thm_GlobalTheory_FormalPoint_reduction_fstG
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_cb.hex_21.Thm_GlobalTheory_RedTotal_exists_gen_levels
import Theorems.hex_12.hex_34.Thm_GlobalTheory_RedTotal_reduction_succ
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_41.hex_f4.Thm_GlobalTheory_UU_Transl_exists_gen_of_iso
import Theorems.hex_36.hex_92.Thm_P2M_GlobalTheory_adicLevelMap___951f147d84c7
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.Transl
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {U : PreU I D A G} {S : Type} [CommRing S] {φ : R →+* S} [IsLocalRing S]
open ReciprocityTheory.ChartRestriction.G.DVR FormalPoint
namespace GlobalTheory.UU.Transl
theorem _root_.solution [IsAdicComplete (I.map φ) S] {K : Type} [Fintype K] (p : K → (Over.mk (spMap φ) ⟶ G))
    (φG : K → (Spec (CommRingCat.of S) ⟶ G.left)) (φB : K → (Spec (CommRingCat.of S) ⟶ D.P.A.left)) (ε : K → ℤ)
    (hG : ∀ k, (p k).left = φG k)
    (hB : ∀ e k, reduction I (p k) e ≫ (U.gt e).pG.left = adicLevelι (I.map φ) (e + 1) ≫ φB k) :
    ∃ (f : LB.Gen (LB.LinComb U.P.L.L φG ε)) (w : LB.Gen (LB.LinComb D.P.L φB ε)), f.IsGen ∧ w.IsGen ∧
      ∀ (e : ℕ) (Z : Scheme.{0}) (l : Z ⟶ Spec (CommRingCat.of (S ⧸ I.map φ ^ (e + 1)))) (z : Z) (JG) (J),
        Good U.P.L.L z JG → Good D.P.L z J → val w (l ≫ adicLevelι (I.map φ) (e + 1)) z J =
          (∏ k, wv U e z JG J (l ≫ reduction I (p k) e) ^ ε k) * val f (l ≫ adicLevelι (I.map φ) (e + 1)) z JG := by
  obtain ⟨w, hw⟩ := exists_gen_of_local D.P.L D.P.isLB φB ε
  have H : ∀ e : ℕ, ∃ a : LB.Gen (LB.LinComb U.P.L.L (fun k => adicLevelι (I.map φ) (e + 1) ≫ φG k) ε), a.IsGen ∧
      ∀ (Z : Scheme.{0}) (l : Z ⟶ Spec (CommRingCat.of (S ⧸ I.map φ ^ (e + 1)))) (z : Z) (J) (JG),
        Good D.P.L z J → Good U.P.L.L z JG → val w (l ≫ adicLevelι (I.map φ) (e + 1)) z J =
          (∏ k, wv U e z JG J (l ≫ reduction I (p k) e) ^ ε k) * val a l z JG := fun e =>
    exists_gen_of_iso D.P.isLB U.P.L.isLB (U.w e) (U.w_gen e)
      (fun k => reduction I (p k) e) (adicLevelι (I.map φ) (e + 1))
      (fun k => (reduction_fstG I (p k) e).trans (congrArg (_ ≫ ·) (hG k))) (hB e) w hw
  choose u hu vu using H
  obtain ⟨f, hf, vf⟩ := RedTotal.exists_gen_levels (I.map φ) U.P.L.isLB φG ε u hu (fun _ => 𝟙 _)
    (fun e _ _ h => Finset.prod_congr rfl fun k _ => congrArg (fun q => h q ^ ε k) (Category.id_comp _).symm)
    (fun e z C hC => by
      obtain ⟨J, hJ⟩ := exists_good_pt D.P.isLB z
      have a := vu (e + 1) _ (adicLevelMap (I.map φ) (Nat.le_succ (e + 1))) z J C hJ hC
      have b := vu e _ (𝟙 _) z J C hJ hC
      rw [adicLevelMap_ι] at a
      rw [Category.id_comp, a] at b
      simp only [RedTotal.reduction_succ, wv_succ e hC hJ, Category.id_comp] at b
      rw [Category.comp_id]
      exact mul_left_cancel b)
  refine ⟨f, w, hf, hw, fun e Z l z JG J hJG hJ => ?_⟩
  rw [vu e Z l z J JG hJ hJG, ← vf e Z l z JG hJG, Category.comp_id]
end GlobalTheory.UU.Transl
