-- Prove2me | solution 1 for GlobalTheory.UU.BiLift.exists_reduces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:57:08.919866+00:00
-- url     : https://prove2.me/submissions/4ed1b067-6ad8-4225-9b86-2a3f834cd09d

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_2c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPullLam
import Definitions.hex_66.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqOneOfGroupLike
import Definitions.hex_34.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BiTrivTransport
import Definitions.hex_06.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CoeffMemOfPoints
import Definitions.hex_ea.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BiTrivLiftOfIsNilpotent
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c5.hex_3b.Thm_GlobalTheory_UU_BiLift_exists_val_lift
import Theorems.hex_3e.hex_39.Thm_GlobalTheory_UU_BiTransport_lift_lam
import Theorems.hex_d1.hex_20.Thm_GlobalTheory_UU_surjective_red
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0



set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.BiLift
variable {A : Type} [CommRing A] {J : Ideal A} {X : Type} [AddCommGroup X]
  {G : Over (Spec (CommRingCat.of A))} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
set_option hygiene false in
local notation "𝕋" => splitTorus (Spec (CommRingCat.of A)) X
variable (c : CubicalStr G L) (i : 𝕋 ⟶ G)
  (s₀ : LB.Gen (LB.LinComb L.L (fun k => pullback.fst (𝕋 ⊗ G).hom (red J) ≫ lamφ i k) Oε))
variable {c i s₀}
variable (h₀ : s₀.IsGen)
  (l₀ : ∀ (Z : Over (Spec (CommRingCat.of A))) (t t' : Z ⟶ 𝕋) (x : Z ⟶ G)
    (a b d : Z.left ⟶ pullback (𝕋 ⊗ G).hom (red J)), a ≫ pullback.fst _ _ = (lift (t * t') x).left →
    b ≫ pullback.fst _ _ = (lift t x).left → d ≫ pullback.fst _ _ = (lift t' x).left → ∀ (z : Z.left) (I),
    Good L.L z I → val s₀ a z I = cubV c z I (t ≫ i) (t' ≫ i) x * val s₀ b z I * val s₀ d z I)
include h₀
namespace GlobalTheory.UU.BiLift
theorem _root_.solution (hJ : IsNilpotent J) {Y : Over (Spec (CommRingCat.of A))} [IsAffine Y.left] (x : Y ⟶ G) :
    ∃ s, s.IsGen ∧ Reduces i s₀ x s := by
  have hL : L.L.IsLB := L.3
  let m : 𝕋 ⊗ Y ⟶ 𝕋 ⊗ G := lift (fst 𝕋 Y) (snd 𝕋 Y ≫ x)
  let f := pullback.fst (𝕋 ⊗ Y).hom (red J)
  let h : pullback (𝕋 ⊗ Y).hom (red J) ⟶ pullback (𝕋 ⊗ G).hom (red J) :=
    pullback.lift (f ≫ m.left) (pullback.snd _ _) (by rw [Category.assoc, Over.w m, pullback.condition])
  have hm : ∀ k, m.left ≫ lamφ i k = lam (fst 𝕋 Y ≫ i) (snd 𝕋 Y ≫ x) k := by
    intro k
    rw [BiTransport.lift_lam]
    fin_cases k <;> rfl
  obtain ⟨t₀, g₀, v₀⟩ := exists_gen hL (φ' := fun k => f ≫ lam (fst 𝕋 Y ≫ i) (snd 𝕋 Y ≫ x) k) (ε' := Oε)
    (fun U _ q => Finset.prod_congr rfl fun k _ => by simp only [h, pullback.lift_fst_assoc, Category.assoc, hm]) (LB.pullGen L.L _ _ s₀ h) (ReciprocityTheory.ChartRestriction.G.DVR.pullGen_isGen L.L _ _ s₀ h₀ h)
  have : Surjective (red J) := surjective_red hJ
  have : IsClosedImmersion f := inferInstance
  have : Surjective f := inferInstance
  have : IsAffine (splitTorus (Spec (CommRingCat.of A)) X).left := by
    unfold splitTorus splitTorusAff
    have : IsAffine ((Spec (torusRing ZU X)).asOver (Spec ZU)).left := inferInstanceAs (IsAffine (Spec (torusRing ZU X)))
    exact (inferInstance : IsAffine (pullback ((Spec (torusRing ZU X)).asOver (Spec ZU)).hom
      (Semi.toZ (Spec (CommRingCat.of A)))))
  have : IsAffine (𝕋 ⊗ Y).left := by
    first
    | infer_instance
    | exact (inferInstance : IsAffine (pullback (splitTorus (Spec (CommRingCat.of A)) X).hom Y.hom))
  obtain ⟨s, hs, hv⟩ := exists_val_lift hL f (lam (fst 𝕋 Y ≫ i) (snd 𝕋 Y ≫ x)) Oε t₀ g₀
  refine ⟨s, hs, fun Z t y a ha z I hI => ?_⟩
  have hw : (lift t y).left ≫ (𝕋 ⊗ Y).hom = (a ≫ pullback.snd _ _) ≫ red J := by
    rw [Over.w (lift t y), Category.assoc, ← pullback.condition, ← Category.assoc, ha, Over.w]
  have hr : pullback.lift (lift t y).left (a ≫ pullback.snd _ _) hw ≫ h = a := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, ← Over.comp_left, ha]
      congr 1
      simp [m]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  rw [← pullback.lift_fst (lift t y).left (a ≫ pullback.snd _ _) hw, hv _ _ z I hI, v₀ _ _ z I hI,
    val_pull hI, hr]
end GlobalTheory.UU.BiLift
