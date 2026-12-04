-- Prove2me | solution 1 for GlobalTheory.UU.BiLift.nonempty_biTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:51:37.865328+00:00
-- url     : https://prove2.me/submissions/c98cd98e-8c9e-4a31-bd35-36b5219cb526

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
import Theorems.hex_bc.hex_75.Thm_GlobalTheory_UU_BiLift_exists_red_lift
import Theorems.hex_79.hex_61.Thm_GlobalTheory_UU_BiLift_exists_lift
import Theorems.hex_34.hex_a1.Thm_GlobalTheory_UU_BiLift_unit_eq_one
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f9.hex_68.Thm_GlobalTheory_UU_UnitRigid_unit_eq_one
import Theorems.hex_5d.hex_bb.Thm_P2M_GlobalTheory_UU_BiLift_exists_defect__8566bdf03e89
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
namespace GlobalTheory.UU.BiLift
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
private theorem eq_mul_of_two_factorizations {U : Type} [CommGroup U] {W F Ft Ft' T1 T2 T3 T4 T5 FreeQuotientRank A B C D Sq Sq' Sx Sx' : U}
    (E1 : W = F * (T1 * Sq * Sq')) (E2 : Sq = T2 * A * B) (E3 : Sq' = T3 * C * D) (E4 : W = T4 * Sx * Sx')
    (E5 : Sx = Ft * (T5 * A * C)) (E6 : Sx' = Ft' * (FreeQuotientRank * B * D)) (hc : T1 * T3 * T2 = T4 * T5 * FreeQuotientRank) :
    F = Ft * Ft' := by
  have h1 : F * ((T1 * T3 * T2) * (A * B * C * D)) = W := by rw [E1, E2, E3]; ac_rfl
  have h2 : (Ft * Ft') * ((T4 * T5 * FreeQuotientRank) * (A * B * C * D)) = W := by rw [E4, E5, E6]; ac_rfl
  rw [hc] at h1
  exact mul_right_cancel (h1.trans h2.symm)
end GlobalTheory.UU.BiLift
namespace GlobalTheory.UU
end GlobalTheory.UU
end
end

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
include h₀ l₀
namespace GlobalTheory.UU.BiLift
theorem _root_.solution [IsMonHom i] (hJ : IsNilpotent J)
    (m₀ : ∀ (Z : Over (Spec (CommRingCat.of A))) (t : Z ⟶ 𝕋) (x x' : Z ⟶ G)
      (a b d : Z.left ⟶ pullback (𝕋 ⊗ G).hom (red J)), a ≫ pullback.fst _ _ = (lift t (x * x')).left →
      b ≫ pullback.fst _ _ = (lift t x).left → d ≫ pullback.fst _ _ = (lift t x').left → ∀ (z : Z.left) (I),
      Good L.L z I → val s₀ a z I = cubV c z I (t ≫ i) x x' * val s₀ b z I * val s₀ d z I) :
    Nonempty (BiTriv c i) := by
  have hL : L.L.IsLB := L.3
  obtain ⟨s, hs, hred, hlaw⟩ := exists_lift h₀ l₀ hJ
  obtain ⟨s₂, g₂, v₂⟩ := exists_gen hL (φ' := lam (fst 𝕋 G ≫ i) (snd 𝕋 G)) (ε' := Oε) (fun U _ q => rfl) s hs
  obtain ⟨f, hf⟩ := exists_defect₂ c s₂ g₂
  have hf1 : f = 1 := by
    refine UnitRigid.unit_eq_one A J hJ X (G ⊗ G) f ?_ ?_
    · intro Z t t' y z
      obtain ⟨I, hI⟩ := exists_good_pt hL z
      have E1 := hf Z (t * t') y z I hI
      have E5 := hf Z t y z I hI
      have E6 := hf Z t' y z I hI
      rw [v₂ _ _ z I hI, v₂ _ _ z I hI, v₂ _ _ z I hI, MonObj.mul_comp] at E1
      rw [v₂ _ _ z I hI, v₂ _ _ z I hI, v₂ _ _ z I hI] at E5 E6
      exact eq_mul_of_two_factorizations E1 (hlaw Z t t' (y ≫ fst G G) z I hI) (hlaw Z t t' (y ≫ snd G G) z I hI)
        (hlaw Z t t' (y ≫ fst G G * y ≫ snd G G) z I hI) E5 E6
        ((isCub_cubV c hI).compat (t ≫ i) (t' ≫ i) (y ≫ fst G G) (y ≫ snd G G))
    · intro Z hZ t y z
      obtain ⟨I, hI⟩ := exists_good_pt hL z
      obtain ⟨a, ha⟩ := exists_red_lift hZ (lift t (y ≫ fst G G * y ≫ snd G G))
      obtain ⟨b, hb⟩ := exists_red_lift hZ (lift t (y ≫ fst G G))
      obtain ⟨d, hd⟩ := exists_red_lift hZ (lift t (y ≫ snd G G))
      have E := hf Z t y z I hI
      rw [v₂ _ _ z I hI, v₂ _ _ z I hI, v₂ _ _ z I hI] at E
      erw [hred Z t _ a ha z I hI, hred Z t _ b hb z I hI, hred Z t _ d hd z I hI,
        m₀ Z t (y ≫ fst G G) (y ≫ snd G G) a b d ha hb hd z I hI] at E
      exact mul_eq_right.mp E.symm
  refine ⟨⟨s, hs, hlaw, fun T t x x' z J hJ' => ?_⟩⟩
  have E := hf T t (lift x x') z J hJ'
  rw [lift_fst, lift_snd, v₂ _ _ z J hJ', v₂ _ _ z J hJ', v₂ _ _ z J hJ', hf1, map_one, _root_.one_mul] at E
  exact E
end GlobalTheory.UU.BiLift
