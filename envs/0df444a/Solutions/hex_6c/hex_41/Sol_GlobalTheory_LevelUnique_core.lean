-- Prove2me | solution 1 for GlobalTheory.LevelUnique.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:45:55.837172+00:00
-- url     : https://prove2.me/submissions/03b96a05-92a8-4a07-a95a-68ecf6505c6f

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOfSameRatios
import Theorems.hex_85.hex_8f.Thm_GlobalTheory_LevelUnique_dense_translate
import Theorems.hex_db.hex_1a.Thm_GlobalTheory_ThetaScalar_cross_of_dense
import Theorems.hex_16.hex_91.Thm_GlobalTheory_ThetaScalar_exists_scalar
import Theorems.hex_86.hex_a9.Thm_GlobalTheory_ThetaScalar_exists_theta
import Theorems.hex_e5.hex_e4.Thm_GlobalTheory_ThetaScalar_finrank_pos_of_laws
import Theorems.hex_4b.hex_ec.Thm_GlobalTheory_ThetaScalar_isIntegral_fibre
import Theorems.hex_e3.hex_48.Thm_GlobalTheory_ThetaScalar_ptSecT_translT
import Theorems.hex_87.hex_b0.Thm_GlobalTheory_ThetaScalar_theta_pt_eq_one_of_actVal
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory GlobalTheory.LevelUnique
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
  ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic ReciprocityTheory.ChartRestriction.G.H1.SquareUnits GlobalTheory.ThetaScalar
namespace GlobalTheory.LevelUnique
theorem _root_.solution (hL : Laws) {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (P : PolAV (Spec (CommRingCat.of F)))
    (z : Sp F) (J₀ : (Sp F ⟶ P.A.left) → P.L.ι) (hJ₀ : Good P.L z J₀) {V : Type}
    (x : V → (baseOver (Spec (CommRingCat.of F)) ⟶ P.A)) (k : ℕ) (p p' : baseOver (Spec (CommRingCat.of F)) ⟶ P.A)
    (good : V → Prop) (s₀ : LB.Sec (LPow P.A P.L k (baseOver _))) (hk : 1 ≤ k) (hp : p ^ k = 1) (hp' : p' ^ k = 1)
    (dense : ∀ m : ℕ, 1 ≤ m → ∀ u : LB.Sec (LPow P.A P.L m (baseOver _)),
      (∀ v, secVal (Z := Sp F) u (ptSecT P.A (x v)).left z J₀ = 0) → ∀ j, u.f j = 0)
    (hs : ∃ i, s₀.f i ≠ 0) (hg : ∀ v, secVal (Z := Sp F) s₀ (ptSecT P.A (x v)).left z J₀ ≠ 0 → good v)
    (ratio : ∀ v, good v → ∀ t₁ t₂ : LB.Sec (LPow P.A P.L k (baseOver _)),
      secVal (Z := Sp F) t₁ (ptSecT P.A (x v * p)).left z J₀ * secVal (Z := Sp F) t₂ (ptSecT P.A (x v * p')).left z J₀ =
      secVal (Z := Sp F) t₂ (ptSecT P.A (x v * p)).left z J₀ * secVal (Z := Sp F) t₁ (ptSecT P.A (x v * p')).left z J₀) :
    p = p' := by
  haveI := P.isAb.comm
  haveI : IsIntegral (baseOver (Spec (CommRingCat.of F)) ⊗ P.A).left := isIntegral_fibre P (𝟙 _)
  have hk0 : (k : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd : (p / p') ^ k = 1 := by rw [div_pow, hp, hp', div_one]
  obtain ⟨θ, hθ⟩ := exists_theta hL.weil P k (p / p') hd
  have ex := exists_theta hL.weil P (k + k) p' (by rw [pow_add, hp', _root_.mul_one])
  have den := dense (k + k + k) (by omega)
  rw [Nat.cast_add, Nat.cast_add] at den
  rw [Nat.cast_add] at ex
  obtain ⟨θ', hθ'⟩ := ex
  have e : ∀ a d : baseOver (Spec (CommRingCat.of F)) ⟶ P.A,
      (ptSecT P.A a).left ≫ (translT P.A d).left = (ptSecT P.A (a * d)).left := fun a d => by
    rw [← Over.comp_left, ptSecT_translT, mul_comm]
  obtain ⟨a, ha⟩ := exists_scalar P.isLB (Scheme.ΓSpecIso (CommRingCat.of F)).commRingCatIsoToRingEquiv
    (finrank_pos_of_laws hL.globalSectionsRank P hk0) θ
    (cross_of_dense P.isLB θ (Z := Sp F) z (fun v : {v // good v} => (ptSecT P.A (x v * p')).left) J₀ hJ₀
      (fun u hu => dense_translate P.isLB θ' (Z := Sp F) z (fun v => (ptSecT P.A (x v)).left) J₀ hJ₀ good s₀ hs hg den u
        fun v hv => (congrArg (fun w => secVal (Z := Sp F) u w z J₀) ((e _ _).trans (by rw [hθ']))).trans (hu ⟨v, hv⟩))
      fun s t v => by
        have e' : (ptSecT P.A (x v * p')).left ≫ (translT P.A θ.pt).left = (ptSecT P.A (x v * p)).left := by
          rw [e, hθ, _root_.mul_assoc, mul_div_cancel]
        exact (congrArg (fun w => secVal (Z := Sp F) s w z J₀ * _) e').trans ((ratio v v.2 s t).trans
          (congrArg (fun w => secVal (Z := Sp F) t w z J₀ * _) e').symm))
  have := theta_pt_eq_one_of_actVal hL.weil hL.weilNondeg hL.globalSectionsRank P k hk0 θ (by rw [hθ]; exact hd) a ha
  rw [hθ] at this
  exact div_eq_one.1 this
end GlobalTheory.LevelUnique
