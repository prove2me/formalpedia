-- Prove2me | solution 1 for GlobalTheory.LevCover.levStr_of_obj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:14:36.02975+00:00
-- url     : https://prove2.me/submissions/f92e13f6-0e4b-435c-b9bf-6ef463ad3480

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_fe.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsInducedLocus
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_f4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelCoverField
import Theorems.hex_a6.hex_b0.Thm_GlobalTheory_LevCover_exists_secEquiv
import Theorems.hex_96.hex_b5.Thm_GlobalTheory_LevCover_pushEquiv_act
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LevelTwist_twist_ev
import Theorems.hex_ae.hex_7b.Thm_GlobalTheory_ObjPull_pushEquiv_left
import Theorems.hex_49.hex_f2.Thm_GlobalTheory_ObjPull_pushEquiv_symm_left
import Theorems.hex_fa.hex_44.Thm_P2M_GlobalTheory_ObjPull_toUnit_left__451ae05f1437
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LevelTwist.twist_ev



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.LevCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {S : Scheme.{0}}
  {l l₂ : Level H} {B : Type} [CommRing B] {b : Base l B} {b₂ : Base l₂ B} {s : S ⟶ Sp B}
namespace GlobalTheory.LevCover
theorem _root_.solution (o : Obj D l b s) (T : Over S) (o' : Obj D l₂ b₂ (T.hom ≫ s)) (m : SABMap o'.t o.t T.hom)
    (hW : ∀ (T' : Over T.left) (k : ℤ) (x y : T' ⟶ o'.t.G) (x₀ y₀ : Over.mk (T'.hom ≫ T.hom) ⟶ o.t.G)
      (c : Γ(T'.left, ⊤)ˣ), x₀.left = x.left ≫ m.φ → y₀.left = y.left ≫ m.φ →
      (Out.WeilIs o'.t.G o'.t.PP.L k x y c ↔ Out.WeilIs o.t.G o.t.PP.L k x₀ y₀ c))
    (h1 : ∀ a, (o'.eta a ^ (l₂.M / l.M)).left ≫ m.φ = T.hom ≫ (o.eta a).left)
    (h2 : ∀ a, (o'.etaA a ^ (l₂.A / l.A)).left ≫ m.φ = T.hom ≫ (o.etaA a).left) :
    ∃ χ θ : D.La → (T ⟶ o.t.G), LevStr o b₂ T χ θ ∧ (∀ a, (χ a).left = (o'.eta a).left ≫ m.φ) ∧
      ∀ a, (θ a).left = (o'.etaA a).left ≫ m.φ := by
  obtain ⟨Φ, hΦ⟩ := exists_secEquiv m.cart
  refine ⟨fun a => Φ (o'.eta a), fun a => Φ (o'.etaA a), ⟨fun a c => ?_, fun a ha => ?_, fun a c => ?_, fun a => ?_,
    fun a => ?_, fun a => ?_, fun k _ _ x β hx y => ?_⟩, fun a => hΦ _, fun a => hΦ _⟩
  · simp only [o'.eta_add, map_mul]
  · simp only [o'.eta_ker a ha, map_one]
  · simp only [o'.etaA_add, map_mul]
  · simp only [o'.etaA_ker, map_one]
  · apply Over.OverMorphism.ext
    rw [← map_pow, hΦ, h1, Over.comp_left, ObjPull.toUnit_left']
  · apply Over.OverMorphism.ext
    rw [← map_pow, hΦ, h2, Over.comp_left, ObjPull.toUnit_left']
  · obtain ⟨x', rfl, rfl⟩ : ∃ (x' : Sp k ⟶ T.left) (h : x' ≫ T.hom = x), y = Over.homMk x' h :=
      ⟨y.left, Over.w y, rfl⟩
    obtain ⟨-, I, hI, hA, hM⟩ := o'.geom k x' β (by rw [← hx, Category.assoc])
    have key : ∀ σ : 𝟙_ (Over T.left) ⟶ o'.t.G, (Over.homMk x' rfl : Over.mk (x' ≫ T.hom) ⟶ T) ≫ Φ σ =
        ObjPull.pushEquiv m.cart (Over.mk x') (toUnit _ ≫ σ) := fun σ => by
      apply Over.OverMorphism.ext
      rw [ObjPull.pushEquiv_left, Over.comp_left, Over.comp_left, hΦ, ObjPull.toUnit_left', Category.assoc]
      rfl
    refine ⟨ObjPull.tateMove (ObjPull.pushEquiv m.cart (Over.mk x')).symm (fun c g => ?_) (fun n g g' c hc => ?_) I,
      hI, fun a => ?_, fun a ha => ?_⟩
    · rw [MulEquiv.symm_apply_eq, pushEquiv_act, MulEquiv.apply_symm_apply]
    · exact (hW (Over.mk x') n _ _ g g' _ (ObjPull.pushEquiv_symm_left m.cart (Over.mk x') g).symm
        (ObjPull.pushEquiv_symm_left m.cart (Over.mk x') g').symm).1 hc
    · exact (key _).trans (congrArg _ (hA a))
    · exact (key _).trans (congrArg _ (hM a ha))
end GlobalTheory.LevCover
