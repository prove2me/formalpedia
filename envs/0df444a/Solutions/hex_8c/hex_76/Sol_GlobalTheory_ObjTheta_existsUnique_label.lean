-- Prove2me | solution 1 for GlobalTheory.ObjTheta.existsUnique_label
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:22:20.319409+00:00
-- url     : https://prove2.me/submissions/e9089489-7d09-43d5-abc3-5e0a7525d350

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_41.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEquivStdSymp
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_51.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsWeilIsRoot
import Theorems.hex_2a.hex_9b.Thm_GlobalTheory_ObjTheta_prod_ev
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ObjTheta
namespace GlobalTheory.ObjTheta
theorem _root_.solution {M Q : Type} [AddCommGroup M] [Group Q] {m n : ℕ} (hn : 0 < n) (ev : M → Q)
    (add : ∀ a c, ev (a + c) = ev a * ev c) (ker : ∀ a, ev a = 1 ↔ ∃ b, a = n • b)
    (bas : (Fin m → ℤ) ≃ₗ[ℤ] M) {y : Q} (hy : ∃ a, ev a = y) :
    ∃! c : Fin m → ZMod n, (List.ofFn fun i => ev (bas (Pi.single i 1)) ^ (c i).val).prod = y := by
  have : NeZero n := ⟨hn.ne'⟩
  have key : ∀ u v : Fin m → ℤ, ev (bas u) = ev (bas v) ↔ ∀ i, (u i : ZMod n) = v i := by
    intro u v
    have e : ev (bas u) = ev (bas (u - v)) * ev (bas v) := by rw [← add, ← map_add, sub_add_cancel]
    rw [e, mul_eq_right, ker]
    constructor
    · rintro ⟨b, hb⟩ i
      obtain ⟨w, rfl⟩ := bas.surjective b
      rw [← map_nsmul] at hb
      have := congrFun (bas.injective hb) i
      simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul] at this
      rw [← sub_eq_zero, ← Int.cast_sub, this]
      simp
    · intro h
      have : ∀ i, ∃ w : ℤ, u i - v i = n * w := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by rw [Int.cast_sub, h, sub_self])
      choose w hw using this
      refine ⟨bas w, ?_⟩
      rw [← map_nsmul]
      congr 1
      funext i
      simpa using hw i
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨u, rfl⟩ := bas.surjective a
  refine ⟨fun i => (u i : ZMod n), ?_, fun c hc => ?_⟩
  · beta_reduce
    rw [prod_ev ev add, key]
    intro i
    simp
  · beta_reduce at hc
    rw [prod_ev ev add, key] at hc
    funext i
    simpa using hc i
end GlobalTheory.ObjTheta
