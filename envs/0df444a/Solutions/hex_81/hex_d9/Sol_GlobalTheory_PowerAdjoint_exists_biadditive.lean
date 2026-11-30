-- Prove2me | solution 1 for GlobalTheory.PowerAdjoint.exists_biadditive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:36:55.447981+00:00
-- url     : https://prove2.me/submissions/744b77e5-7592-4e69-894d-74340843c05b

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_90.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegPreBundleMulLeft
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EighthPowerIntegerMatrixPrimitiveAdjoint
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PowerAdjoint
open GlobalTheory.CechPic
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B]
omit [IsCommMonObj B]
namespace GlobalTheory.PowerAdjoint
theorem _root_.solution {P : LB (G2 B).left} (hP : P.IsLB) (hs : LBIso P (P.pull (lift (snd B B) (fst B B)).left))
    (T : Over S) (hb : ∀ x x' y : T ⟶ B, ∃ t : LB.Gen (LB.LinComb P (K := Fin 3)
      ![(lift (x * x') y).left, (lift x y).left, (lift x' y).left] ![1, -1, -1]), t.IsGen) :
    ∃ β : Additive (T ⟶ B) →+ Additive (T ⟶ B) →+ Pic T.left, (∀ a b, β a b = β b a) ∧
      ∀ x y : T ⟶ B, β (.ofMul x) (.ofMul y) = pull (lift x y).left (cls P hP) := by
  have add1 : ∀ x x' y : T ⟶ B, pull (lift (x * x') y).left (cls P hP) =
      pull (lift x y).left (cls P hP) + pull (lift x' y).left (cls P hP) := by
    intro x x' y
    have h0 := (cls_eq_zero_iff (LB.isLB_linComb hP _ _)).2 (hb x x' y)
    rw [cls_linComb hP] at h0
    simp [Fin.sum_univ_three] at h0
    rw [← sub_eq_zero, ← h0]
    abel
  have e1 : cls P hP = pull (lift (snd B B) (fst B B)).left (cls P hP) := by
    rw [← cls_pull hP _ (pull_isLB hP _)]
    exact (cls_eq_iff hP _).2 hs
  have hsym : ∀ x y : T ⟶ B, pull (lift y x).left (cls P hP) = pull (lift x y).left (cls P hP) := by
    intro x y
    have e2 : (lift y x).left ≫ (lift (snd B B) (fst B B)).left = (lift x y).left := by
      rw [← Over.comp_left]
      congr 1
      ext <;> simp
    calc pull (lift y x).left (cls P hP)
        = pull (lift y x).left (pull (lift (snd B B) (fst B B)).left (cls P hP)) := by rw [← e1]
      _ = pull (lift x y).left (cls P hP) := by rw [← pull_comp, e2]
  have add2 : ∀ x y y' : T ⟶ B, pull (lift x (y * y')).left (cls P hP) =
      pull (lift x y).left (cls P hP) + pull (lift x y').left (cls P hP) := by
    intro x y y'
    rw [hsym (y * y') x, add1, ← hsym y x, ← hsym y' x]
  refine ⟨AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => pull (lift a.toMul b.toMul).left (cls P hP))
    fun b b' => ?_) fun a a' => ?_, fun a b => ?_, fun x y => rfl⟩
  · rw [toMul_add]
    exact add2 _ _ _
  · ext b
    simp only [toMul_add]
    exact add1 _ _ _
  · exact (hsym a.toMul b.toMul).symm
end GlobalTheory.PowerAdjoint
