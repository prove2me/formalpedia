-- Prove2me | solution 1 for GlobalTheory.TorsionLift.existsUnique_of_isAdicComplete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:34:58.940155+00:00
-- url     : https://prove2.me/submissions/05f7a1a8-0764-4253-acae-23222b42b1e6

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_1a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ReductionSurjectiveOfIsNilpotent
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteOfIsClosedSplitTorusOfPowEqOne
import Definitions.hex_35.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueOfIsAdicComplete
import Theorems.hex_62.hex_b2.Thm_GlobalTheory_TorsionLift_existsUnique_of_surjective
import Theorems.hex_c5.hex_32.Thm_GlobalTheory_TorsionLift_step_surjective
import Theorems.hex_2d.hex_0a.Thm_GlobalTheory_TorsionLift_ker_step_sq
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_existsUnique_over_of_isAdicFamily
import Theorems.hex_83.hex_62.Thm_GlobalTheory_hom_ext_of_isHausdorff
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_d3.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_left
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.torusCoord_apply


section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap spMap_left spMap_comp spMap_id)
open IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TorsionLift
variable {R : Type} [CommRing R] [IsLocalRing R] (G : Over (Spec (CommRingCat.of R))) [GrpObj G]
  [IsCommMonObj G] [Smooth G.hom]
private theorem sp_pow_comp_algHom {A B : Type} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) (z : sp (R₀ := R) A ⟶ G) {N : ℕ} (hz : z ^ N = 1) : (spMap φ ≫ z) ^ N = 1 := by
  rw [← SqZero.ptsMap_apply, ← map_pow, hz, map_one]
end GlobalTheory.TorsionLift
namespace GlobalTheory
open TorsionLift
end GlobalTheory
end

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap spMap_left spMap_comp spMap_id)
open IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorsionLift
variable {R : Type} [CommRing R] [IsLocalRing R] (G : Over (Spec (CommRingCat.of R))) [GrpObj G]
  [IsCommMonObj G] [Smooth G.hom]
namespace GlobalTheory.TorsionLift
theorem _root_.solution (I : Ideal R) [IsAdicComplete I R] {N : ℕ}
    (hN : IsUnit (N : R)) (y₀ : sp (R₀ := R) (R ⧸ I ^ (0 + 1)) ⟶ G) (hy₀ : y₀ ^ N = 1) :
    ∃! y : sp R ⟶ G, y ^ N = 1 ∧ spMap (Ideal.Quotient.mkₐ R (I ^ (0 + 1))) ≫ y = y₀ := by
  have hNk : ∀ k, IsUnit (N : R ⧸ I ^ (k + 1)) := fun k => by
    simpa using hN.map (Ideal.Quotient.mk (I ^ (k + 1)))
  have hstep : ∀ k (z : sp (R₀ := R) (R ⧸ I ^ (k + 1)) ⟶ G), z ^ N = 1 →
      ∃! y : sp (R₀ := R) (R ⧸ I ^ (k + 1 + 1)) ⟶ G, y ^ N = 1 ∧ spMap (step I k) ≫ y = z :=
    fun k z hz => existsUnique_of_surjective G (step I k) (step_surjective I k) (ker_step_sq I k)
      (hNk (k + 1)) z hz
  choose lift hlift using fun k (z : sp (R₀ := R) (R ⧸ I ^ (k + 1)) ⟶ G) (hz : z ^ N = 1) =>
    (hstep k z hz).exists
  let F : ∀ k : ℕ, {y : sp (R₀ := R) (R ⧸ I ^ (k + 1)) ⟶ G // y ^ N = 1} := fun k =>
    Nat.rec (motive := fun k => {y : sp (R₀ := R) (R ⧸ I ^ (k + 1)) ⟶ G // y ^ N = 1})
      ⟨y₀, hy₀⟩ (fun k yk => ⟨lift k yk.1 yk.2, (hlift k yk.1 yk.2).1⟩) k
  have hFs : ∀ k, spMap (step I k) ≫ (F (k + 1)).1 = (F k).1 := fun k =>
    (hlift k (F k).1 (F k).2).2
  have hmk : ∀ k, (step I k).comp (Ideal.Quotient.mkₐ R (I ^ (k + 1 + 1))) =
      Ideal.Quotient.mkₐ R (I ^ (k + 1)) := fun k => Subsingleton.elim _ _

  have hres : ∀ y : sp (R₀ := R) R ⟶ G, y ^ N = 1 →
      spMap (Ideal.Quotient.mkₐ R (I ^ (0 + 1))) ≫ y = y₀ →
      ∀ k, spMap (Ideal.Quotient.mkₐ R (I ^ (k + 1))) ≫ y = (F k).1 := by
    intro y hy hy0 k
    induction k with
    | zero => exact hy0
    | succ k ih =>
      refine (hstep k (F k).1 (F k).2).unique ⟨sp_pow_comp_algHom G _ y hy, ?_⟩ (hlift k (F k).1 (F k).2)
      rw [← Category.assoc, spMap_comp, hmk, ih]
  have hι : ∀ n, adicLevelι I (n + 1) = (spMap (Ideal.Quotient.mkₐ R (I ^ (n + 1)))).left :=
    fun n => by
      rw [spMap_left]
      rfl

  have hext : ∀ a b : sp (R₀ := R) R ⟶ G,
      (∀ k, spMap (Ideal.Quotient.mkₐ R (I ^ (k + 1))) ≫ a =
        spMap (Ideal.Quotient.mkₐ R (I ^ (k + 1))) ≫ b) → a = b := by
    intro a b h
    ext1
    exact hom_ext_of_isHausdorff I fun n => by rw [hι n, ← Over.comp_left, ← Over.comp_left, h n]
  have hfam : IsAdicFamily I fun n => (F n).1.left := by
    intro n
    have e1 : Ideal.Quotient.factorPow I (Nat.le_succ (n + 1)) = (step I n).toRingHom := by
      ext x
      rfl
    have e2 : adicLevelMap I (Nat.le_succ (n + 1)) = (spMap (step I n)).left := by
      rw [spMap_left, ← e1]
    rw [e2, ← Over.comp_left, hFs]
  have hs : ∀ n, (F n).1.left ≫ G.hom = adicLevelι I (n + 1) ≫ (sp (R₀ := R) R).hom := fun n => by
    rw [Over.w (F n).1, hι n, Over.w]
  obtain ⟨g, ⟨hg, hgn⟩, -⟩ := existsUnique_over_of_isAdicFamily (sp (R₀ := R) R).hom G.hom hfam hs
  have hy : ∀ k, spMap (Ideal.Quotient.mkₐ R (I ^ (k + 1))) ≫ (Over.homMk g hg : sp (R₀ := R) R ⟶ G) =
      (F k).1 := fun k => by
    ext1
    rw [Over.comp_left, ← hι k]
    exact hgn k
  have hpow : (Over.homMk g hg : sp (R₀ := R) R ⟶ G) ^ N = 1 := hext _ _ fun k => by
    rw [← SqZero.ptsMap_apply, ← SqZero.ptsMap_apply, map_pow, map_one, SqZero.ptsMap_apply, hy k,
      (F k).2]
  exact ⟨Over.homMk g hg, ⟨hpow, hy 0⟩, fun y' ⟨h1, h2⟩ => hext _ _ fun k => by
    rw [hres y' h1 h2 k, hy k]⟩
end GlobalTheory.TorsionLift
