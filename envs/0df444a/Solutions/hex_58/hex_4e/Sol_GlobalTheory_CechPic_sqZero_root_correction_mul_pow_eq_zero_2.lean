-- Prove2me | solution 2 for GlobalTheory.CechPic.sqZero_root_correction_mul_pow_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:02:54.185092+00:00
-- url     : https://prove2.me/submissions/9681ed38-00f1-473f-89a1-891b9d247ea5

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
import Definitions.hex_4d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfSqZeroBaseChange
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrivBasicOpenOfTrivFibre
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_b1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorTorsionBundleAbelianSchemeSqZero
import Theorems.hex_d7.hex_b8.Thm_GlobalTheory_CechPic_pow_add_sqZero
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CechPic
namespace GlobalTheory.CechPic
theorem _root_.solution {A : Type*} [CommRing A] {G Sa Sb Na Nb H M : A} (k : ℕ)
    (hS : Sa = G ^ (k + 1) * Sb) (hNa : Na = Sa - 1) (hNb : Nb = Sb - 1) (hNa2 : Na * Na = 0)
    (hNb2 : Nb * Nb = 0) (hH : ((k + 1 : ℕ) : A) * H = 1) (hM : M = (1 + Na * H) - G * (1 + Nb * H))
    (hM2 : M * M = 0) : M * (G * (1 + Nb * H)) ^ k = 0 := by
  push_cast at hH
  have r1 : ∀ N : A, N * N = 0 → (1 + N * H) ^ (k + 1) = 1 + N := fun N hN => by
    rw [pow_add_sqZero 1 (N * H) (by linear_combination H ^ 2 * hN) k, one_pow, one_pow]
    linear_combination N * hH
  have e1 : (1 + Na * H) ^ (k + 1) = Sa := by rw [r1 Na hNa2]; linear_combination hNa
  have e2 : (G * (1 + Nb * H)) ^ (k + 1) = G ^ (k + 1) * Sb := by
    rw [mul_pow, r1 Nb hNb2]; linear_combination G ^ (k + 1) * hNb
  have e3 := pow_add_sqZero (G * (1 + Nb * H)) M hM2 k
  have hu : G * (1 + Nb * H) + M = 1 + Na * H := by linear_combination hM
  rw [hu] at e3
  linear_combination H * (e1 - e2 + hS - e3) - M * (G * (1 + Nb * H)) ^ k * hH
end GlobalTheory.CechPic
