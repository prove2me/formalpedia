-- Prove2me | solution 1 for GlobalTheory.KerStd.WordFree.loss_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:52:16.404127+00:00
-- url     : https://prove2.me/submissions/3df6a4fe-dc6a-4d13-b418-f8ba80cd3215

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_63.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SummableTruncatedGeometric
import Definitions.hex_48.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WordFreeNumberLeOrbitBound
import Theorems.hex_e2.hex_25.Thm_GlobalTheory_KerStd_WordFree_lgN_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.InvariantFactorPaths.G7 (lgN)
open Formalism.MainNotions.OrbitPlaces (Pl orbMap orbLoc Ent Shape OrbOK)
open PI.OrbBoundFW
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.WordFree
variable {D : D7} {L : SizeData₂ D}
namespace GlobalTheory.KerStd.WordFree
theorem _root_.solution (Lc : product_zeroth_first_parts.Loc) {a M c1 c2 : ℝ} (ha : 1 < a) (hla : (Lc.l : ℝ) ≤ a)
    (hM0 : (Lc.N0 : ℝ) ≤ M) (hM1 : (Lc.N1 : ℝ) ≤ M) (hM : 1 ≤ M) (h1 : 5 ≤ c1) (h2 : 4 ≤ c2)
    (hl : 1 < Lc.l)
    (hal : ∀ s, (alLoc Lc s : ℝ) ≤ 2 * a) (hsz : ∀ s, (Lc.size s : ℝ) ≤ a ^ 2) :
    ((∑ s : ZMod Lc.d, ((Lc.N1 : ℝ) * lgN Lc.l (alLoc Lc s) +
        (Lc.N0 : ℝ) * Lc.N1 * lgN Lc.l (Lc.size s - alLoc Lc s))) +
      ∑ s ∈ Lc.TT, ((lgN Lc.l (alLoc Lc s) : ℝ)) ^ 2) ≤
    c1 * (Lc.d : ℝ) * M ^ 2 * Real.logb Lc.l (2 * a) +
      c2 * (Lc.TT.card : ℝ) * Real.logb Lc.l (2 * a) ^ 2 := by
  have hp1 : (1 : ℝ) < Lc.l := by exact_mod_cast hl
  set Λ := Real.logb Lc.l (2 * a) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ, Real.le_logb_iff_rpow_le hp1 (by linarith), Real.rpow_one]
    linarith
  have hA : ∀ s, (lgN Lc.l (alLoc Lc s) : ℝ) ≤ 2 * Λ := fun s => by
    have := lgN_le hl (y := 2 * a) (by linarith) (hal s)
    linarith
  have hB : ∀ s, (lgN Lc.l (Lc.size s - alLoc Lc s) : ℝ) ≤ 3 * Λ := fun s => by
    have h3 : ((Lc.size s - alLoc Lc s : ℕ) : ℝ) ≤ (2 * a) ^ 2 := by
      have : ((Lc.size s - alLoc Lc s : ℕ) : ℝ) ≤ (Lc.size s : ℝ) := by
        exact_mod_cast Nat.sub_le _ _
      nlinarith [hsz s]
    have := lgN_le hl (y := (2 * a) ^ 2) (by nlinarith) h3
    rw [Real.logb_pow] at this
    push_cast at this
    linarith
  refine add_le_add ?_ ?_
  · have : ∀ s ∈ (Finset.univ : Finset (ZMod Lc.d)), ((Lc.N1 : ℝ) * lgN Lc.l (alLoc Lc s) +
        (Lc.N0 : ℝ) * Lc.N1 * lgN Lc.l (Lc.size s - alLoc Lc s)) ≤ c1 * M ^ 2 * Λ := by
      intro s _
      have e1 : (Lc.N1 : ℝ) * lgN Lc.l (alLoc Lc s) ≤ M * (2 * Λ) :=
        mul_le_mul hM1 (hA s) (Nat.cast_nonneg _) (by linarith)
      have e2 : (Lc.N0 : ℝ) * Lc.N1 * lgN Lc.l (Lc.size s - alLoc Lc s) ≤ M * M * (3 * Λ) :=
        mul_le_mul (mul_le_mul hM0 hM1 (Nat.cast_nonneg _) (by linarith)) (hB s) (Nat.cast_nonneg _)
          (by positivity)
      have e3 : M * Λ ≤ M ^ 2 * Λ := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
      have e4 : 5 * (M ^ 2 * Λ) ≤ c1 * (M ^ 2 * Λ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      nlinarith
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
    rw [Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  · have : ∀ s ∈ Lc.TT, ((lgN Lc.l (alLoc Lc s) : ℝ)) ^ 2 ≤ c2 * Λ ^ 2 := by
      intro s _
      have e1 : ((lgN Lc.l (alLoc Lc s) : ℝ)) ^ 2 ≤ (2 * Λ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hA s) 2
      have e4 : 4 * Λ ^ 2 ≤ c2 * Λ ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
      nlinarith
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
    rw [nsmul_eq_mul]
    ring
end GlobalTheory.KerStd.WordFree
