-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_C_mul_prod_a71add7418f0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:29:04.823796+00:00
-- url     : https://prove2.me/submissions/791e9c5f-261c-4512-b07f-89331ddff04e

import Mathlib
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecursion
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_fa.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PBaseChangeAvoid
import Definitions.hex_3e.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Imports
import Definitions.hex_44.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PChowHeightRecQ
import Theorems.hex_e4.hex_23.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_C_3fc881cfbf25
import Theorems.hex_80.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_mul_f9adee63fc4e
import Theorems.hex_e1.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_pow_8ae4b9108906

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.ChowHeightRecQ
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt geoNum charOf arInt)
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.ChowHeightRecQ
theorem _root_.solution (h : HermNorm n) {k : ℕ} {ι : Type*} (s : Finset ι) (m d : ι → ℕ)
    (g : ι → MvPolynomial (Fin k × Fin n) ℚ) (hg : ∀ i ∈ s, g i ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    chowHtAt h k (∑ i ∈ s, m i * d i) (C c * ∏ i ∈ s, g i ^ m i) =
      ∑ i ∈ s, (m i : ℝ) * chowHtAt h k (d i) (g i) := by
  classical
  have hP : ∀ t ⊆ s, ∏ i ∈ t, g i ^ m i ≠ 0 := fun t ht =>
    Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hg i (ht hi))
  have hprod : ∀ t ⊆ s, chowHtAt h k (∑ i ∈ t, m i * d i) (∏ i ∈ t, g i ^ m i) =
      ∑ i ∈ t, (m i : ℝ) * chowHtAt h k (d i) (g i) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sum_empty, Finset.prod_empty, Finset.sum_empty, ← C_1]
      exact chowHtAt_C h k one_ne_zero
    | insert a t ha ih =>
      intro hts
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
        chowHtAt_mul h k _ _ (pow_ne_zero _ (hg a (hts (Finset.mem_insert_self a t))))
          (hP t (fun x hx => hts (Finset.mem_insert_of_mem hx))),
        chowHtAt_pow h _ (hg a (hts (Finset.mem_insert_self a t))),
        ih (fun x hx => hts (Finset.mem_insert_of_mem hx))]
  have := chowHtAt_mul h k 0 (∑ i ∈ s, m i * d i) (C_ne_zero.mpr hc) (hP s le_rfl)
  rw [zero_add] at this
  rw [this, chowHtAt_C h k hc, zero_add, hprod s le_rfl]
end GroundTheory.Heights₂.Heights.ChowHeightRecQ
