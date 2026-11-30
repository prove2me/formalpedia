-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_sum_shift_355727cb4d6f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:06:34.124848+00:00
-- url     : https://prove2.me/submissions/c8fe5891-0441-418d-a87c-8f1e265c0359

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_0c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PTorsAvgDescends

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
open RigSymForm
variable (P : RigSymForm ℂ)
namespace GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
theorem _root_.solution {g m : ℕ} (hm : 0 < m) (H : (Fin g → ℤ) → ℂ)
    (hH : ∀ x k, H (x + (m : ℤ) • k) = H x) (s : Fin g → ℤ) :
    ∑ u : Fin g → Fin m, H (torsIdx u + s) = ∑ u : Fin g → Fin m, H (torsIdx u) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  let r : (Fin g → ℤ) → (Fin g → Fin m) := fun x i => ⟨(x i % m).toNat, by
    have := Int.emod_lt_of_pos (x i) hm'; have := Int.emod_nonneg (x i) hm'.ne'; omega⟩
  have hr : ∀ x, H x = H (torsIdx (r x)) := by
    intro x
    have : x = torsIdx (r x) + (m : ℤ) • fun i => x i / m := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, torsIdx, r]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm'.ne'), Int.emod_add_mul_ediv]
    conv_lhs => rw [this]
    exact hH _ _
  have hinj : Function.Injective (fun u : Fin g → Fin m => r (torsIdx u + s)) := by
    intro u u' h
    funext i
    have h1 := congrArg Fin.val (congrFun h i)
    simp only [r, Pi.add_apply, torsIdx] at h1
    have e : (((u i : ℕ) : ℤ) + s i) % (m : ℤ) = (((u' i : ℕ) : ℤ) + s i) % m := by
      have := Int.emod_nonneg (((u i : ℕ) : ℤ) + s i) hm'.ne'
      have := Int.emod_nonneg (((u' i : ℕ) : ℤ) + s i) hm'.ne'
      omega
    have e2 : ((u i : ℕ) : ℤ) ≡ ((u' i : ℕ) : ℤ) [ZMOD m] := Int.ModEq.add_right_cancel' (s i) e
    unfold Int.ModEq at e2
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (u i).isLt),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (u' i).isLt)] at e2
    exact Fin.ext (by exact_mod_cast e2)
  exact Fintype.sum_bijective _ (Finite.injective_iff_bijective.mp hinj) _ _ fun u => hr _
end GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
