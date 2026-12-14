-- Prove2me | solution 1 for PorteusGenSS.lemma_2_value_subadditive
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:17.468938+00:00
-- url     : https://prove2.me/submissions/53a4ac84-628f-42e7-bbe9-9d954c3c4180

import Mathlib
import Definitions.hex_61.hex_d5.Def_PorteusGenSS_IsOrderingCost
import Definitions.hex_98.hex_59.Def_PorteusGenSS_IsTangentPair
import Definitions.hex_c5.hex_07.Def_PorteusGenSS_valueOp

open PorteusGenSS

private lemma cost_subadditive {c : ℝ → ℝ} (hc : IsOrderingCost c)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : c (u + v) ≤ c u + c v := by
  rcases hu.eq_or_lt with h | h
  · simp [← h, hc.2.2]
  have ht : 0 < u + v := add_pos_of_pos_of_nonneg h hv
  have hsum : u / (u + v) + v / (u + v) = 1 := by
    rw [← add_div, div_self ht.ne']
  have hseg := hc.1.2 (Set.mem_Ici.mpr ht.le) (Set.mem_Ici.mpr le_rfl)
  have ha := div_nonneg h.le ht.le
  have hb := div_nonneg hv ht.le
  have h₁ := hseg ha hb hsum
  have h₂ := hseg hb ha ((add_comm _ _).trans hsum)
  simp only [smul_eq_mul, hc.2.2, mul_zero, add_zero, div_mul_cancel₀ _ ht.ne'] at h₁ h₂
  simpa only [← add_mul, hsum, one_mul] using add_le_add h₁ h₂

theorem solution {c h : ℝ → ℝ} (hc : IsOrderingCost c) {x y : ℝ} (hxy : x ≤ y)
    (hbdd : BddBelow (Set.range fun w : Set.Ici x => c ((w : ℝ) - x) + h w)) :
    valueOp c h x ≤ valueOp c h y + c (y - x) ∧
      ∀ a K : ℝ, IsTangentPair c a K → valueOp c h x ≤ valueOp c h y + a * (y - x) + K := by
  have hcost : valueOp c h x ≤ valueOp c h y + c (y - x) := by
    apply sub_le_iff_le_add.mp
    apply le_ciInf
    intro w
    have hyw : y ≤ (w : ℝ) := w.property
    apply sub_le_iff_le_add.mpr
    calc
      valueOp c h x ≤ c ((w : ℝ) - x) + h w :=
        ciInf_le hbdd ⟨w, hxy.trans hyw⟩
      _ ≤ (c ((w : ℝ) - y) + c (y - x)) + h w := by
        rw [← sub_add_sub_cancel (w : ℝ) y x]
        exact add_le_add_left (cost_subadditive hc (sub_nonneg.mpr hyw) (sub_nonneg.mpr hxy)) _
      _ = c ((w : ℝ) - y) + h w + c (y - x) := add_right_comm _ _ _
  refine ⟨hcost, ?_⟩
  rintro a K ⟨_, z, _, hz⟩
  rw [add_assoc]
  exact hcost.trans (add_le_add_right (hz.1.2 (y - x) (sub_nonneg.mpr hxy)) _)
