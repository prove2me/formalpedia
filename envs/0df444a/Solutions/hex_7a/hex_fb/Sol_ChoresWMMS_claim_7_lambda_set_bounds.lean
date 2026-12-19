-- Prove2me | solution 1 for ChoresWMMS.claim_7_lambda_set_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:58:30.917569+00:00
-- url     : https://prove2.me/submissions/e4a7a53c-15cb-441b-9964-20c050009d05

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS
namespace C7X

open Finset

variable {n m : ℕ}

theorem gw_pos (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r : ℕ) (h1 : 1 ≤ r)
    (hk : r ≤ numGroups I) : 0 < groupWeight I r := by
  unfold groupWeight
  rw [dif_pos ⟨h1, hk⟩]
  have hm := (weightValues I).orderEmbOfFin_mem rfl
    ⟨numGroups I - r, by simp only [numGroups] at *; omega⟩
  have key : ∀ x ∈ weightValues I, 0 < x := by
    intro x hx
    simp only [weightValues, mem_image] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact hv.1 a
  exact key _ hm

end C7X
end ChoresWMMS

open ChoresWMMS ChoresWMMS.C7X Finset in
theorem solution {n m : ℕ} (I : ChoresWMMS.Instance (Fin n) (Fin m)) (hv : I.Valid)
    (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ numGroups I) (S : Finset (Fin m)) (c : Fin m → ℝ)
    (hc : ∀ e ∈ S, c e = groupWeight I i) :
    ∑ e ∈ S, c e = S.card * groupWeight I i ∧
    ((S.card : ℝ) < threshold I i → ∑ e ∈ S, c e < ∑ j ∈ Ico 1 i, groupTotal I j) ∧
    (S.card ≤ groupSize I i → ∑ e ∈ S, c e ≤ groupTotal I i) := by
  have hw := gw_pos I hv i hi1 hik
  have hX : ∑ e ∈ S, c e = S.card * groupWeight I i := by
    rw [sum_congr rfl hc, sum_const, nsmul_eq_mul]
  have hL : threshold I i * groupWeight I i = ∑ j ∈ Ico 1 i, groupTotal I j := by
    unfold threshold; field_simp
  refine ⟨hX, fun h => ?_, fun h => ?_⟩
  · rw [hX, ← hL]
    exact mul_lt_mul_of_pos_right h hw
  · rw [hX]
    unfold groupTotal
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hw.le
