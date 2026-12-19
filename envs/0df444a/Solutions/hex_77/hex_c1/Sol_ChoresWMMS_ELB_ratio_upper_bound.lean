-- Prove2me | solution 1 for ChoresWMMS.ELB.ratio_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:01:52.152765+00:00
-- url     : https://prove2.me/submissions/25ecf17d-4c26-4ed5-a964-7ffc0679441a

import Theorems.hex_d0.hex_f5.Thm_ChoresWMMS_ELB_wmms_lower_bounds

open Finset ChoresWMMS ChoresWMMS.ELB

namespace ERU

theorem wmms_nonneg (t K : ℕ) (ht : 1 ≤ t) [NeZero K] (x : Node K) : 0 ≤ WMMS (inst t K) x := by
  have hg : 0 < g t := by
    unfold g; have : (0 : ℝ) < t := by exact_mod_cast ht
    have := one_div_pos.mpr this; linarith
  have hw : ∀ y : Node K, 0 < (inst t K).w y := by
    intro y; show 0 < weight t y; unfold weight; split_ifs
    · exact_mod_cast ht
    · exact div_pos (pow_pos hg _) (by positivity)
  unfold WMMS
  apply mul_nonneg (hw x).le
  apply Finset.le_inf'; intro A _
  unfold unfairness
  obtain ⟨y⟩ := (inferInstance : Nonempty (Node K))
  refine le_trans ?_ (Finset.le_sup' _ (mem_univ y))
  apply div_nonneg _ (hw y).le
  apply Finset.sum_nonneg; intro h _; show 0 ≤ cost x h; unfold cost; positivity

/-- Sum over nodes of groups `≤ ℓ` of a function of the group index. -/
theorem sum_nodes_le (K ℓ : ℕ) (hℓ : ℓ < K) (F : ℕ → ℝ) :
    ∑ y ∈ univ.filter (fun y : Node K => (y.1 : ℕ) ≤ ℓ), F (y.1 : ℕ) =
      ∑ b ∈ range (ℓ + 1), (2 : ℝ) ^ b * F b := by
  rw [Finset.sum_filter, Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun a => ((2 ^ a : ℕ) : ℝ) * if a ≤ ℓ then F a else 0) K]
  rw [← Finset.sum_range_add_sum_Ico _ (show ℓ + 1 ≤ K by omega)]
  have h2 : ∑ k ∈ Ico (ℓ + 1) K, ((2 ^ k : ℕ) : ℝ) * (if k ≤ ℓ then F k else 0) = 0 := by
    apply Finset.sum_eq_zero; intro k hk
    rw [Finset.mem_Ico] at hk; rw [if_neg (by omega), mul_zero]
  rw [h2, add_zero]
  apply Finset.sum_congr rfl; intro k hk
  rw [Finset.mem_range] at hk; rw [if_pos (by omega)]; push_cast; ring


/-- The allocation of the upper bound: blocks `< t` go to the root, block `b ≥ t` goes to group
`b - t + 1`, `2^(t-1)` consecutive items per agent. -/
def alloc (t K : ℕ) (ht1 : 1 ≤ t) (hK0 : 0 < K) (h : Node K) : Node K :=
  if hb : (h.1 : ℕ) < t then ⟨⟨0, hK0⟩, ⟨0, by positivity⟩⟩
  else ⟨⟨(h.1 : ℕ) - t + 1, by
      have h1 := h.1.isLt; have h2 : t ≤ (h.1 : ℕ) := Nat.le_of_not_lt hb; omega⟩,
    ⟨(h.2 : ℕ) / 2 ^ (t - 1), by
      have h2 := h.2.isLt
      have h3 : t ≤ (h.1 : ℕ) := Nat.le_of_not_lt hb
      have he : (h.1 : ℕ) = ((h.1 : ℕ) - t + 1) + (t - 1) := by omega
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← he]
      exact h2⟩⟩

end ERU

open ERU

theorem solution (t : ℕ) (ht : 4 ≤ t) (K : ℕ) [NeZero K] (hK : t + 1 ≤ K) :
    ∃ A : Node K → Node K, IsApproxWMMS (inst t K) (g t ^ (t - 1)) A := by
  classical
  have hK0 : 0 < K := by omega
  refine ⟨alloc t K (by omega) hK0, fun x => ?_⟩
  set A := alloc t K (by omega) hK0 with hAdef
  have hgpos : 0 < g t := by
    unfold g; have : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have := one_div_pos.mpr this; linarith
  have hχ : 0 < g t ^ (t - 1) := pow_pos hgpos _
  have hA_lt : ∀ h : Node K, (h.1 : ℕ) < t → ((A h).1 : ℕ) = 0 := by
    intro h hh; simp only [hAdef, alloc, dif_pos hh]
  have hA_ge : ∀ h : Node K, ¬ (h.1 : ℕ) < t →
      ((A h).1 : ℕ) = (h.1 : ℕ) - t + 1 ∧ ((A h).2 : ℕ) = (h.2 : ℕ) / 2 ^ (t - 1) := by
    intro h hh; rw [hAdef]; unfold alloc; rw [dif_neg hh]; exact ⟨rfl, rfl⟩
  have hcnn : ∀ y h : Node K, 0 ≤ (inst t K).v y h := fun y h => by
    show 0 ≤ cost y h; unfold cost; positivity
  show (inst t K).cost x (bundle A x) ≤ g t ^ (t - 1) * WMMS (inst t K) x
  by_cases hx0 : (x.1 : ℕ) = 0
  · have hlow := wmms_lower_bounds t ht K hK x (by omega)
    rw [if_pos hx0] at hlow
    have hsub : bundle A x ⊆ univ.filter (fun h : Node K => (h.1 : ℕ) ≤ t - 1) := by
      intro h hh
      simp only [bundle, mem_filter, mem_univ, true_and] at hh ⊢
      by_contra hc
      have := (hA_ge h (by omega)).1
      rw [hh] at this; omega
    have hcost : (inst t K).cost x (bundle A x) ≤ t := by
      calc _ ≤ ∑ h ∈ univ.filter (fun h : Node K => (h.1 : ℕ) ≤ t - 1), (inst t K).v x h :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => hcnn x h)
        _ = t := by
            have := sum_nodes_le K (t - 1) (by omega) (fun b => 1 / (2 : ℝ) ^ max (x.1 : ℕ) b)
            refine this.trans ?_
            rw [hx0]
            have : ∀ b ∈ range (t - 1 + 1), (2 : ℝ) ^ b * (1 / 2 ^ max 0 b) = 1 := by
              intro b _; rw [max_eq_right (Nat.zero_le b)]; field_simp
            rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              mul_one, show t - 1 + 1 = t by omega]
    calc _ ≤ (t : ℝ) := hcost
      _ = g t ^ (t - 1) * (t / g t ^ (t - 1)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hχ.le
  · by_cases hne : (bundle A x).Nonempty
    · have hitem : ∀ h ∈ bundle A x, (h.1 : ℕ) = (x.1 : ℕ) + t - 1 ∧
          (h.2 : ℕ) / 2 ^ (t - 1) = (x.2 : ℕ) := by
        intro h hh
        simp only [bundle, mem_filter, mem_univ, true_and] at hh
        have hb : ¬ (h.1 : ℕ) < t := by
          intro hc; have := hA_lt h hc; rw [hh] at this; exact hx0 this
        obtain ⟨e1, e2⟩ := hA_ge h hb
        rw [hh] at e1 e2
        exact ⟨by omega, e2.symm⟩
      obtain ⟨h0, hh0⟩ := hne
      have hxK : (x.1 : ℕ) + t ≤ K := by
        have := (hitem h0 hh0).1; have := h0.1.isLt; omega
      have hlow := wmms_lower_bounds t ht K hK x hxK
      rw [if_neg hx0] at hlow
      have hcard : (bundle A x).card ≤ 2 ^ (t - 1) := by
        have := Finset.card_le_card_of_injOn (fun h : Node K => (h.2 : ℕ) % 2 ^ (t - 1))
          (s := bundle A x) (t := range (2 ^ (t - 1)))
          (fun h _ => by simp [Nat.mod_lt _ (show 0 < 2 ^ (t - 1) by positivity)])
          (by
            intro h1 hh1 h2 hh2 heq
            obtain ⟨e1, f1⟩ := hitem h1 hh1
            obtain ⟨e2, f2⟩ := hitem h2 hh2
            have hv : (h1.2 : ℕ) = (h2.2 : ℕ) := by
              rw [← Nat.div_add_mod (h1.2 : ℕ) (2 ^ (t - 1)),
                ← Nat.div_add_mod (h2.2 : ℕ) (2 ^ (t - 1)), f1, f2]
              simp only at heq
              rw [heq]
            obtain ⟨c1, k1⟩ := h1
            obtain ⟨c2, k2⟩ := h2
            simp only at e1 e2 hv
            have hc : c1 = c2 := Fin.ext (by omega)
            subst hc
            simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
            exact Fin.ext hv)
        simpa using this
      have hcost : (inst t K).cost x (bundle A x) ≤ 1 / 2 ^ (x.1 : ℕ) := by
        calc (inst t K).cost x (bundle A x)
            = ∑ h ∈ bundle A x, (1 / (2 : ℝ) ^ ((x.1 : ℕ) + t - 1)) := by
              unfold Instance.cost
              refine Finset.sum_congr rfl fun h hh => ?_
              show cost x h = _
              unfold cost
              rw [(hitem h hh).1, max_eq_right (by omega)]
          _ = (bundle A x).card * (1 / (2 : ℝ) ^ ((x.1 : ℕ) + t - 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 ^ (t - 1) * (1 / (2 : ℝ) ^ ((x.1 : ℕ) + t - 1)) := by
              gcongr; exact_mod_cast hcard
          _ = 1 / 2 ^ (x.1 : ℕ) := by
              rw [show (x.1 : ℕ) + t - 1 = (x.1 : ℕ) + (t - 1) by omega, pow_add]
              field_simp
      calc _ ≤ 1 / (2 : ℝ) ^ (x.1 : ℕ) := hcost
        _ = g t ^ (t - 1) * (1 / (g t ^ (t - 1) * 2 ^ (x.1 : ℕ))) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow hχ.le
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      unfold Instance.cost
      rw [hne, Finset.sum_empty]
      exact mul_nonneg hχ.le (wmms_nonneg t K (by omega) x)
