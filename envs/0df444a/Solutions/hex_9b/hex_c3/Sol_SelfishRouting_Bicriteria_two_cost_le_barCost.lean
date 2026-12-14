-- Prove2me | solution 1 for SelfishRouting.Bicriteria.two_cost_le_barCost
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:19:04.988239+00:00
-- url     : https://prove2.me/submissions/2e28c4f8-de65-4c99-b444-ba2e54783074

import Mathlib
import Definitions.hex_6f.hex_cc.Def_KellyStochasticNetworks_Wardrop
import Definitions.hex_9c.hex_7d.Def_SelfishRouting_Bicriteria_Model
import Definitions.hex_24.hex_c6.Def_SelfishRouting_Bicriteria_BarLatency

open KellyStochasticNetworks SelfishRouting.Bicriteria

private theorem used_path_minimal {J R Sd : ℕ} {A : Fin J → Fin R → ℝ}
    {s : Fin R → Fin Sd} {ℓ : Fin J → ℝ → ℝ} {rate : Fin Sd → ℝ} {x : Fin R → ℝ}
    (hA : ∀ j r, 0 ≤ A j r) (hℓcont : ∀ j, ContinuousOn (ℓ j) (Set.Ici 0))
    (hx : IsNashFlow A s ℓ rate x) (p q : Fin R) (hs : s p = s q) (hp : 0 < x p) :
    pathLatency A ℓ x p ≤ pathLatency A ℓ x q := by
  by_cases heq : p = q
  · exact heq ▸ le_rfl
  have hshift (r : Fin R) : Continuous (fun δ => shiftFlow x p q δ r) := by
    unfold shiftFlow
    split_ifs <;> fun_prop
  have hcont : ContinuousOn (fun δ => pathLatency A ℓ (shiftFlow x p q δ) q)
      (Set.Icc 0 (x p)) := by
    unfold pathLatency
    refine continuousOn_finsetSum _ fun j _ => ContinuousOn.mul ?_ continuousOn_const
    refine (hℓcont j).comp' (f := fun δ => linkFlow A (shiftFlow x p q δ) j) ?_ ?_
    · unfold linkFlow
      exact (continuous_finsetSum _ fun r _ => continuous_const.mul (hshift r)).continuousOn
    · intro δ hδ
      refine Finset.sum_nonneg fun r _ => mul_nonneg (hA j r) ?_
      unfold shiftFlow
      split_ifs with h
      · subst r
        exact sub_nonneg.mpr hδ.2
      · exact add_nonneg (hx.1.1 r) hδ.1
      · exact hx.1.1 r
  -- The Nash inequality holds for positive transfers; extend it to zero.
  have hn : Set.MapsTo (fun δ => pathLatency A ℓ (shiftFlow x p q δ) q)
      (Set.Ioc 0 (x p)) (Set.Ici (pathLatency A ℓ x p)) :=
    fun δ hδ => hx.2 p q hs heq δ hδ.1 hδ.2
  have hc := hn.closure_of_continuousOn (by rw [closure_Ioc hp.ne]; exact hcont)
  rw [closure_Ioc hp.ne, isClosed_Ici.closure_eq] at hc
  have hzero : pathLatency A ℓ x p ≤ pathLatency A ℓ (shiftFlow x p q 0) q :=
    hc (Set.left_mem_Icc.mpr hp.le)
  have hshift0 : shiftFlow x p q 0 = x := by
    funext r
    simp [shiftFlow]
  rwa [hshift0] at hzero

theorem solution {J R Sd : ℕ} (A : Fin J → Fin R → ℝ) (s : Fin R → Fin Sd)
    (ℓ : Fin J → ℝ → ℝ) (rate : Fin Sd → ℝ)
    (hA : ∀ j r, A j r = 0 ∨ A j r = 1)
    (hrate : ∀ i, 0 < rate i)
    (hℓnn : ∀ j t, 0 ≤ t → 0 ≤ ℓ j t)
    (hℓmono : ∀ j, MonotoneOn (ℓ j) (Set.Ici 0))
    (hℓcont : ∀ j, ContinuousOn (ℓ j) (Set.Ici 0))
    (x y : Fin R → ℝ) (hx : IsNashFlow A s ℓ rate x)
    (hy : y ∈ wardropFeasible s (fun i => 2 * rate i)) :
    2 * cost A ℓ x ≤
      ∑ r, (∑ j, barLatency ℓ (linkFlow A x) j (linkFlow A y j) * A j r) * y r := by
  have hA0 (j r) : 0 ≤ A j r := by rcases hA j r with h | h <;> simp [h]
  have hmin := used_path_minimal hA0 hℓcont hx
  let b (r : Fin R) := ∑ j, barLatency ℓ (linkFlow A x) j (linkFlow A y j) * A j r
  have hbar (r : Fin R) : pathLatency A ℓ x r ≤ b r := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hA0 j r)
    have hlink : 0 ≤ linkFlow A x j :=
      Finset.sum_nonneg fun q _ => mul_nonneg (hA0 j q) (hx.1.1 q)
    unfold barLatency
    split_ifs with h
    · exact le_rfl
    · exact hℓmono j hlink (hlink.trans (le_of_not_ge h)) (le_of_not_ge h)
  change 2 * (∑ r, pathLatency A ℓ x r * x r) ≤ ∑ r, b r * y r
  rw [← Finset.sum_fiberwise Finset.univ s (fun r => pathLatency A ℓ x r * x r),
      ← Finset.sum_fiberwise Finset.univ s (fun r => b r * y r), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨p, hp, hxp⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((hx.1.2 i).trans_ne (hrate i).ne')
  have hsp := (Finset.mem_filter.mp hp).2
  have hpos := lt_of_le_of_ne (hx.1.1 p) hxp.symm
  have hcost : (∑ r ∈ Finset.univ.filter (fun r => s r = i), pathLatency A ℓ x r * x r) =
      pathLatency A ℓ x p * rate i := by
    rw [← hx.1.2 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    by_cases hz : x r = 0
    · simp [hz]
    have hs := ((Finset.mem_filter.mp hr).2).trans hsp.symm
    have heq := le_antisymm (hmin r p hs (lt_of_le_of_ne (hx.1.1 r) (Ne.symm hz)))
      (hmin p r hs.symm hpos)
    rw [heq]
  have hyi : (∑ r ∈ Finset.univ.filter (fun r => s r = i), y r) = 2 * rate i := hy.2 i
  rw [hcost, mul_left_comm, ← hyi, Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right ?_ (hy.1 r)
  exact (hmin p r (hsp.trans (Finset.mem_filter.mp hr).2.symm) hpos).trans (hbar r)
