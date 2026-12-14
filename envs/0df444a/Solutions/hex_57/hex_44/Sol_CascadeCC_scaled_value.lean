-- Prove2me | solution 1 for CascadeCC.scaled_value
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:31.250406+00:00
-- url     : https://prove2.me/submissions/29712b89-1598-4e04-be35-eb7d6a4240eb

import Mathlib
import Definitions.hex_d2.hex_a3.Def_CascadeCC_Analysis

open CascadeCC

variable {J : ℕ}

private lemma shrinkRevenue (M : Instance J) (j : Fin J) {x c : ℝ}
    (hx : x ∈ Set.Icc 0 M.u) (hc : 0 < c) (hc1 : c ≤ 1) :
    c * M.r j x ≤ M.r j (c * x) := by
  rcases hx.1.eq_or_lt with h | h
  · subst x
    simp [Instance.r]
  have hcx := mul_le_of_le_one_left h.le hc1
  have hp := (M.price_anti j).antitoneOn
    (show c * x ∈ Set.Ioc 0 M.u from ⟨mul_pos hc h, hcx.trans hx.2⟩)
    (show x ∈ Set.Ioc 0 M.u from ⟨h, hx.2⟩) hcx
  unfold Instance.r
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hp (mul_pos hc h).le

private lemma revenueConcave (M : Instance J) (j : Fin J) :
    ConcaveOn ℝ (Set.Icc 0 M.u) (M.r j) := by
  refine concaveOn_iff_forall_pos.mpr ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy c d hc hd hcd
  rcases hx.1.eq_or_lt with h | h
  · subst x
    simpa [Instance.r] using shrinkRevenue M j hy hd (by linarith)
  rcases hy.1.eq_or_lt with h' | h'
  · subst y
    simpa [Instance.r] using shrinkRevenue M j hx hc (by linarith)
  exact (M.concave j).concaveOn.2 (show x ∈ Set.Ioc 0 M.u from ⟨h, hx.2⟩)
    (show y ∈ Set.Ioc 0 M.u from ⟨h', hy.2⟩) hc.le hd.le hcd

private lemma weightedRate (M : Instance J) (j : Fin J) {N : ℕ} (w x : Fin N → ℝ)
    (hw : ∀ t ∈ Finset.univ, 0 ≤ w t) (hx : ∀ t ∈ Finset.univ, x t ∈ Set.Icc 0 M.u) :
    ∃ b ∈ Set.Icc 0 M.u, (∑ t, w t) * b = ∑ t, w t * x t ∧
      (∑ t, w t * M.r j (x t)) ≤ (∑ t, w t) * M.r j b := by
  rcases (Finset.sum_nonneg hw).eq_or_lt with h | h
  · have hz : ∀ t, w t = 0 := fun t =>
      (Finset.sum_eq_zero_iff_of_nonneg hw).mp h.symm t (Finset.mem_univ _)
    exact ⟨0, ⟨le_rfl, M.u_mem.1.le⟩, by simp [hz], by simp [hz]⟩
  have hr := revenueConcave M j
  refine ⟨Finset.univ.centerMass w x, hr.1.centerMass_mem hw h hx, ?_, ?_⟩
  · simp only [Finset.centerMass, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
  · have hj := hr.le_map_centerMass hw h hx
    simp only [Finset.centerMass, smul_eq_mul, Function.comp_apply] at hj ⊢
    exact (inv_mul_le_iff₀ h).mp hj

private lemma nextArrival {n : ℕ} (M : Instance (n + 1)) (x : Fin (n + 1) → ℝ)
    (j : Fin n) :
    arrival M x j.succ =
      (arrival M x j.castSucc - purchase M x j.castSucc) * M.zeta j.castSucc := by
  have hf : Finset.univ.filter (fun i : Fin (n + 1) => i < j.succ) =
      insert j.castSucc (Finset.univ.filter (fun i => i < j.castSucc)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [Fin.ext_iff]
    change i.val < j.val + 1 ↔ i.val = j.val ∨ i.val < j.val
    omega
  unfold purchase arrival
  rw [hf, Finset.prod_insert (by simp)]
  ring

private lemma aggregateArrival (M : Instance J) {N : ℕ} (α : Fin N → Fin J → ℝ)
    (b : Fin J → ℝ)
    (hb : ∀ j, (∑ t, arrival M (α t) j) * b j = ∑ t, purchase M (α t) j) :
    ∀ j, (N : ℝ) * arrival M b j = ∑ t, arrival M (α t) j := by
  cases J with
  | zero => intro j; exact Fin.elim0 j
  | succ n =>
    intro j
    induction j using Fin.induction with
    | zero => simp [arrival]
    | succ j ih =>
      simp_rw [nextArrival]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← hb, ← ih]
      unfold purchase
      ring

private lemma stationaryReduction (M : Instance J) {N : ℕ} (α : Fin N → Fin J → ℝ)
    (hα : ∀ t j, α t j ∈ Set.Icc 0 M.u) :
    ∃ b : Fin J → ℝ, (∀ j, b j ∈ Set.Icc 0 M.u) ∧
      (∀ j, (N : ℝ) * purchase M b j = ∑ t, purchase M (α t) j) ∧
      detObjective M N α ≤ (N : ℝ) * statObjective M b := by
  have hw (j : Fin J) (t : Fin N) : 0 ≤ arrival M (α t) j := by
    refine mul_nonneg M.lam_mem.1 (Finset.prod_nonneg fun i _ => ?_)
    exact mul_nonneg (sub_nonneg.mpr ((hα t i).2.trans M.u_mem.2)) (M.zeta_mem i).1.le
  choose b hb hp hr using fun j => weightedRate M j (fun t => arrival M (α t) j)
    (fun t => α t j) (fun t _ => hw j t) (fun t _ => hα t j)
  have hsum := aggregateArrival M α b hp
  refine ⟨b, hb, ?_, ?_⟩
  · intro j
    unfold purchase
    rw [← mul_assoc, hsum]
    exact hp j
  · unfold detObjective statObjective
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_assoc, hsum]
    exact hr j

private lemma constFeasible (M : Instance J) (T : ℕ) (y b : Fin J → ℝ)
    (hb : ∀ j, b j ∈ Set.Icc 0 M.u) (hp : ∀ j, (T : ℝ) * purchase M b j ≤ y j) :
    Feasible M T y (fun _ => b) := by
  refine ⟨fun _ => hb, fun j => ?_⟩
  simpa using hp j

private lemma constObjective (M : Instance J) (T : ℕ) (b : Fin J → ℝ) :
    detObjective M T (fun _ => b) = (T : ℝ) * statObjective M b := by
  simp [detObjective, statObjective]

private lemma attainedValue (M : Instance J) (T : ℕ) (y a : Fin J → ℝ)
    (ha : IsStationaryOptimal M T y a) :
    detValue M T y = (T : ℝ) * statObjective M a := by
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨fun _ => a, constFeasible M T y a ha.1 ha.2.1, constObjective M T a⟩
  · rintro _ ⟨α, hα, rfl⟩
    exact ha.2.2 α hα

theorem solution (M : Instance J) (T : ℕ) (hT : 0 < T) (y : Fin J → ℝ) (hy : ∀ j, 0 ≤ y j)
    (a : Fin J → ℝ) (ha : IsStationaryOptimal M T y a) (k : ℝ) (hk : 1 ≤ k) (N : ℕ)
    (Y : Fin J → ℕ) (hN : (N : ℝ) = k * T) (hY : ∀ j, (Y j : ℝ) = k * y j) :
    IsStationaryOptimal M N (fun j => (Y j : ℝ)) a ∧
      detValue M N (fun j => (Y j : ℝ)) = (N : ℝ) * statObjective M a ∧
      detValue M T y = (T : ℝ) * statObjective M a := by
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hs : IsStationaryOptimal M N (fun j => (Y j : ℝ)) a := by
    refine ⟨ha.1, ?_, ?_⟩
    · intro j
      change (N : ℝ) * purchase M a j ≤ (Y j : ℝ)
      rw [hN, hY, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ha.2.1 j) hk0.le
    · intro α hα
      obtain ⟨b, hb, hp, hr⟩ := stationaryReduction M α hα.1
      have hf : Feasible M T y (fun _ => b) := by
        refine constFeasible M T y b hb fun j => ?_
        apply (mul_le_mul_iff_right₀ hk0).mp
        rw [← mul_assoc, ← hN, ← hY, hp]
        exact hα.2 j
      have hopt := ha.2.2 _ hf
      rw [constObjective] at hopt
      apply hr.trans
      rw [hN, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hopt hk0.le
  exact ⟨hs, attainedValue M N _ a hs, attainedValue M T y a ha⟩
