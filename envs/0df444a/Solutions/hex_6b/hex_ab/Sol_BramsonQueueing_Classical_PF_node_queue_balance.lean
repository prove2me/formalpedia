-- Prove2me | solution 1 for BramsonQueueing.Classical.PF.node_queue_balance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:13:25.479037+00:00
-- url     : https://prove2.me/submissions/8f12d26f-fb27-40a5-a12d-ea39cccc66ea

import Theorems.hex_e3.hex_b6.Thm_BramsonQueueing_Classical_PF_node_valid
import Theorems.hex_d8.hex_24.Thm_BramsonQueueing_Classical_PF_mass_remove_balance
import Theorems.hex_dc.hex_4a.Thm_BramsonQueueing_Classical_PF_mass_partial_balance

open scoped NNReal ENNReal
open BramsonQueueing.Classical

instance PFnqb_countableState {C : Type*} [Fintype C] (D : Station C) : Countable D.State := by
  unfold Station.State; infer_instance

theorem PFnqb_offRate_offRate {S : Type*} (q : S → S → ℝ≥0∞) :
    offRate (offRate q) = offRate q := by
  funext x y; unfold offRate; split_ifs <;> rfl

theorem PFnqb_diag {S : Type*} (raw : S → S → ℝ≥0∞) (μ : S → ℝ≥0∞) (x : S)
    (hfin : μ x * raw x x ≠ ⊤)
    (h : ∑' x', μ x' * raw x' x = μ x * ∑' y, raw x y) :
    ∑' x', μ x' * offRate raw x' x = μ x * exitRate (offRate raw) x := by
  classical
  have h1 : ∑' x', μ x' * raw x' x = μ x * raw x x + ∑' x', μ x' * offRate raw x' x := by
    rw [ENNReal.tsum_eq_add_tsum_ite x]
    congr 1
    refine tsum_congr fun x' => ?_
    unfold offRate
    by_cases hx : x' = x <;> simp [hx]
  have h2 : ∑' y, raw x y = raw x x + exitRate (offRate raw) x := by
    rw [ENNReal.tsum_eq_add_tsum_ite x]
    congr 1
    unfold exitRate
    rw [PFnqb_offRate_offRate]
    refine tsum_congr fun y => ?_
    unfold offRate
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  rw [h1, h2, mul_add] at h
  exact (ENNReal.add_right_inj hfin).1 h

theorem solution {C : Type*} [Fintype C] (D : Station C) (hD : D.Valid)
    (α : C → ℝ≥0∞) (hα : ∀ k, α k ≠ ⊤) (hfin : ∀ x, D.mass α x ≠ ⊤) (x : D.State) :
    ∑' x', D.mass α x' * offRate (D.node.queue α).rate x' x =
      D.mass α x * exitRate (D.node.queue α).rate x := by
  classical
  have hNV := PF.node_valid D hD
  obtain ⟨hins, -, hrem, -, -, hfinr, -⟩ := hNV
  have hP := PF.mass_partial_balance D hD α hα x
  set μ := D.mass α
  set N := D.node
  have hremz : ∀ k, k ∉ D.classes → ∀ a b, N.remove k a b = 0 := by
    intro k hk a b
    by_contra hne
    exact hk (hrem k a b (pos_iff_ne_zero.2 hne)).1
  let raw : D.State → D.State → ℝ≥0∞ := fun u v =>
    N.internal u v + ∑ k, (α k * N.insert k u v + N.remove k u v)
  have hrate : (D.node.queue α).rate = offRate raw := rfl
  have hR : ∀ k, ∑' x', μ x' * N.remove k x' x = if k ∈ D.classes then α k * μ x else 0 := by
    intro k
    split_ifs with hk
    · exact PF.mass_remove_balance D hD α hα k hk x
    · simp [hremz k hk]
  have hbal : ∑' x', μ x' * raw x' x = μ x * ∑' y, raw x y := by
    have e1 : ∀ x', μ x' * raw x' x =
        μ x' * (N.internal x' x + ∑ k, α k * N.insert k x' x) + ∑ k, μ x' * N.remove k x' x := by
      intro x'
      simp only [raw, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      ring
    have e2 : ∑' y, raw x y = ∑' y, N.internal x y +
        ∑ k, α k * ∑' y, N.insert k x y + ∑ k, ∑' y, N.remove k x y := by
      simp only [raw]
      rw [ENNReal.tsum_add, Summable.tsum_finsetSum (fun k _ => ENNReal.summable)]
      simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, Finset.sum_add_distrib]
      ring
    rw [tsum_congr e1, ENNReal.tsum_add, Summable.tsum_finsetSum (fun k _ => ENNReal.summable),
      e2, hP]
    simp only [hR, hins]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, mul_add]
    rw [← Finset.sum_mul]
    change _ = μ x * _ + μ x * ∑ k ∈ D.classes, α k + _
    ring
  have hfinraw : raw x x ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.le_tsum (f := fun y => raw x y) x)
    have e2 : ∑' y, raw x y = ∑' y, N.internal x y +
        ∑ k, α k * ∑' y, N.insert k x y + ∑ k, ∑' y, N.remove k x y := by
      simp only [raw]
      rw [ENNReal.tsum_add, Summable.tsum_finsetSum (fun k _ => ENNReal.summable)]
      simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, Finset.sum_add_distrib]
      ring
    rw [e2]
    have hf := hfinr x
    rw [ENNReal.add_ne_top] at hf
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hf.2, ?_⟩, hf.1⟩
    refine ENNReal.sum_ne_top.2 fun k _ => ENNReal.mul_ne_top (hα k) ?_
    rw [hins]; split_ifs <;> simp
  rw [hrate, PFnqb_offRate_offRate]
  exact PFnqb_diag raw μ x (ENNReal.mul_ne_top (hfin x) hfinraw) hbal
