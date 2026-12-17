-- Prove2me | solution 1 for Sennott1989.AvgCost.corollary_prop_5
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-06T05:27:58.990146+00:00
-- url     : https://prove2.me/submissions/7e9b2e74-3056-4306-ab64-628ef93740d0

import Mathlib
import Definitions.hex_15.hex_4d.Def_Sennott1989_AvgCost_Assumptions
import Definitions.hex_d0.hex_f6.Def_KellyStochasticNetworks_MaxWeight_Chain
import Theorems.hex_84.hex_56.Thm_ProcessingNetworks_DTMCFoster_theorem_C_27
import Theorems.hex_65.hex_e4.Thm_SennottDP_MarkovCost_lyapunov_positive_recurrent
import Theorems.hex_3b.hex_21.Thm_Sennott1989_AvgCost_proposition_5_i

open scoped ENNReal NNReal
open Classical

namespace Sennott1989CorProp5Aux

open KellyStochasticNetworks.MaxWeight

variable {S : Type} [Countable S]

/-- The `PMF`-valued transition law of a Sennott chain. -/
noncomputable def toChain (Γ : SennottDP.MarkovCost.MC S) : Chain S :=
  fun i => ⟨Γ.P i, by rw [← Γ.P_sum i]; exact ENNReal.summable.hasSum⟩

theorem toChain_apply (Γ : SennottDP.MarkovCost.MC S) (i j : S) :
    toChain Γ i j = Γ.P i j := rfl

/-- Last-step decomposition of `transitionPower`. -/
theorem tp_succ' (P : Chain S) (n : ℕ) (i j : S) :
    transitionPower P (n + 1) i j = ∑' k, transitionPower P n i k * P k j := by
  induction n generalizing i j with
  | zero =>
    show ∑' k, P i k * transitionPower P 0 k j = ∑' k, transitionPower P 0 i k * P k j
    rw [tsum_eq_single j (fun k hk => by simp [transitionPower, hk]),
      tsum_eq_single i (fun k hk => by simp [transitionPower, Ne.symm hk])]
    simp [transitionPower]
  | succ n ih =>
    show ∑' k, P i k * transitionPower P (n + 1) k j =
      ∑' l, transitionPower P (n + 1) i l * P l j
    conv_lhs => enter [1, k]; rw [ih k j]
    conv_rhs => enter [1, l]; rw [show transitionPower P (n + 1) i l =
      ∑' k, P i k * transitionPower P n k l from rfl]
    simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, mul_assoc]
    exact ENNReal.tsum_comm

theorem tp_eq_nStep (Γ : SennottDP.MarkovCost.MC S) (n : ℕ) (i j : S) :
    transitionPower (toChain Γ) n i j = SennottDP.MarkovCost.nStep Γ n i j := by
  induction n generalizing j with
  | zero =>
    show (if i = j then 1 else 0) = (if i = j then 1 else 0)
    rfl
  | succ n ih =>
    rw [tp_succ']
    show _ = ∑' k, SennottDP.MarkovCost.nStep Γ n i k * Γ.P k j
    simp_rw [ih]
    rfl

theorem irr (Γ : SennottDP.MarkovCost.MC S) (h : SennottDP.MarkovCost.Irreducible Γ) :
    Irreducible (toChain Γ) := by
  intro i j
  obtain ⟨⟨t, ht⟩, _⟩ := h i j
  exact ⟨t, by rw [tp_eq_nStep]; exact ht⟩

theorem tp_one (P : Chain S) (i j : S) : transitionPower P 1 i j = P i j := by
  show ∑' k, P i k * transitionPower P 0 k j = _
  rw [tsum_eq_single j (fun k hk => by simp [transitionPower, hk])]
  simp [transitionPower]

/-- First-step identity for the mean passage time `E_i(T_K)`. -/
theorem mr_eq (P : Chain S) (K : Set S) (i : S) :
    meanReturn P K i = 1 + ∑' j, if j ∈ K then 0 else P i j * meanReturn P K j := by
  unfold meanReturn
  rw [tsum_eq_zero_add' ENNReal.summable]
  rw [show avoidProbability P K 0 i = 1 from rfl]
  congr 1
  show ∑' n, (∑' j, if j ∈ K then 0 else P i j * avoidProbability P K n j) = _
  rw [ENNReal.tsum_comm]
  congr 1
  funext j
  split_ifs
  · simp
  · exact ENNReal.tsum_mul_left

theorem mr_finite_of_step (P : Chain S) (K : Set S) {k j : S} (hk : meanReturn P K k < ∞)
    (hkj : P k j ≠ 0) (hj : j ∉ K) : meanReturn P K j < ∞ := by
  have h1 : P k j * meanReturn P K j ≤ meanReturn P K k := by
    rw [mr_eq P K k]
    refine le_trans ?_ le_add_self
    refine le_trans ?_ (ENNReal.le_tsum j)
    simp [hj]
  have h2 : P k j * meanReturn P K j < ∞ := lt_of_le_of_lt h1 hk
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon, ENNReal.mul_top hkj] at h2
  exact lt_irrefl _ h2

theorem mr_all_finite (Γ : SennottDP.MarkovCost.MC S)
    (hirr : SennottDP.MarkovCost.Irreducible Γ)
    (z : S) (hz : meanReturn (toChain Γ) {z} z < ∞) (j : S) :
    meanReturn (toChain Γ) {z} j < ∞ := by
  obtain ⟨⟨t, ht⟩, -⟩ := hirr z j
  induction t generalizing j with
  | zero =>
    have : z = j := by
      by_contra h
      simp [SennottDP.MarkovCost.nStep, h] at ht
    subst this
    exact hz
  | succ t ih =>
    have ht' : 0 < ∑' k, SennottDP.MarkovCost.nStep Γ t z k * Γ.P k j := ht
    obtain ⟨k, hk⟩ : ∃ k, SennottDP.MarkovCost.nStep Γ t z k * Γ.P k j ≠ 0 := by
      by_contra h
      push_neg at h
      rw [ENNReal.tsum_eq_zero.mpr h] at ht'
      exact lt_irrefl _ ht'
    rw [mul_ne_zero_iff] at hk
    have hkf := ih k (pos_iff_ne_zero.mpr hk.1)
    by_cases hjz : j = z
    · subst hjz
      exact hz
    · exact mr_finite_of_step (toChain Γ) {z} hkf (by rw [toChain_apply]; exact hk.2)
        (by simpa using hjz)

/-- Positive recurrence in the Kelly sense gives positive recurrence in Sennott's sense, via
the Lyapunov function `y(j) = E_j(T_z)` (`y(z) = 0`) and Sennott's Corollary C.1.6. -/
theorem posrec (Γ : SennottDP.MarkovCost.MC S) (hirr : SennottDP.MarkovCost.Irreducible Γ)
    (hpr : PositiveRecurrent (toChain Γ)) (z : S) :
    SennottDP.MarkovCost.PositiveRecurrent Γ z := by
  have hfin : ∀ j, meanReturn (toChain Γ) {z} j < ∞ := mr_all_finite Γ hirr z (hpr z)
  let y : S → ℝ≥0 := fun j => if j = z then 0 else (meanReturn (toChain Γ) {z} j).toNNReal
  have hy : ∀ j, ((y j : ℝ≥0) : ℝ≥0∞) =
      if j ∈ ({z} : Set S) then 0 else meanReturn (toChain Γ) {z} j := by
    intro j
    by_cases h : j = z
    · simp [y, h]
    · simp [y, h, ENNReal.coe_toNNReal (hfin j).ne]
  have hsum : ∀ i, ∑' j, Γ.P i j * (y j : ℝ≥0∞) =
      ∑' j, if j ∈ ({z} : Set S) then 0 else toChain Γ i j * meanReturn (toChain Γ) {z} j := by
    intro i
    congr 1
    funext j
    rw [hy j]
    split_ifs <;> simp [toChain_apply]
  have hid : ∀ i, meanReturn (toChain Γ) {z} i = 1 + ∑' j, Γ.P i j * (y j : ℝ≥0∞) := by
    intro i
    rw [hsum i]
    exact mr_eq _ _ i
  have key := SennottDP.MarkovCost.lyapunov_positive_recurrent Γ z y 1 one_pos ?_ ?_
  · exact key.2.2.2
  · have h2 := hfin z
    rw [hid z] at h2
    exact lt_of_le_of_lt le_add_self h2
  · intro i hi
    rw [hy i, if_neg (by simpa using hi), hid i, ENNReal.coe_one]
    exact le_of_eq (add_comm _ _)

end Sennott1989CorProp5Aux

open Sennott1989CorProp5Aux in
theorem solution {Act : Type} (M : SennottDP.Discounted.MDC ℕ Act)
    (f : SennottDP.Discounted.StationaryPolicy M)
    (hirr : SennottDP.MarkovCost.Irreducible (Sennott1989.AvgCost.inducedChain M f))
    (r : ℕ → ℝ≥0) (N : ℕ)
    (hfin : ∀ i, i ≤ N → ∑' j, M.P i (f.1 i) j * (r j : ℝ≥0∞) < ⊤)
    (hdrift : ∀ i, N < i →
      ∑' j, M.P i (f.1 i) j * (r j : ℝ≥0∞) + (M.C i (f.1 i) : ℝ≥0∞) ≤ (r i : ℝ≥0∞))
    (hpos : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ i, N < i → ε ≤ M.C i (f.1 i)) :
    Sennott1989.AvgCost.Assumption1 M ∧ ∃ Mb : ℕ → ℝ, Sennott1989.AvgCost.Assumption3 M Mb := by
  obtain ⟨ε, hε, hεC⟩ := hpos
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by simpa using hε.ne'
  have hεt : (ε : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  let V : ℕ → ℝ≥0 := fun j => r j / ε
  let B : ℕ → ℝ≥0 := fun i => (∑' j, M.P i (f.1 i) j * (V j : ℝ≥0∞)).toNNReal
  let b : ℝ≥0 := (∑ i ∈ Finset.range (N + 1), B i) + 1
  have hV : ∀ j, (V j : ℝ≥0∞) = (r j : ℝ≥0∞) / ε := fun j => ENNReal.coe_div hε.ne'
  have hsumV : ∀ i, ∑' j, M.P i (f.1 i) j * (V j : ℝ≥0∞) =
      (∑' j, M.P i (f.1 i) j * (r j : ℝ≥0∞)) / ε := by
    intro i
    simp_rw [hV, div_eq_mul_inv, ← mul_assoc]
    exact ENNReal.tsum_mul_right
  have hpr : KellyStochasticNetworks.MaxWeight.PositiveRecurrent (toChain (Sennott1989.AvgCost.inducedChain M f)) := by
    refine ProcessingNetworks.DTMCFoster.theorem_C_27 _ (irr _ hirr) b (by positivity)
      {i | i ≤ N} (Set.finite_Iic N) (fun _ => 1) (fun _ => le_rfl) V ?_
    intro x
    simp only [tp_one, toChain_apply, Nat.cast_one]
    change ∑' y, M.P x (f.1 x) y * (V y : ℝ≥0∞) + 1 ≤ (V x : ℝ≥0∞) + _
    by_cases hx : x ≤ N
    · rw [Set.indicator_of_mem (show x ∈ {i | i ≤ N} from hx)]
      have hlt : ∑' j, M.P x (f.1 x) j * (V j : ℝ≥0∞) < ⊤ := by
        rw [hsumV]
        exact ENNReal.div_lt_top (hfin x hx).ne hε0
      have hB : ∑' j, M.P x (f.1 x) j * (V j : ℝ≥0∞) = (B x : ℝ≥0∞) :=
        (ENNReal.coe_toNNReal hlt.ne).symm
      have hBb : B x + 1 ≤ b := by
        have : B x ≤ ∑ i ∈ Finset.range (N + 1), B i :=
          Finset.single_le_sum (f := B) (fun _ _ => bot_le)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hx))
        exact add_le_add_left this 1
      rw [hB]
      calc (B x : ℝ≥0∞) + 1 = ((B x + 1 : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
        _ ≤ (b : ℝ≥0∞) := by exact_mod_cast hBb
        _ ≤ (V x : ℝ≥0∞) + b := le_add_self
    · rw [Set.indicator_of_notMem (show x ∉ {i | i ≤ N} from hx), add_zero, hsumV, hV]
      have hN : N < x := not_le.mp hx
      have hc : (ε : ℝ≥0∞) ≤ M.C x (f.1 x) := by exact_mod_cast hεC x hN
      calc (∑' j, M.P x (f.1 x) j * (r j : ℝ≥0∞)) / ε + 1
          = ((∑' j, M.P x (f.1 x) j * (r j : ℝ≥0∞)) + ε) / ε := by
            rw [ENNReal.add_div, ENNReal.div_self hε0 hεt]
        _ ≤ (r x : ℝ≥0∞) / ε :=
            ENNReal.div_le_div_right (le_trans (add_le_add_right hc _) (hdrift x hN)) _
  have hER : Sennott1989.AvgCost.IrredErgodic (Sennott1989.AvgCost.inducedChain M f) :=
    ⟨hirr, posrec _ hirr hpr⟩
  exact Sennott1989.AvgCost.proposition_5_i M f ⟨hER, Or.inr (Or.inr ⟨N, r, hfin, hdrift⟩)⟩
