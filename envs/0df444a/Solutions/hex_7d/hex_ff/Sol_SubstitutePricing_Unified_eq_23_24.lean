-- Prove2me | solution 1 for SubstitutePricing.Unified.eq_23_24
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:10:10.795319+00:00
-- url     : https://prove2.me/submissions/c44840f5-ab21-40df-bd25-62ec759f4fc1

import Theorems.hex_13.hex_69.Thm_SubstitutePricing_Unified_proposition_1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace Round2UnifiedRoot
open SubstitutePricing.Unified

variable (M : Model)

lemma den_pos (x : Fin M.n → ℕ) (r : Fin M.n → ℝ) : 0 < M.den x r := by
  unfold Model.den
  have h1 := Real.exp_pos (M.u0 / M.μ)
  have h2 : 0 ≤ ∑ j ∈ M.S x, Real.exp ((M.a j - r j) / M.μ) :=
    Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)
  linarith

lemma P_of_mem {x : Fin M.n → ℕ} (r : Fin M.n → ℝ) {i : Fin M.n} (hi : i ∈ M.S x) :
    M.P x r i = Real.exp ((M.a i - r i) / M.μ) / M.den x r := by
  simp [Model.P, hi]

lemma sumP_add_P0 (x : Fin M.n → ℕ) (r : Fin M.n → ℝ) :
    (∑ i ∈ M.S x, M.P x r i) + M.P0 x r = 1 := by
  have hd := den_pos M x r
  rw [Finset.sum_congr rfl (fun i hi => P_of_mem M r hi), ← Finset.sum_div, Model.P0,
    ← add_div, div_eq_one_iff_eq hd.ne']
  rfl

lemma obj_eq (V : (Fin M.n → ℕ) → ℝ) (x : Fin M.n → ℕ) (r : Fin M.n → ℝ) :
    M.obj V x r = V x + M.lam * ∑ i ∈ M.S x, M.P x r i * (r i - (V x - V (M.sell x i))) := by
  have h := sumP_add_P0 M x r
  unfold Model.obj
  have e1 : ∑ i ∈ M.S x, M.P x r i * (r i - (V x - V (M.sell x i))) =
      (∑ i ∈ M.S x, r i * M.P x r i) + (∑ i ∈ M.S x, M.P x r i * V (M.sell x i))
        - (∑ i ∈ M.S x, M.P x r i) * V x := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [e1]
  have h0 : M.P0 x r = 1 - ∑ i ∈ M.S x, M.P x r i := by linarith
  rw [h0]; ring


end Round2UnifiedRoot

open SubstitutePricing.Unified

theorem solution (M : Model) (hM : M.Assumptions) (t : ℕ) (ht : 1 ≤ t)
    (x : Fin M.n → ℕ) :
    (∀ r : ℝ, M.objU (M.piU (t - 1)) x r =
      M.xiU (M.piU (t - 1)) x r + M.piU (t - 1) x) ∧
    (∃ r : ℝ, 0 ≤ r ∧
      IsMaxOn (M.xiU (M.piU (t - 1)) x) (Set.Ici 0) r ∧
      M.piU t x = M.xiU (M.piU (t - 1)) x r + M.piU (t - 1) x)  := by
  have hid (V : (Fin M.n → ℕ) → ℝ) (r : ℝ) :
      M.objU V x r = M.xiU V x r + V x := by
    unfold Model.objU
    rw [Round2UnifiedRoot.obj_eq]
    simp only [Model.xiU, Model.const, Finset.mul_sum, mul_assoc]
    exact add_comm _ _
  constructor
  · intro r
    exact hid _ r
  · cases t with
    | zero => exact (Nat.not_succ_le_zero 0 ht).elim
    | succ k =>
      change ∃ r : ℝ, 0 ≤ r ∧ IsMaxOn (M.xiU (M.piU k) x) (Set.Ici 0) r ∧
        M.piU (k + 1) x = M.xiU (M.piU k) x r + M.piU k x
      by_cases hx : (M.S x).Nonempty
      · have hp := proposition_1 M hM (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) x hx
        obtain ⟨m, hm, _⟩ := hp.1
        obtain ⟨hr, hmax, hval, _⟩ := hp.2.1 m hm
        refine ⟨M.deltaW (k + 1) x + m, hr, ?_, ?_⟩
        · intro y hy
          have hz := hmax hy
          change M.objU (M.piU k) x y ≤ M.objU (M.piU k) x (M.deltaW (k + 1) x + m) at hz
          rw [hid, hid] at hz
          exact le_of_add_le_add_right hz
        · simpa only [Nat.add_sub_cancel] using hval.trans (hid _ _)
      · have hs : M.S x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hx
        have hxi (r : ℝ) : M.xiU (M.piU k) x r = 0 := by simp [Model.xiU, hs]
        have hobj : M.objU (M.piU k) x = fun _ : ℝ => M.piU k x := by
          funext r
          rw [hid, hxi]
          simp
        refine ⟨0, le_rfl, ?_, ?_⟩
        · intro y hy
          change M.xiU (M.piU k) x y ≤ M.xiU (M.piU k) x 0
          rw [hxi, hxi]
        · change sSup ((M.objU (M.piU k) x) '' Set.Ici (0 : ℝ)) = _
          rw [hobj, (Set.nonempty_Ici).image_const, csSup_singleton, hxi]
          simp
