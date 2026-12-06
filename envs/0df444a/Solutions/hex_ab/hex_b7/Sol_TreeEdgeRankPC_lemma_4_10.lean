-- Prove2me | solution 1 for TreeEdgeRankPC.lemma_4_10
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T22:15:05.195619+00:00
-- url     : https://prove2.me/submissions/b3fcf162-bdc1-4222-84df-47f5329a30ac

import Mathlib
import Definitions.hex_5e.hex_6d.Def_TreeEdgeRankPC_GreedyAllocation
import Definitions.hex_da.hex_ec.Def_TreeEdgeRankPC_Gadgets

namespace TreeEdgeRankPC

namespace AndGate



/-- A clock with exactly one residual in `[2^e, 2^(e+1))`, at the head: subtract. -/
theorem step_sub (e a : ℕ) (P : Multiset ℕ) (ha1 : 2 ^ e ≤ a) (ha2 : a < 2 ^ (e + 1))
    (hP : ∀ x ∈ P, 0 < x ∧ x < 2 ^ e) :
    greedyStep e (a ::ₘ P) = some (if a = 2 ^ e then P else (a - 2 ^ e) ::ₘ P) := by
  have hc1 : (a ::ₘ P).countP (2 ^ (e + 1) ≤ ·) = 0 :=
    Multiset.countP_eq_zero.2 fun x hx => by
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · omega
      · have := hP x hx; rw [pow_succ]; omega
  have hc2 : (a ::ₘ P).countP (2 ^ e ≤ ·) = 1 := by
    rw [Multiset.countP_cons, if_pos ha1,
      Multiset.countP_eq_zero.2 fun x hx => by have := hP x hx; omega]
  unfold greedyStep
  rw [if_neg (by omega), if_pos hc2, Multiset.map_cons, if_pos ha1]
  have hmap : P.map (fun r => if 2 ^ e ≤ r then r - 2 ^ e else r) = P := by
    conv_rhs => rw [← Multiset.map_id P]
    apply Multiset.map_congr rfl
    intro x hx
    rw [if_neg (by have := hP x hx; omega)]
    rfl
  rw [hmap]
  have hfP : P.filter (0 < ·) = P := Multiset.filter_eq_self.2 fun x hx => (hP x hx).1
  congr 1
  by_cases h : a = 2 ^ e
  · rw [if_pos h, Multiset.filter_cons_of_neg _ (by omega), hfP]
  · rw [if_neg h, Multiset.filter_cons_of_pos _ (by omega), hfP]

/-- A clock with no residual `≥ 2^e`, and a strict maximum at the head: cover it. -/
theorem step_cov (e a : ℕ) (P : Multiset ℕ) (ha : a < 2 ^ e)
    (hP : ∀ x ∈ P, 0 < x ∧ x < a) : greedyStep e (a ::ₘ P) = some P := by
  have hc : ∀ f : ℕ, 2 ^ e ≤ f → (a ::ₘ P).countP (f ≤ ·) = 0 := fun f hf =>
    Multiset.countP_eq_zero.2 fun x hx => by
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · omega
      · have := hP x hx; omega
  have hsup : (a ::ₘ P).sup = a := by
    rw [Multiset.sup_cons]
    apply sup_eq_left.2
    exact Multiset.sup_le.2 fun x hx => (hP x hx).2.le
  unfold greedyStep
  rw [hc _ (by rw [pow_succ]; omega), hc _ le_rfl, if_neg (by omega), if_neg (by omega), hsup,
    Multiset.erase_cons_head]

theorem sub' (e a : ℕ) (M : Multiset ℕ) (hm : a ∈ M) (ha1 : 2 ^ e ≤ a) (ha2 : a < 2 ^ (e + 1))
    (hP : ∀ x ∈ M.erase a, 0 < x ∧ x < 2 ^ e) :
    greedyStep e M = some (if a = 2 ^ e then M.erase a else (a - 2 ^ e) ::ₘ M.erase a) := by
  conv_lhs => rw [← Multiset.cons_erase hm]
  exact step_sub e a _ ha1 ha2 hP

theorem cov' (e a : ℕ) (M : Multiset ℕ) (hm : a ∈ M) (ha : a < 2 ^ e)
    (hP : ∀ x ∈ M.erase a, 0 < x ∧ x < a) : greedyStep e M = some (M.erase a) := by
  conv_lhs => rw [← Multiset.cons_erase hm]
  exact step_cov e a _ ha hP

theorem pw (e j : ℕ) (he : 13 ≤ e) (hj : j ≤ 13) : 2 ^ (e - j) = 2 ^ (13 - j) * 2 ^ (e - 13) := by
  rw [← pow_add]; congr 1; omega

theorem run3 (e : ℕ) (he : 2 ≤ e) (M : Multiset ℕ) :
    runClocks e (e - 2) M = (greedyStep e M).bind fun M1 =>
      (greedyStep (e - 1) M1).bind fun M2 => greedyStep (e - 2) M2 := by
  have h3 : e + 1 - (e - 2) = 3 := by omega
  unfold runClocks
  rw [h3]
  simp only [runClocksN]
  congr 1; funext M1; congr 1; funext M2
  rw [show e - (1 + 1) = e - 2 by omega]
  cases greedyStep (e - 2) M2 <;> rfl

end AndGate

open AndGate in
set_option maxHeartbeats 1000000 in
theorem lemma_4_10 (e : ℕ) (he : 13 ≤ e) (x y : Bool)
    (R : Multiset ℕ) (hR : ∀ r ∈ R, 0 < r ∧ r < 2 ^ (e - 3) + 2 ^ (e - 4)) :
    runClocks e (e - 2) ((msgL e x : Multiset ℕ) + (msgR e y : Multiset ℕ) + R) =
      some (R + (if x && y then (sigH (e - 3) : Multiset ℕ) else (sigL (e - 3) : Multiset ℕ))) := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ (e - 13) := ⟨_, rfl⟩
  have tpos : 0 < t := by rw [ht]; positivity
  have p0 : 2 ^ e = 8192 * t := by
    have := pw e 0 he (by omega); rw [Nat.sub_zero] at this; rw [this, ← ht]; norm_num
  have p1 : 2 ^ (e - 1) = 4096 * t := by rw [pw e 1 he (by omega), ← ht]; norm_num
  have p2 : 2 ^ (e - 2) = 2048 * t := by rw [pw e 2 he (by omega), ← ht]; norm_num
  have p3 : 2 ^ (e - 3) = 1024 * t := by rw [pw e 3 he (by omega), ← ht]; norm_num
  have p4 : 2 ^ (e - 4) = 512 * t := by rw [pw e 4 he (by omega), ← ht]; norm_num
  have p12 : 2 ^ (e - 12) = 2 * t := by rw [pw e 12 he (by omega), ← ht]; norm_num
  have q0 : 2 ^ (e + 1) = 16384 * t := by rw [pow_succ, p0]; ring
  have q1 : 2 ^ (e - 1 + 1) = 8192 * t := by rw [show e - 1 + 1 = e by omega, p0]
  have q2 : 2 ^ (e - 2 + 1) = 4096 * t := by rw [show e - 2 + 1 = e - 1 by omega, p1]
  have s9 : e - 3 - 9 = e - 12 := by omega
  have s10 : e - 3 - 10 = e - 13 := by omega
  rw [run3 e (by omega)]
  cases x <;> cases y <;>
    simp only [msgL, msgR, sigL, sigH, if_true, Bool.false_eq_true, if_false, Bool.and_self,
      Bool.and_false, Bool.false_and, ← Multiset.cons_coe, Multiset.coe_nil, Multiset.cons_add,
      Multiset.zero_add, s9, s10, ← ht]
  · -- x = 0, y = 0
    rw [cov' e (2 ^ (e - 1) + 2 ^ (e - 12) + t + 1) _ ?_ (by omega) ?_, Option.bind_some]; (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])
    rw [cov' (e - 1) (2 ^ (e - 2) + 2 ^ (e - 12) + t) _ ?_ (by omega) ?_, Option.bind_some]; (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])
    rw [cov' (e - 2) (2 ^ (e - 3) + 2 ^ (e - 4)) _ ?_ (by omega) ?_]; (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])
    rw [Multiset.add_cons, Multiset.add_cons, add_zero]
    all_goals (first | rfl | (simp; done) | ((try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); simp only [Multiset.forall_mem_cons]; (repeat' apply And.intro); all_goals (first | omega | (intro x hx; have := hR x hx; omega))))
  · -- x = 0, y = 1
    rw [cov' e (2 ^ (e - 1) + 2 ^ (e - 3)) _ ?_ (by omega) ?_, Option.bind_some]; (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])
    rw [cov' (e - 1) (2 ^ (e - 2)) _ ?_ (by omega) ?_, Option.bind_some]; (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])
    rw [cov' (e - 2) (2 ^ (e - 3) + 2 ^ (e - 4)) _ ?_ (by omega) ?_]; (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])
    rw [Multiset.add_cons, Multiset.add_cons, add_zero]
    all_goals (first | rfl | (simp; done) | ((try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); simp only [Multiset.forall_mem_cons]; (repeat' apply And.intro); all_goals (first | omega | (intro x hx; have := hR x hx; omega))))
  · -- x = 1, y = 0
    rw [sub' e (2 ^ e) _ ?_ le_rfl (by omega) ?_, if_pos rfl, Option.bind_some]; (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])
    rw [sub' (e - 1) (2 ^ (e - 1) + 2 ^ (e - 12) + t + 1) _ ?_ (by omega) (by omega) ?_,
      if_neg (by omega), Option.bind_some]; (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])
    rw [sub' (e - 2) (2 ^ (e - 2) + 2 ^ (e - 12) + t) _ ?_ (by omega) (by omega) ?_,
      if_neg (by omega)]; (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])
    rw [Multiset.add_cons, Multiset.add_cons, add_zero, Multiset.cons_swap (2 ^ (e - 12) + t + 1)]
    · congr 3 <;> omega
    all_goals (first | rfl | (simp; done) | ((try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); simp only [Multiset.forall_mem_cons]; (repeat' apply And.intro); all_goals (first | omega | (intro x hx; have := hR x hx; omega))))
  · -- x = 1, y = 1
    rw [sub' e (2 ^ e) _ ?_ le_rfl (by omega) ?_, if_pos rfl, Option.bind_some]; (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])
    rw [sub' (e - 1) (2 ^ (e - 1) + 2 ^ (e - 3)) _ ?_ (by omega) (by omega) ?_,
      if_neg (by omega), Option.bind_some]; (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])
    rw [sub' (e - 2) (2 ^ (e - 2)) _ ?_ (by omega) (by omega) ?_, if_pos rfl]; (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])
    rw [Multiset.add_cons, add_zero]
    · congr 2; omega
    all_goals (first | rfl | (simp; done) | ((try (simp (disch := omega) only [Multiset.erase_cons_head, Multiset.erase_cons_tail])); simp only [Multiset.forall_mem_cons]; (repeat' apply And.intro); all_goals (first | omega | (intro x hx; have := hR x hx; omega))))

end TreeEdgeRankPC

open TreeEdgeRankPC in
theorem solution (e : ℕ) (he : 13 ≤ e) (x y : Bool)
    (R : Multiset ℕ) (hR : ∀ r ∈ R, 0 < r ∧ r < 2 ^ (e - 3) + 2 ^ (e - 4)) :
    runClocks e (e - 2) ((msgL e x : Multiset ℕ) + (msgR e y : Multiset ℕ) + R) =
      some (R + (if x && y then (sigH (e - 3) : Multiset ℕ) else (sigL (e - 3) : Multiset ℕ))) :=
  TreeEdgeRankPC.lemma_4_10 e he x y R hR
