-- Prove2me | solution 1 for DynApproxIdx.Main.native_string_lce
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:54:17.806485+00:00
-- url     : https://prove2.me/submissions/f99d39d3-13eb-4d31-ad0a-8dbe29b1fbc2

import Definitions.hex_4e.hex_43.Def_DynApproxIdx_Main_NativeStringCalls
open DynApproxIdx.Main DynApproxIdx.Main.NativeStringCalls DynBrooks
open DynApproxIdx.Main.NativeLiteralSliceEqual (Round)
open DynApproxIdx.Main.ErrataDivergence (lcp)

private theorem bounded (xs ys : List ℕ) :
    lcp xs ys ≤ min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [lcp]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lcp]
    | cons y ys =>
      have := ih ys
      simp only [lcp,List.length_cons]
      split <;> omega

private theorem common_iff (xs ys : List ℕ) (n : ℕ) :
    n ≤ lcp xs ys ↔ n ≤ min xs.length ys.length ∧ xs.take n = ys.take n := by
  induction n generalizing xs ys with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp [lcp]
    | cons x xs =>
      cases ys with
      | nil => simp [lcp]
      | cons y ys =>
        by_cases e : x = y
        · subst y
          simp only [lcp, if_true, List.length_cons, List.take_succ_cons,
            List.cons.injEq, true_and, Nat.add_comm 1]
          rw [Nat.add_le_add_iff_right, ih,
            show min (xs.length+1) (ys.length+1) = min xs.length ys.length + 1 by omega,
            Nat.add_le_add_iff_right]
        · simp [lcp,e]

private theorem clip_drop (xs : List ℕ) (i : ℕ) :
    xs.drop (clip xs i) = xs.drop i := by
  unfold clip
  by_cases h : i ≤ xs.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega),List.drop_eq_nil_of_le (by omega),List.drop_eq_nil_of_le (by omega)]

private theorem layer_work (H : ℕ) (rs : List Round) (h : LowDepth H rs) :
    NativeLiteralSliceEqual.work rs ≤ (384*(H+1)+150)*rs.length + 12 := by
  induction rs with
  | nil => simp [NativeLiteralSliceEqual.work]
  | cons r rs ih =>
    obtain ⟨ha,hb⟩ := h r (by simp)
    have tail := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [NativeLiteralSliceEqual.work,List.length_cons,Nat.mul_add (384*(H+1)+150) rs.length 1,Nat.mul_one]
    omega

theorem solution : Common := by
  intro physical σ w q da db ta tb D H L name inv rs s Q corpus x dst ha ia hb ib
  intro a b l r fetch qlow qhigh daF dbF rsF limF count depth logarithm dirs inputs wide
  intro P η pc c start located matches'
  have al : clip a l + limit a b l r ≤ a.length := by unfold clip limit; omega
  have br : clip b r + limit a b l r ≤ b.length := by unfold clip limit; omega
  obtain ⟨i, hi, epc, value, rest⟩ := physical σ w q da db ta tb (clip a l) (clip b r)
    (limit a b l r) name inv a b rs s qlow qhigh daF dbF rsF limF al br dirs inputs wide P η pc c start located matches'
  have le := bounded (a.drop l) (b.drop r)
  rw [List.length_drop,List.length_drop] at le
  rw [clip_drop,clip_drop,limit,Nat.min_eq_right le] at value
  refine ⟨i, hi.trans ?_, epc, ?_, value, ?_, rest⟩
  · unfold NativePersistentLCE.work charge
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul _ logarithm
    have layers := layer_work H rs depth
    have size := Nat.mul_le_mul_left (384*(H+1)+150) count
    omega
  · simp only [StaticErrataOracleIndex.step,fetch,Config.assign,Function.update_self]
    change (run P η c i).mem 22 = BitVec.ofNat w (lcp (a.drop l) (b.drop r))
    rw [← value]
    simp
  · intro n
    rw [value,common_iff,List.length_drop,List.length_drop]
    rfl
