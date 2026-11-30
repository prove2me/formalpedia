-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.oracle_query_bit_length_le_elapsed_time
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T09:58:52.892052+00:00
-- url     : https://prove2.me/submissions/c0e07b4b-e4d5-44c4-ab8f-3f982ef709f2

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.ActualQueryClockLength
open QAdvFew.PoQOracle

theorem step_upper (M : OTM) (O : Oracle) (c : M.Cfg) (t : ℕ)
    (hq : c.qh ≤ (t : ℤ)) (hh : c.qhi ≤ (t : ℤ)) :
    (M.step O c).qh ≤ ((t+1 : ℕ) : ℤ) ∧
      (M.step O c).qhi ≤ ((t+1 : ℕ) : ℤ) := by
  unfold OTM.step
  split
  · try dsimp only
    omega
  · split
    · try dsimp only
      omega
    · try dsimp only
      have hm := (M.δ c.state (c.work c.wh) (c.query c.qh)).2.2.2.2.isLt
      omega

theorem run_upper (M : OTM) (O : Oracle) (x : Word) (t : ℕ) :
    (M.runCfg O x t).qh ≤ (t : ℤ) ∧ (M.runCfg O x t).qhi ≤ (t : ℤ) := by
  induction t with
  | zero => simp [OTM.runCfg,OTM.init]
  | succ t ih =>
    rw [OTM.runCfg,Function.iterate_succ_apply']
    exact step_upper M O _ t ih.1 ih.2

theorem takeWhile_length_le {α : Type} (f : α → Bool) (l : List α) :
    (l.takeWhile f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : f a <;> simp_all

theorem readBits_length {g : ℕ} (tape : ℤ → Fin (g+3)) (hi : ℤ) :
    (OTM.readBits tape hi).length ≤ (hi+1).toNat := by
  unfold OTM.readBits
  calc
    _ ≤ (((List.range (hi+1).toNat).map fun j => OTM.bitOf (tape j)).takeWhile (·.isSome)).length :=
      List.reduceOption_length_le _
    _ ≤ ((List.range (hi+1).toNat).map fun j => OTM.bitOf (tape j)).length := takeWhile_length_le _ _
    _ = (hi+1).toNat := by simp

theorem query_length (M : OTM) (O : Oracle) (x : Word) (t : ℕ) :
    (OTM.readBits (M.runCfg O x t).query (M.runCfg O x t).qhi).length ≤ t+1 := by
  have hu := (run_upper M O x t).2
  exact (readBits_length _ _).trans (by omega)

theorem query_length_before_clock (M : OTM) (O : Oracle) (x : Word)
    (p : Polynomial ℕ) (t : ℕ) (ht : t < p.eval x.length) :
    (OTM.readBits (M.runCfg O x t).query (M.runCfg O x t).qhi).length ≤ p.eval x.length :=
  (query_length M O x t).trans (by omega)

end StudentTeacher976.Adaptivity.ActualQueryClockLength
end

section
set_option autoImplicit false
namespace QAdvFew.PoQOracle.OTM

private theorem bitOf_zero (g : ℕ) : bitOf (0 : Fin (g + 3)) = none := by
  simp (disch := omega) [bitOf, Fin.ext_iff, Nat.mod_eq_of_lt]

private theorem readBits_nat {g : ℕ} (tape : ℤ → Fin (g + 3)) (hi : ℤ) :
    readBits tape hi = (((List.range (hi + 1).toNat).map
      (fun j : ℕ => bitOf (tape (j : ℤ)))).takeWhile (·.isSome)).reduceOption := by
  unfold readBits
  change ((List.map (fun j : ℤ => bitOf (tape j))
      ((List.range (hi + 1).toNat).flatMap (fun j : ℕ => [(j : ℤ)]))).takeWhile
      (·.isSome)).reduceOption = _
  rw [← List.map_eq_flatMap, List.map_map]
  rfl

private theorem takeWhile_none (A B : List (Option Bool)) :
    (A ++ none :: B).takeWhile (·.isSome) = A.takeWhile (·.isSome) := by
  induction A with
  | nil => rfl
  | cons a A ih => cases a <;> simp [List.takeWhile, ih]

private theorem readBits_more {g : ℕ} (tape : ℤ → Fin (g + 3)) (n extra : ℕ)
    (hblank : tape (n : ℤ) = 0) :
    ((((List.range (n + extra)).map (fun j : ℕ => bitOf (tape (j : ℤ)))).takeWhile (·.isSome)).reduceOption) =
      ((((List.range n).map (fun j : ℕ => bitOf (tape (j : ℤ)))).takeWhile (·.isSome)).reduceOption) := by
  rw [List.range_add, List.map_append, List.map_map]
  cases extra with
  | zero => simp
  | succ e =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, Function.comp_apply, Nat.add_zero, hblank, bitOf_zero, takeWhile_none]

 theorem readBits_of_le {g : ℕ} (tape : ℤ → Fin (g + 3)) (lo hi : ℤ)
    (hlo : 0 ≤ lo) (hle : lo ≤ hi) (hblank : tape (lo + 1) = 0) :
    readBits tape hi = readBits tape lo := by
  rw [readBits_nat, readBits_nat]
  have hn : (lo + 1).toNat ≤ (hi + 1).toNat := by omega
  have heq : (hi + 1).toNat = (lo + 1).toNat + ((hi + 1).toNat - (lo + 1).toNat) := by omega
  rw [heq]
  apply readBits_more
  simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ lo + 1), Int.natCast_natAbs] using hblank

structure TapeValid {g : ℕ} (tape : ℤ → Fin (g + 3)) (head lo hi : ℤ) : Prop where
  lo_head : lo ≤ head
  head_hi : head ≤ hi
  lo_zero : lo ≤ 0
  zero_hi : 0 ≤ hi
  outside : ∀ i, i < lo ∨ hi < i → tape i = 0

 theorem TapeValid.update_move {g : ℕ} {tape : ℤ → Fin (g + 3)} {head lo hi : ℤ}
    (h : TapeValid tape head lo hi) (a : Fin (g + 3)) (newhead : ℤ) :
    TapeValid (Function.update tape head a) newhead (min lo newhead) (max hi newhead) := by
  constructor
  · exact min_le_right _ _
  · exact le_max_right _ _
  · exact le_trans (min_le_left _ _) h.lo_zero
  · exact le_trans h.zero_hi (le_max_left _ _)
  · intro i hiout
    have hiold : i < lo ∨ hi < i := by rcases hiout with hl | hr <;> omega
    have hne : i ≠ head := by rcases hiold with hl | hr <;> have := h.lo_head <;> have := h.head_hi <;> omega
    rw [Function.update_of_ne hne]
    exact h.outside i hiold

structure Valid (M : OTM) (c : M.Cfg) : Prop where
  work : TapeValid c.work c.wh c.wlo c.whi
  query : TapeValid c.query c.qh c.qlo c.qhi

 theorem valid_init (M : OTM) (x : List Bool) : Valid M (M.init x) := by
  constructor
  · constructor
    · rfl
    · dsimp [init]; omega
    · rfl
    · dsimp [init]; omega
    · intro i hi
      simp only [init] at *
      rw [if_neg (by rcases hi with h | h <;> omega)]
  · constructor
    · rfl
    · rfl
    · rfl
    · rfl
    · intro i hi; rfl

 theorem valid_step (M : OTM) (O : Oracle) (c : M.Cfg) (h : Valid M c) : Valid M (M.step O c) := by
  unfold step
  split
  · exact h
  · split
    · exact ⟨h.work, h.query⟩
    · constructor
      · exact h.work.update_move _ _
      · exact h.query.update_move _ _

 theorem valid_runCfg (M : OTM) (O : Oracle) (x : List Bool) (t : ℕ) : Valid M (M.runCfg O x t) := by
  induction t with
  | zero => exact valid_init M x
  | succ t ih =>
    rw [runCfg, Function.iterate_succ_apply']
    change Valid M (M.step O (M.runCfg O x t))
    exact valid_step M O _ ih

structure CoreEq (M : OTM) (c d : M.Cfg) : Prop where
  state : c.state = d.state
  work : c.work = d.work
  wh : c.wh = d.wh
  query : c.query = d.query
  qh : c.qh = d.qh

 theorem TapeValid.readBits_eq {g : ℕ} {tape : ℤ → Fin (g + 3)} {h h' l l' u u' : ℤ}
    (ht : TapeValid tape h l u) (ht' : TapeValid tape h' l' u') :
    readBits tape u = readBits tape u' := by
  rcases le_total u u' with hle | hle
  · exact (readBits_of_le tape u u' ht.zero_hi hle (ht.outside _ (by omega))).symm
  · exact readBits_of_le tape u' u ht'.zero_hi hle (ht'.outside _ (by omega))

 theorem coreEq_step (M : OTM) (O : Oracle) (c d : M.Cfg)
    (hc : Valid M c) (hd : Valid M d) (h : CoreEq M c d) :
    CoreEq M (M.step O c) (M.step O d) := by
  have hread : readBits c.query c.qhi = readBits d.query d.qhi := by
    have hq := hc.query
    rw [h.query] at hq
    rw [h.query]
    exact hq.readBits_eq hd.query
  unfold step
  simp only [h.state, h.work, h.wh, h.qh]
  rw [hread]
  simp only [h.query]
  split
  · exact h
  · split <;> constructor <;> rfl

 theorem valid_iterate (M : OTM) (O : Oracle) (c : M.Cfg) (t : ℕ) (hc : Valid M c) :
    Valid M ((M.step O)^[t] c) := by
  induction t with
  | zero => exact hc
  | succ t ih => rw [Function.iterate_succ_apply']; exact valid_step M O _ ih

 theorem coreEq_iterate (M : OTM) (O : Oracle) (c d : M.Cfg) (t : ℕ)
    (hc : Valid M c) (hd : Valid M d) (h : CoreEq M c d) :
    CoreEq M ((M.step O)^[t] c) ((M.step O)^[t] d) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact coreEq_step M O _ _ (valid_iterate M O c t hc) (valid_iterate M O d t hd) ih

 theorem coreEq_readBits_work (M : OTM) (c d : M.Cfg)
    (hc : Valid M c) (hd : Valid M d) (h : CoreEq M c d) :
    readBits c.work c.whi = readBits d.work d.whi := by
  have hw := hc.work
  rw [h.work] at hw ⊢
  exact hw.readBits_eq hd.work

 theorem result_of_coreEq (M : OTM) (O : Oracle) (x y : List Bool) (s t : ℕ)
    (h : CoreEq M (M.runCfg O x s) (M.runCfg O y t)) : M.result O x s = M.result O y t := by
  unfold result
  dsimp only
  rw [h.state]

 theorem output_of_coreEq (M : OTM) (O : Oracle) (x y : List Bool) (s t : ℕ)
    (h : CoreEq M (M.runCfg O x s) (M.runCfg O y t)) : M.output O x s = M.output O y t :=
  coreEq_readBits_work M _ _ (valid_runCfg M O x s) (valid_runCfg M O y t) h

end QAdvFew.PoQOracle.OTM
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SharpQueryTapeBound
open QAdvFew.PoQOracle

/-- Each ordinary step can write only at a head position already reached. -/
theorem blank_after_time (M : OTM) (O : Oracle) (x : Word) (t : ℕ)
    (j : ℤ) (hj : (t : ℤ) ≤ j) : (M.runCfg O x t).query j=0 := by
  induction t generalizing j with
  | zero => simp [OTM.runCfg,OTM.init]
  | succ t ih =>
    rw [OTM.runCfg,Function.iterate_succ_apply']
    change (M.step O (M.runCfg O x t)).query j=0
    unfold OTM.step
    split
    · exact ih j (by omega)
    · split
      · exact ih j (by omega)
      · have hq := (ActualQueryClockLength.run_upper M O x t).1
        have hne : j≠(M.runCfg O x t).qh := by omega
        dsimp only
        rw [Function.update_of_ne hne]
        exact ih j (by omega)

/-- The query tape starts empty; its bit prefix has at most one bit per
elapsed transition, independently of the original work-tape input length. -/
theorem length_le_time (M : OTM) (O : Oracle) (x : Word) (t : ℕ) :
    (OTM.readBits (M.runCfg O x t).query (M.runCfg O x t).qhi).length ≤ t := by
  cases t with
  | zero =>
    simp (disch := omega) [OTM.runCfg,OTM.init,OTM.readBits,OTM.bitOf,
      Fin.ext_iff,Nat.mod_eq_of_lt,List.takeWhile]
  | succ s =>
    let c := M.runCfg O x (s+1)
    change (OTM.readBits c.query c.qhi).length ≤ s+1
    by_cases h : (s : ℤ) ≤ c.qhi
    · have hb : c.query ((s : ℤ)+1)=0 :=
        blank_after_time M O x (s+1) _ (by omega)
      rw [OTM.readBits_of_le c.query s c.qhi (by omega) h hb]
      exact (ActualQueryClockLength.readBits_length _ _).trans (by omega)
    · exact (ActualQueryClockLength.readBits_length _ _).trans (by omega)

end StudentTeacher976.Adaptivity.SharpQueryTapeBound
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (M : OTM) (O : Oracle) (x : Word) (t : ℕ) :
    (OTM.readBits (M.runCfg O x t).query (M.runCfg O x t).qhi).length ≤ t := SharpQueryTapeBound.length_le_time M O x t
end
