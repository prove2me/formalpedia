-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.oracle_run_head_and_space_envelope
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T10:10:09.55184+00:00
-- url     : https://prove2.me/submissions/3112c141-8a2d-465d-957b-102262a249ce

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity

set_option autoImplicit false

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
namespace StudentTeacher976.Adaptivity.OracleRunSpaceEnvelope
open QAdvFew.PoQOracle

private def Bounds (M : OTM) (n t : ℕ) (c : M.Cfg) : Prop :=
  -(t : ℤ) ≤ c.wh ∧ c.wh ≤ (n : ℤ)+t ∧
  -(t : ℤ) ≤ c.wlo ∧ c.whi ≤ (n : ℤ)+t ∧
  -(t : ℤ) ≤ c.qh ∧ c.qh ≤ (t : ℤ) ∧
  -(t : ℤ) ≤ c.qlo ∧ c.qhi ≤ (t : ℤ)

private theorem step_bounds (M : OTM) (O : Oracle) (n t : ℕ) (c : M.Cfg)
    (h : Bounds M n t c) : Bounds M n (t+1) (M.step O c) := by
  rcases h with ⟨hwL,hwU,hlL,huU,hqL,hqU,hqlL,hquU⟩
  unfold Bounds OTM.step
  split
  · repeat' constructor <;> omega
  · split
    · dsimp only
      repeat' constructor <;> omega
    · have hw := (M.δ c.state (c.work c.wh) (c.query c.qh)).2.2.1.isLt
      have hq := (M.δ c.state (c.work c.wh) (c.query c.qh)).2.2.2.2.isLt
      dsimp only
      refine ⟨by omega,by omega,?_,?_,by omega,by omega,?_,?_⟩
      · exact le_min (by omega) (by omega)
      · exact max_le (by omega) (by omega)
      · exact le_min (by omega) (by omega)
      · exact max_le (by omega) (by omega)

private theorem run_bounds (M : OTM) (O : Oracle) (x : Word) (t : ℕ) :
    Bounds M x.length t (M.runCfg O x t) := by
  induction t with
  | zero => simp [Bounds,OTM.runCfg,OTM.init]
  | succ t ih =>
    rw [OTM.runCfg,Function.iterate_succ_apply']
    exact step_bounds M O x.length t _ ih

private def span {M : OTM} (c : M.Cfg) : ℕ :=
  (c.whi-c.wlo+1).toNat+(c.qhi-c.qlo+1).toNat

private theorem interval_step (lo hi head next : ℤ)
    (hlo : lo ≤ head) (hhi : head ≤ hi) (hnL : head-1 ≤ next) (hnU : next ≤ head+1) :
    (max hi next-min lo next+1).toNat ≤ (hi-lo+1).toNat+1 := by
  by_cases hl : next ≤ lo
  · rw [min_eq_right hl,max_eq_left (hl.trans (hlo.trans hhi))]
    omega
  · rw [min_eq_left (by omega : lo ≤ next)]
    by_cases hu : next ≤ hi
    · rw [max_eq_left hu]
      omega
    · rw [max_eq_right (by omega : hi ≤ next)]
      omega

private theorem step_span (M : OTM) (O : Oracle) (c : M.Cfg) (h : OTM.Valid M c) :
    span (M.step O c) ≤ span c+2 := by
  unfold span OTM.step
  split
  · omega
  · split
    · dsimp only
      omega
    · have hw := (M.δ c.state (c.work c.wh) (c.query c.qh)).2.2.1.isLt
      have hq := (M.δ c.state (c.work c.wh) (c.query c.qh)).2.2.2.2.isLt
      have hW := interval_step c.wlo c.whi c.wh
        (c.wh+((M.δ c.state (c.work c.wh) (c.query c.qh)).2.2.1.val : ℤ)-1)
        h.work.lo_head h.work.head_hi (by omega) (by omega)
      have hQ := interval_step c.qlo c.qhi c.qh
        (c.qh+((M.δ c.state (c.work c.wh) (c.query c.qh)).2.2.2.2.val : ℤ)-1)
        h.query.lo_head h.query.head_hi (by omega) (by omega)
      dsimp only
      omega

private theorem run_space (M : OTM) (O : Oracle) (x : Word) (t : ℕ) :
    span (M.runCfg O x t) ≤ x.length+2*t+2 := by
  induction t with
  | zero =>
    simp only [OTM.runCfg,Function.iterate_zero_apply,OTM.init,span]
    omega
  | succ t ih =>
    have hs := step_span M O (M.runCfg O x t) (OTM.valid_runCfg M O x t)
    rw [OTM.runCfg,Function.iterate_succ_apply']
    change span (M.step O (M.runCfg O x t)) ≤ x.length+2*(t+1)+2
    omega

/-- Both heads and visited intervals satisfy their time envelopes. Each step
can add at most one visited cell on each tape, including the query tape. -/
theorem envelope (M : OTM) (O : Oracle) (x : Word) (t : ℕ) :
    let c := M.runCfg O x t;
    -(t : ℤ) ≤ c.wh ∧ c.wh ≤ (x.length : ℤ)+t ∧
    -(t : ℤ) ≤ c.wlo ∧ c.whi ≤ (x.length : ℤ)+t ∧
    -(t : ℤ) ≤ c.qh ∧ c.qh ≤ (t : ℤ) ∧
    -(t : ℤ) ≤ c.qlo ∧ c.qhi ≤ (t : ℤ) ∧
    M.space O x t ≤ x.length+2*t+2 := by
  rcases run_bounds M O x t with ⟨hwL,hwU,hlL,huU,hqL,hqU,hqlL,hquU⟩
  exact ⟨hwL,hwU,hlL,huU,hqL,hqU,hqlL,hquU,run_space M O x t⟩

end StudentTeacher976.Adaptivity.OracleRunSpaceEnvelope
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (M : OTM) (O : Oracle) (x : Word) (t : ℕ) :
    let c := M.runCfg O x t;
    -(t : ℤ) ≤ c.wh ∧ c.wh ≤ (x.length : ℤ)+t ∧
    -(t : ℤ) ≤ c.wlo ∧ c.whi ≤ (x.length : ℤ)+t ∧
    -(t : ℤ) ≤ c.qh ∧ c.qh ≤ (t : ℤ) ∧
    -(t : ℤ) ≤ c.qlo ∧ c.qhi ≤ (t : ℤ) ∧
    M.space O x t ≤ x.length+2*t+2 := OracleRunSpaceEnvelope.envelope M O x t
end
