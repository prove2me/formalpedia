-- Prove2me | solution 1 for TestableSanitization.Robust.isolation_terminal_program
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:10:24.557061+00:00
-- url     : https://prove2.me/submissions/10ec6ecb-af68-434d-b7f5-6cd88ccb012a

import Mathlib
import Definitions.hex_80.hex_03.Def_TestableSanitization_Robust_Sanitizer
import Definitions.hex_79.hex_33.Def_TestableSanitization_Robust_Params
open TestableSanitization.Robust
namespace IsolationRAM
noncomputable section
variable {d : ℕ} (f : Pt d → ℝ) (ω : Streams d)
def pos (s : State) (pc : ℕ) : State :=
  {s with cfg := {s.cfg with pc := pc}, status := .running}
def tick (s : State) (i : Instr) : State :=
  step [i] d f ω (pos s 0)
def exec (p : Program) (s : State) : State := p.foldl (tick f ω) s
theorem cat (p q : Program) (s : State) :
    exec f ω (p ++ q) s = exec f ω q (exec f ω p s) := List.foldl_append
def valid : Instr → Prop
  | .core (.const _ c) => ∃ q : ℚ, c = (q:ℝ)
  | .core (.jle ..) | .core (.pjle ..) | .core .accept | .core .reject => False
  | .accept | .reject | .ret _ => False
  | _ => True
def ok (p : Program) := ∀ i ∈ p, valid i
theorem join {p q : Program} (hp : ok p) (hq : ok q) : ok (p++q) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (hp i) (hq i)
theorem admiss {p : Program} (hp : ok p) : Admissible p := by
  intro i hi
  specialize hp i hi
  cases i with
  | core c => cases c <;> simp_all [valid]
  | _ => simp
theorem single (P : Program) (s : State) (pc : ℕ) (i : Instr)
    (h : P[pc]? = some i) (hi : valid i) :
    step P d f ω (pos s pc) = pos (tick f ω s i) (pc+1) := by
  have hh : (P.map Instr.coreOf)[pc]? = some i.coreOf := by simp [h]
  cases i with
  | core c =>
    cases c <;> try contradiction
    all_goals simp [tick,pos,step,h,SmaleNinth.RAMStep,hh,Instr.coreOf]
  | _ => first | contradiction | simp [tick,pos,step,h,State.next]
theorem runs (pre p post : Program) (s : State) (hp : ok p) :
    run (pre ++ p ++ post) d f ω (pos s pre.length) p.length =
      pos (exec f ω p s) (pre ++ p).length := by
  induction p generalizing pre s with
  | nil => simp [run,exec]
  | cons i p ih =>
    have h := single f ω (pre ++ (i::p) ++ post) s pre.length i
      (by simp [List.append_assoc]) (hp i (by simp))
    rw [List.length_cons,run,Function.iterate_succ_apply,h]
    simpa [run,exec,List.append_assoc] using ih (pre++[i]) (tick f ω s i)
      (fun j hj => hp j (by simp [hj]))
def vec (n : ℕ) (x : Pt d) (a : ℤ) (s : State) : Prop :=
  ∀ i : Fin d, i.val < n → s.cfg.mem (a+i.val) = x i
def keep (m : ℤ → ℝ) (s : State) := ∀ a : ℤ, a < 6 → s.cfg.mem a = m a
theorem rd (s : State) (x : Pt d) (a : ℤ) (h : vec d x a s) :
    readVec d s.cfg.mem a = x := by
  ext i
  exact h i i.isLt
theorem wr (m : ℤ → ℝ) (x : Pt d) (a : ℤ) (i : Fin d) :
    writeVec m a x (a + i.val) = x i := by
  rw [writeVec,dif_pos (by omega)]
  apply congrArg (fun j : Fin d => x j)
  apply Fin.ext
  simp
theorem before (m : ℤ → ℝ) (a b : ℤ) (x : Pt d) (h : b < a) :
    writeVec m a x b = m b := by rw [writeVec,dif_neg (by omega)]
def block (d j : ℕ) : Program :=
  [.core (.pset 2 (6+j)),.core (.pset 3 (6+d+j)),.core (.load 4 2),.core (.load 5 3),
   .core (.mul 5 0 5),.core (.add 5 4 5),.core (.store 3 5)]
def fill (d : ℕ) : ℕ → Program
  | 0 => []
  | j+1 => fill d j ++ block d j
theorem fill_ok (d n : ℕ) : ok (fill d n) := by
  induction n with
  | zero => simp [ok,fill]
  | succ j ih =>
    rw [fill]
    exact join ih (by simp [ok,block,valid])
theorem filling (s : State) (x z : Pt d) (L : ℝ)
    (hL : s.cfg.regs 0 = L) (hx : vec d x 6 s) (hz : vec d z (6+d) s)
    (n : ℕ) (hn : n ≤ d) :
    let u := exec f ω (fill d n) s
    vec n (x+L • z) (6+d) u ∧
    (∀ a : ℤ, a < 6+d ∨ 6+d+n ≤ a → u.cfg.mem a = s.cfg.mem a) ∧
    (∀ i : ℕ, i < 4 → u.cfg.regs i = s.cfg.regs i) ∧
    (∀ i : ℕ, i < 2 → u.cfg.ptrs i = s.cfg.ptrs i) ∧
    u.samples = s.samples ∧ u.balls = s.balls ∧ u.unifs = s.unifs ∧
    u.queries = s.queries ∧ u.work = s.work + 7*n := by
  induction n with
  | zero =>
    simp [fill,exec,vec]
  | succ n ih =>
    obtain ⟨hv,hm,hr,hp,hs,hb,hu,hq,hw⟩ := ih (by omega)
    rw [fill,cat]
    generalize exec f ω (fill d n) s = v at *
    let j : Fin d := ⟨n,by omega⟩
    have h1 : v.cfg.mem (6+n) = x j := (hm _ (by omega)).trans (hx j j.isLt)
    have h2 : v.cfg.mem (6+d+n) = z j := (hm _ (by omega)).trans (hz j j.isLt)
    simp [block,exec,tick,step,pos,SmaleNinth.RAMStep,Instr.coreOf,Function.update_apply,
      h1,h2,hr 0 (by decide),hL,hs,hb,hu,hq,hw]
    refine ⟨?_,?_,?_,?_,by omega⟩
    · intro i hi
      by_cases he : i.val = n
      · have hij : i = j := Fin.ext he
        subst i
        simp [j]
      · simp only [Function.update_apply]
        rw [if_neg (by omega)]
        exact hv i (by omega)
    · intro a ha
      rw [if_neg (by omega)]
      exact hm a (by omega)
    · intro i hi
      rw [if_neg (by omega),if_neg (by omega)]
      exact hr i hi
    · intro i hi
      rw [if_neg (by omega),if_neg (by omega)]
      exact hp i (by omega)
def trial (d : ℕ) : Program :=
  [.ball 1] ++ fill d d ++
  [.query 4 1,.core (.sub 4 4 2),.core (.div 4 4 4),.core (.add 3 3 4)]
def trials (d : ℕ) : ℕ → Program
  | 0 => []
  | n+1 => trials d n ++ trial d
theorem trials_ok (d n : ℕ) : ok (trials d n) := by
  induction n with
  | zero => simp [ok,trials]
  | succ j ih =>
    rw [trials,trial]
    exact join ih (join (join (by simp [ok,valid]) (fill_ok _ _)) (by simp [ok,valid]))

structure Inv (s : State) (x : Pt d) (L a : ℝ) (m : ℤ → ℝ) : Prop where
  scale : s.cfg.regs 0 = L
  count : s.cfg.regs 1 = a
  label : s.cfg.regs 2 = f x
  ptr : s.cfg.ptrs 1 = 6+d
  sample : vec d x 6 s
  input : keep m s

def bit (x : Pt d) (L : ℝ) (j : ℕ) : ℝ :=
  if f (x+L • ω.2.2 j) = f x then 0 else 1

theorem one_trial (s : State) (x : Pt d) (L a : ℝ) (m : ℤ → ℝ) (h : Inv f s x L a m) :
    let u := exec f ω (trial d) s
    Inv f u x L a m ∧ u.cfg.regs 3 = s.cfg.regs 3 + bit f ω x L s.balls ∧
    u.samples = s.samples ∧ u.balls = s.balls+1 ∧ u.unifs = s.unifs ∧
    u.queries = s.queries+1 ∧ u.work = s.work + (9*d+3) := by
  let v := exec f ω [.ball 1] s
  have vm : v.cfg.mem = writeVec s.cfg.mem (6+d) (ω.2.2 s.balls) := by
    simp [v,exec,tick,step,pos,h.ptr]
  have vx : vec d x 6 v := by
    intro i hi
    rw [vm,before _ _ _ _ (by omega)]
    exact h.sample i hi
  have vz : vec d (ω.2.2 s.balls) (6+d) v := by
    intro i _
    rw [vm,wr]
  have vl : v.cfg.regs 0 = L := h.scale
  obtain ⟨hv,hm,hr,hp,hs,hb,hu,hq,hw⟩ :=
    filling f ω v x _ L vl vx vz d le_rfl
  rw [trial,cat,cat]
  rw [← show v = exec f ω [.ball 1] s from rfl]
  generalize exec f ω (fill d d) v = w at *
  have hp' : w.cfg.ptrs 1 = 6+d := (hp 1 (by decide)).trans h.ptr
  have hh : w.cfg.regs 2 = f x := (hr 2 (by decide)).trans h.label
  have h3 : w.cfg.regs 3 = s.cfg.regs 3 := hr 3 (by decide)
  have hh' : readVec d w.cfg.mem (6+d) = x + L • ω.2.2 s.balls := rd _ _ _ hv
  have hvw : v.work = s.work+d := rfl
  have hvs : v.samples = s.samples := rfl
  have hvb : v.balls = s.balls+1 := rfl
  have hvu : v.unifs = s.unifs := rfl
  have hvq : v.queries = s.queries := rfl
  simp [exec,tick,step,pos,State.next,SmaleNinth.RAMStep,Instr.coreOf,
    hp',hh,hh',h3,hs,hb,hu,hq,hw,hvw,hvs,hvb,hvu,hvq]
  refine ⟨?_,?_,by omega⟩
  · constructor
    · simpa [Function.update_apply] using (hr 0 (by decide)).trans h.scale
    · simpa [Function.update_apply] using (hr 1 (by decide)).trans h.count
    · simpa [Function.update_apply] using hh
    · exact hp'
    · intro i hi
      exact (hm _ (Or.inl (by omega))).trans (vx i hi)
    · intro b hb'
      exact (hm b (Or.inl (by omega))).trans (by rw [vm,before _ _ _ _ (by omega)]; exact h.input b hb')
  · unfold bit
    split
    · rename_i e
      simp [e]
    · rename_i e
      simp [div_self (sub_ne_zero.mpr e)]
theorem many_trials (s : State) (x : Pt d) (L a : ℝ) (m : ℤ → ℝ) (h : Inv f s x L a m)
    (n : ℕ) :
    let u := exec f ω (trials d n) s
    Inv f u x L a m ∧
    u.cfg.regs 3 = s.cfg.regs 3 + ∑ j ∈ Finset.range n, bit f ω x L (s.balls+j) ∧
    u.samples = s.samples ∧ u.balls = s.balls+n ∧ u.unifs = s.unifs ∧
    u.queries = s.queries+n ∧ u.work = s.work + n*(9*d+3) := by
  induction n with
  | zero => simp [trials,exec,h]
  | succ n ih =>
    obtain ⟨hi,h3,hs,hb,hu,hq,hw⟩ := ih
    rw [trials,cat]
    generalize exec f ω (trials d n) s = v at *
    simpa only [h3,hs,hb,hu,hq,hw,Finset.sum_range_succ,Nat.succ_mul,add_assoc] using
      one_trial f ω v x L a m hi

def beginRow (d : ℕ) : Program :=
  [.core (.pset 0 6),.core (.pset 1 (6+d)),.sample 0,.query 2 0,.core (.const 3 0)]
def endRow (B : ℕ) : Program :=
  [.core (.const 4 B),.core (.sub 3 3 4),.core (.mul 4 3 3),.sqrt 4 4,
   .core (.add 3 3 4),.core (.div 3 3 3),.core (.add 1 1 3)]
def row (d K B : ℕ) := beginRow d ++ trials d K ++ endRow B
theorem row_ok (d K B : ℕ) : ok (row d K B) := by
  apply join
  · exact join (by simp [ok,beginRow,valid];exact ⟨0,by simp⟩) (trials_ok _ _)
  · simp [ok,endRow,valid]
    exact ⟨B,by simp⟩

def vote (L : ℝ) (K B i : ℕ) : ℝ :=
  if (B:ℝ) < ∑ j ∈ Finset.range K, bit f ω (ω.1 i) L (i*K+j) then 1 else 0
theorem flag (x : ℝ) : (x+Real.sqrt (x*x))/(x+Real.sqrt (x*x)) = if 0 < x then (1:ℝ) else 0 := by
  rw [Real.sqrt_mul_self_eq_abs]
  split
  · rename_i hx
    rw [abs_of_pos hx,div_self (by linarith)]
  · rename_i hx
    simp [abs_of_nonpos (not_lt.mp hx)]

theorem one_row (s : State) (L : ℝ) (K B : ℕ)
    (hl : s.cfg.regs 0 = L) (hc : s.balls = s.samples*K) :
    let u := exec f ω (row d K B) s
    u.cfg.regs 0 = L ∧ u.cfg.regs 1 = s.cfg.regs 1 + vote f ω L K B s.samples ∧
    keep s.cfg.mem u ∧ u.samples = s.samples+1 ∧ u.balls = s.balls+K ∧ u.unifs = s.unifs ∧
    u.queries = s.queries+(K+1) ∧ u.work = s.work + (2*d+10+K*(9*d+3)) := by
  let v := exec f ω (beginRow d) s
  have vm : v.cfg.mem = writeVec s.cfg.mem 6 (ω.1 s.samples) := by
    simp [v,beginRow,exec,tick,step,pos,SmaleNinth.RAMStep,Instr.coreOf,State.next]
  have vx : vec d (ω.1 s.samples) 6 v := by
    intro i _
    rw [vm,wr]
  have hi : Inv f v (ω.1 s.samples) L (s.cfg.regs 1) s.cfg.mem := by
    constructor
    · exact hl
    · rfl
    · have h := rd _ _ _ vx
      rw [vm] at h
      simp [v,beginRow,exec,tick,step,pos,SmaleNinth.RAMStep,Instr.coreOf,State.next,h]
    · rfl
    · exact vx
    · intro a ha
      rw [vm,before _ _ _ _ ha]
  have vs : v.samples = s.samples+1 := rfl
  have vb : v.balls = s.balls := rfl
  have vu : v.unifs = s.unifs := rfl
  have vq : v.queries = s.queries+1 := rfl
  have vw : v.work = s.work+1+1+d+d+1 := rfl
  have vr : v.cfg.regs 3 = 0 := by
    simp [v,beginRow,exec,tick,step,pos,SmaleNinth.RAMStep,Instr.coreOf]
  obtain ⟨hw,h3,hs,hb,hu,hq,ht⟩ := many_trials f ω v _ _ _ _ hi K
  rw [row,cat,cat,← show v = exec f ω (beginRow d) s from rfl]
  generalize exec f ω (trials d K) v = w at *
  simp [exec,endRow,tick,step,pos,State.next,SmaleNinth.RAMStep,Instr.coreOf,
    hw.scale,hw.count,flag,h3,vr,vb,vs,vu,vq,vw,hs,hb,hu,hq,ht,hc,sub_pos,vote]
  exact ⟨hw.input,by omega,by omega⟩

def rows (d K B : ℕ) : ℕ → Program
  | 0 => []
  | n+1 => rows d K B n ++ row d K B
theorem rows_ok (d K B n : ℕ) : ok (rows d K B n) := by
  induction n with
  | zero => simp [rows,ok]
  | succ n ih => exact join ih (row_ok _ _ _)

def setup : Program :=
  [.core (.pset 0 1),.core (.pset 1 5),.core (.load 0 0),.core (.load 1 1),
   .core (.mul 0 0 1),.core (.const 1 0)]
theorem setup_ok : ok setup := by simp [setup,ok,valid]; exact ⟨0,by simp⟩
theorem many_rows (α η ζ μ r : ℝ) (K B n : ℕ) :
    let s := initial d (inputs d α η ζ μ r)
    let u := exec f ω (setup ++ rows d K B n) s
    u.cfg.regs 0 = α*r ∧ u.cfg.regs 1 = ∑ i ∈ Finset.range n, vote f ω (α*r) K B i ∧
    keep s.cfg.mem u ∧ u.samples = n ∧ u.balls = n*K ∧ u.unifs = 0 ∧
    u.queries = n*(K+1) ∧ u.work = 6+n*(2*d+10+K*(9*d+3)) := by
  induction n with
  | zero =>
    norm_num [rows,setup,exec,tick,step,pos,SmaleNinth.RAMStep,Instr.coreOf,initial,inputs,
      keep,List.getD, show Int.toNat 5 = 5 by rfl]
  | succ n ih =>
    obtain ⟨hl,hv,hi,hs,hb,hu,hq,hw⟩ := ih
    dsimp only
    rw [rows,← List.append_assoc,cat]
    generalize exec f ω (setup ++ rows d K B n) (initial d (inputs d α η ζ μ r)) = v at *
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := one_row f ω v (α*r) K B hl (by rw [hs,hb])
    refine ⟨h0,?_,fun a ha => (h2 a ha).trans (hi a ha),?_,?_,?_,?_,?_⟩
    all_goals simp only [h1,h3,h4,h5,h6,h7,hv,hs,hb,hu,hq,hw,Finset.sum_range_succ,Nat.succ_mul,add_assoc]

def save (i : ℕ) : Program :=
  [.core (.pset 0 (6+i)),.unif 0,.core (.store 0 0)]
def seeds : ℕ → Program
  | 0 => []
  | n+1 => seeds n ++ save n
theorem seeds_ok (n : ℕ) : ok (seeds n) := by
  induction n with
  | zero => simp [seeds,ok]
  | succ n ih => exact join ih (by simp [ok,save,valid])
theorem saved (s : State) (h : s.unifs = 0) (n : ℕ) :
    let u := exec f ω (seeds n) s
    u.cfg.regs 1 = s.cfg.regs 1 ∧ keep s.cfg.mem u ∧
    (∀ i : Fin n, u.cfg.mem (6+i.val) = (ω.2.1 i.val : ℝ)) ∧
    u.samples = s.samples ∧ u.queries = s.queries ∧ u.unifs = n ∧ u.work = s.work+3*n := by
  induction n with
  | zero => simp [seeds,exec,keep,h]
  | succ n ih =>
    obtain ⟨hr,hi,hv,hs,hq,hu,hw⟩ := ih
    rw [seeds,cat]
    generalize exec f ω (seeds n) s = v at *
    simp [save,exec,tick,step,pos,State.next,SmaleNinth.RAMStep,Instr.coreOf,
      Function.update_apply,hr,hs,hq,hu,hw,keep]
    refine ⟨?_,?_,by omega⟩
    · intro a ha
      rw [if_neg (by omega)]
      exact hi a ha
    · intro i
      split
      · rename_i he
        rw [he]
      · exact hv ⟨i.val,by omega⟩
def code (d m K B A : ℕ) : Program :=
  setup ++ rows d K B m ++ seeds (2*d) ++ [.core (.const 4 A),.core (.sub 1 1 4)]
def close (p : Program) : Program :=
  p ++ [.core (.jle 1 (p.length+2)),.reject,.accept]
theorem close_ok (p : Program) (h : ok p) : Admissible (close p) := by
  intro i hi
  rcases List.mem_append.mp hi with hi|hi
  · exact admiss h i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl <;> simp
theorem code_ok (d m K B A : ℕ) : ok (code d m K B A) := by
  refine join (join (join setup_ok (rows_ok _ _ _ _)) (seeds_ok _)) ?_
  simp [ok,valid]
  exact ⟨A,by simp⟩
theorem ended (p : Program) (s : State) (h : ok p) :
    let u := exec f ω p s
    let v := run (close p) d f ω (pos s 0) (p.length+2)
    v.status = (if u.cfg.regs 1 ≤ 0 then Status.accepted else Status.rejected) ∧
    v.cfg.mem = u.cfg.mem ∧ v.samples = u.samples ∧ v.queries = u.queries ∧ v.work = u.work+2 := by
  have hrun : run (close p) d f ω (pos s 0) p.length = pos (exec f ω p s) p.length := by
    simpa [close] using runs f ω [] p [.core (.jle 1 (p.length+2)),.reject,.accept] s h
  have h0 : (close p)[p.length]? = some (.core (.jle 1 (p.length+2))) := by simp [close]
  have h1 : (close p)[p.length+1]? = some .reject := by
    simp [close]
  have h2 : (close p)[p.length+2]? = some .accept := by
    simp [close]
  have hc : ((close p).map Instr.coreOf)[p.length]? = some (.jle 1 (p.length+2)) := by
    simp [h0,Instr.coreOf]
  have hu : run (close p) d f ω (pos s 0) (p.length+2) =
      step (close p) d f ω (step (close p) d f ω (pos (exec f ω p s) p.length)) := by
    rw [← hrun,run,run,Function.iterate_succ_apply',Function.iterate_succ_apply']
  dsimp only
  rw [hu]
  by_cases hh : (exec f ω p s).cfg.regs 1 ≤ 0
  · simp [step,pos,SmaleNinth.RAMStep,h0,hc,hh,h2]
  · simp [step,pos,SmaleNinth.RAMStep,h0,hc,hh,h1]
theorem scale_b (d : ℕ) (α r : ℝ) (hr : 0 < r) :
    bParam d (α*r) r = bParam d α 1 := by
  have hh : sParam d (α*r) r = sParam d α 1 * r := by
    unfold sParam
    rw [show (α*r)^2-r^2+16*r^2/d = r^2 * (α^2-1^2+16*1^2/d) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]
    ring
  unfold bParam
  rw [hh,mul_div_mul_right _ _ hr.ne']
theorem count_eq (L b a : ℝ) (hb : 0 < b) (ha : 0 < a) (m K : ℕ)
    (hm : 0 < m) (hk : 0 < K) :
    let B := ⌊b/2*K⌋₊
    let A := ⌊a*m⌋₊
    (∑ i ∈ Finset.range m, vote f ω L K B i) - A ≤ 0 ↔
      isoStat f L b m K (fun i => ω.1 i.val,fun i j => ω.2.2 (i.val*K+j.val)) ≤ a := by
  classical
  intro B A
  let X := fun i : Fin m => phiTilde f L (ω.1 i.val) (fun j : Fin K => ω.2.2 (i.val*K+j.val))
  have hv (i : Fin m) : vote f ω L K B i.val = if b/2 < X i then 1 else 0 := by
    let p := fun j : Fin K => f (ω.1 i.val+L • ω.2.2 (i.val*K+j.val)) ≠ f (ω.1 i.val)
    have he : (∑ j ∈ Finset.range K, bit f ω (ω.1 i.val) L (i.val*K+j)) =
        ((Finset.univ.filter p).card : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => bit f ω (ω.1 i.val) L (i.val*K+j)),
        ← Finset.sum_boole p]
      apply Finset.sum_congr rfl
      intro j _
      simp [bit,p]
    unfold vote
    rw [he]
    have hh : X i = ((Finset.univ.filter p).card : ℝ) / K := by simp [X,phiTilde,p]
    simp only [hh,lt_div_iff₀ (show (0:ℝ) < K by positivity),Nat.cast_lt]
    simp only [B,Nat.floor_lt (by positivity : 0 ≤ b/2*K)]
  rw [← Fin.sum_univ_eq_sum_range (vote f ω L K B),sub_nonpos]
  simp_rw [hv]
  rw [Finset.sum_boole,Nat.cast_le]
  unfold A
  rw [Nat.le_floor_iff (by positivity),isoStat,div_le_iff₀ (by positivity)]

theorem program_run (α η ζ μ r : ℝ) (m K B A : ℕ) :
    let p := code d m K B A
    let S := run (close p) d f ω (initial d (inputs d α η ζ μ r)) (p.length+2)
    S.status = (if (∑ i ∈ Finset.range m, vote f ω (α*r) K B i) - A ≤ 0
      then Status.accepted else Status.rejected) ∧
    S.samples = m ∧ S.queries = m*(K+1) ∧
    S.work = 6+m*(2*d+10+K*(9*d+3))+3*(2*d)+2+2 ∧
    (∀ j : Fin 6, S.cfg.mem j.val = (inputs d α η ζ μ r).getD j.val 0) ∧
    (∀ j : Fin (2*d), S.cfg.mem (6 + (j.val : ℤ)) = (ω.2.1 j.val : ℝ)) := by
  let s := initial d (inputs d α η ζ μ r)
  let p := code d m K B A
  obtain ⟨he,hmem,hsa,hq,hw⟩ := ended f ω p s (code_ok _ _ _ _ _)
  have hp : pos s 0 = s := rfl
  rw [hp] at he hmem hsa hq hw
  dsimp only
  rw [he,hmem,hsa,hq,hw]
  have hrows := many_rows f ω α η ζ μ r K B m
  obtain ⟨_,hv,hk,hs,_,hu,hqu,hwo⟩ := hrows
  let v := exec f ω (setup ++ rows d K B m) s
  obtain ⟨hr,hi,hseeds,hvs,hvq,_,hvw⟩ := saved f ω v hu (2*d)
  let w := exec f ω (seeds (2*d)) v
  have hm : ∀ j : Fin 6, w.cfg.mem j.val = (inputs d α η ζ μ r).getD j.val 0 := by
    intro j
    refine (hi j.val (by omega)).trans ((hk j.val (by omega)).trans ?_)
    simp [initial]
  have h1 : w.cfg.regs 1 = ∑ i ∈ Finset.range m, vote f ω (α*r) K B i := hr.trans hv
  have h2 : w.samples = m := hvs.trans hs
  have h3 : w.queries = m*(K+1) := hvq.trans hqu
  have h4 : w.work = 6+m*(2*d+10+K*(9*d+3))+3*(2*d) :=
    hvw.trans (congrArg (· + 3*(2*d)) hwo)
  have h5 : ∀ j : Fin (2*d), w.cfg.mem (6+j.val) = (ω.2.1 j.val : ℝ) := hseeds
  have eq : exec f ω p s = exec f ω [.core (.const 4 A),.core (.sub 1 1 4)] w := by
    unfold p code
    rw [cat,cat]
  rw [eq]
  generalize w = u at h1 h2 h3 h4 h5 hm ⊢
  simp [exec,tick,step,pos,SmaleNinth.RAMStep,Instr.coreOf,h1,h2,h3,h4]
  exact ⟨hm,h5⟩
end
end IsolationRAM
open IsolationRAM

theorem solution (d : ℕ) (α η ζ μ : ℝ) (hd : 1 ≤ d) (hα : 1 < α)
    (hη : 0 < η) (_hη' : η < 1/2) (hζ : 0 < ζ) (hζ' : ζ < 1/2) (_hμ : 0 < μ) :
    ∃ P : Program, Admissible P ∧
      ∀ r : ℝ, 0 < r → ∀ f : Pt d → ℝ, IsClassifier f → ∀ ω : Streams d,
        let L := α*r
        let b := bParam d L r
        let m := mParam (η/3) ζ
        let K := KParam b m ζ
        let stat := isoStat f L b m K (fun i => ω.1 i.val,
          fun i j => ω.2.2 (i.val * K + j.val))
        ∃ t : ℕ,
          let S := run P d f ω (initial d (inputs d α η ζ μ r)) t
          S.status = (if stat ≤ η/3 then Status.accepted else Status.rejected) ∧
          S.samples ≤ m ∧ S.queries ≤ m * (K+1) ∧ S.work ≤ 1024 * d * m * (K+1) ∧
          (S.status = Status.accepted →
            (∀ j : Fin 6, S.cfg.mem j.val = (inputs d α η ζ μ r).getD j.val 0) ∧
            (∀ j : Fin (2*d), S.cfg.mem (6 + (j.val : ℤ)) = (ω.2.1 j.val : ℝ))) := by


  let a := η/3
  let b := bParam d α 1
  let m := mParam a ζ
  let K := KParam b m ζ
  let B := ⌊b/2*K⌋₊
  let A := ⌊a*m⌋₊
  have ha : 0 < a := by unfold a; positivity
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hs : 0 < sParam d α 1 := by
    unfold sParam
    rw [sub_pos,Real.lt_sqrt (by positivity),div_pow,Real.sq_sqrt hd0.le]
    norm_num
    exact hα.trans_le (le_abs_self _)
  have hb : 0 < b := by unfold b bParam; positivity
  have hm : 0 < m := Nat.ceil_pos.mpr (mul_pos (by positivity)
    (Real.log_pos (by rw [lt_div_iff₀ hζ];linarith)))
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hk : 0 < K := Nat.ceil_pos.mpr (mul_pos (by positivity)
    (Real.log_pos (by rw [lt_div_iff₀ hζ];linarith)))
  refine ⟨close (code d m K B A),close_ok _ (code_ok _ _ _ _ _),?_⟩
  intro r hr f _hf ω
  dsimp only
  rw [scale_b d α r hr]
  refine ⟨(code d m K B A).length+2,?_⟩
  obtain ⟨he,hs',hq,hw,hi,hu⟩ := program_run f ω α η ζ μ r m K B A
  refine ⟨he.trans ?_,hs'.le,hq.le,hw.le.trans ?_,fun _ => ⟨hi,hu⟩⟩
  · exact if_congr (count_eq f ω (α*r) b a hb ha m K hm hk) rfl rfl
  · change 6+m*(2*d+10+K*(9*d+3))+3*(2*d)+2+2 ≤ 1024*d*m*(K+1)
    have hdm : d ≤ d*m := Nat.le_mul_of_pos_right d hm
    have hmd : m ≤ d*m := Nat.le_mul_of_pos_left m hd
    have hkm := Nat.mul_le_mul_right K hmd
    nlinarith [Nat.zero_le (d*m*K)]
