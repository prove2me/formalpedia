-- Prove2me | solution 1 for NoisyOWMPC.theorem_5_22
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T05:33:30.153494+00:00
-- url     : https://prove2.me/submissions/44c652cf-29f5-4370-aed1-0910a734e7ff
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_9f.hex_7e.Def_NoisyOWMPC_accessTest
import Definitions.hex_90.hex_86.Def_NoisyOWMPC_releaseTest
import Definitions.hex_58.hex_da.Def_NoisyOWMPC_concreteHalves
import Definitions.hex_d6.hex_83.Def_NoisyOWMPC_IsA8Family
import Definitions.hex_02.hex_80.Def_NoisyOWMPC_NoisePreserving
import Theorems.hex_84.hex_cc.Thm_NoisyOWMPC_lemma_5_5
import Theorems.hex_00.hex_4c.Thm_NoisyOWMPC_lemma_5_10
/-
NoisyOWMPC.theorem_5_22
5c7c372e-5261-4b73-a14a-675432a2d3a1

Reduction to NoisyOWMPC.lemma_5_5 and NoisyOWMPC.lemma_5_10.

Noise preservation rules out degradation. Resampling from the other
receivers would give a conditionally independent copy of the preserved bit.
At a witness input this contradicts almost sure agreement. Thus Lemma 5.5
applies when k > 1. Take the minimum positive access threshold over receivers
and bound all release constants from Lemma 5.10 by the sum of their absolute
values. For zero receivers choose threshold one.

For simultaneous amplification let p(n) ≤ (n+2)^a. Choose an integer d ≥ 5
with d/10 ≥ c+1 and d/5 ≥ 2a+1. The construction below computes admissible
M(n) ≥ (n+1)^d. Each fixed release constant is eventually at most n, so
its error is at most n^(−c). Access errors are negligible. Both expander
families have seed length at least A sqrt(ceil(M^(2/5))) log₂ M, for a
positive family constant A. Eventually A n ≥ 1 and (n+2)^a ≤ n^(2a),
giving the required seed lengths for this same M.

Uniformity is proved in the stated two-tape machine model. Count pairs of
input symbols, rounding up, in binary on the query tape without querying
the oracle. For a counter of length h, write h+1 maximal base-B digits,
where B=2^d. Emit two unary symbols at each successful decrement and one
at underflow. The output has length M=2 B^(h+1)−1. A forward scan and a
return scan implement each carry or borrow. The proof bounds both M and
the step count by (n+2)^(2d+8), including n=0.
-/

noncomputable section
open KarpLiptonOM CookPvsNP LaconicBarrier NoisyOWMPC
namespace Rows

inductive Mode | inc | fill | dec deriving DecidableEq
inductive Ret | next | ready | emit | stop deriving DecidableEq
instance : Fintype Mode := ⟨{.inc,.fill,.dec},by intro x;cases x <;> simp⟩
instance : Fintype Ret := ⟨{.next,.ready,.emit,.stop},by intro x;cases x <;> simp⟩
inductive St
  | scan | go (m : Mode) | back (r : Ret) | skip | more | last | done | reject | ask
  deriving DecidableEq, Fintype

variable {B : ℕ} [NeZero B]
abbrev Sym (B : ℕ) := Option Bool ⊕ Fin B
abbrev Cell (B : ℕ) := Option (Sym B)
def bit : Cell B := some (.inl (some true))
def dig (a : Fin B) : Cell B := some (.inr a)
def topD (B : ℕ) [NeZero B] : Fin B := ⟨B-1,by have := NeZero.pos B; omega⟩
def predD (a : Fin B) : Fin B := ⟨a.val - 1,by omega⟩

def action (m : Mode) (a : Fin B) : (Mode ⊕ Ret) × Fin B :=
  match m with
  | .inc => if a = 0 then (.inr .next,1) else (.inl .inc,0)
  | .fill => (.inl .fill,topD B)
  | .dec => if a = 0 then (.inl .dec,topD B) else (.inr .emit,predD a)
def finalAct (B : ℕ) [NeZero B] : Mode → Ret × List (Fin B)
  | .inc => (.next,[1])
  | .fill => (.ready,[topD B])
  | .dec => (.stop,[0])

def walk (m : Mode) : List (Fin B) → Ret × List (Fin B)
  | [] => finalAct B m
  | a :: ds =>
    let v := action m a
    match v.1 with
    | .inr r => (r,v.2::ds)
    | .inl _ => let z := walk m ds; (z.1,v.2::z.2)

def delta (B : ℕ) [NeZero B] (s : St) (w z : Cell B) :
    St × (Cell B × Move) × (Cell B × Move) :=
  match s with
  | .scan => (.go (if w = none then .fill else .inc),(w,.left),(none,.right))
  | .go m =>
    match z with
    | some (.inr a) =>
      let v := action m a
      match v.1 with
      | .inl _ => (.go m,(w,.left),(dig v.2,.right))
      | .inr r => (.back r,(w,.right),(dig v.2,.left))
    | _ => (.back (finalAct B m).1,(w,.right),((finalAct B m).2.head?.map Sum.inr,.left))
  | .back r =>
    if z = none then
      match r with
      | .next => (.skip,(none,.right),(none,.right))
      | .ready => (.go .dec,(w,.left),(none,.right))
      | .emit => (.more,(bit,.left),(none,.right))
      | .stop => (.last,(bit,.left),(none,.right))
    else (.back r,(w,.right),(z,.left))
  | .skip => (.scan,(none,.right),(z,.left))
  | .more => (.back .ready,(bit,.left),(z,.left))
  | .last => (.done,(w,.right),(z,.left))
  | _ => (.done,(w,.right),(z,.left))

def tm (B : ℕ) [NeZero B] : OracleTM where
  Γ := Sym B
  ι := ⟨Sum.inl,Sum.inl_injective⟩
  Q := St
  q₀ := .scan
  qaccept := .done
  qreject := .reject
  qquery := .ask
  qyes := .done
  qno := .reject
  accept_ne_reject := by decide
  δ := delta B

def cfg (s : St) (w q : Tape (Sym B)) : (tm B).Cfg := ⟨s,w,q⟩
def atD (l : List (Cell B)) (ds : List (Fin B)) : Tape (Sym B) :=
  ⟨l,(ds.map dig).headD none,(ds.map dig).tail⟩
def Reach (n : ℕ) (c d : (tm B).Cfg) : Prop :=
  ∃ t ≤ n, (tm B).run ∅ t c = d

lemma Reach.pre {x y z : (tm B).Cfg} {n : ℕ} (h : (tm B).step ∅ x = y)
    (r : Reach n y z) : Reach (n+1) x z := by
  obtain ⟨t,ht,rfl⟩ := r
  exact ⟨t+1,by omega,by simp only [OracleTM.run,Function.iterate_succ_apply,h]⟩
lemma Reach.post {x y z : (tm B).Cfg} {n : ℕ} (r : Reach n x y)
    (h : (tm B).step ∅ y = z) : Reach (n+1) x z := by
  obtain ⟨t,ht,rfl⟩ := r
  exact ⟨t+1,by omega,by simp only [OracleTM.run,Function.iterate_succ_apply'];exact h⟩
lemma Reach.chain {x y z : (tm B).Cfg} {n m k : ℕ} (r : Reach n x y)
    (s : Reach m y z) (hk : n + m ≤ k) : Reach k x z := by
  obtain ⟨t,ht,rfl⟩ := r
  obtain ⟨u,hu,rfl⟩ := s
  exact ⟨u+t,by omega,by simp only [OracleTM.run,Function.iterate_add_apply]⟩

/-- A scan returns to the preceding query cell. The work head moves one place right overall. -/
lemma sweep (m : Mode) (ds : List (Fin B)) (l : List (Cell B)) (w : Cell B)
    (ws : List (Cell B)) (z : Cell B) (zs : List (Cell B)) :
    ∃ l', Reach (2*ds.length+1)
      (cfg (.go m) ⟨l,w,ws⟩ (atD (z::zs) ds))
      (cfg (.back (walk m ds).1) ⟨l',ws.headD none,ws.tail⟩
        ⟨zs,z,(walk m ds).2.map dig⟩) := by
  induction ds generalizing z zs w ws l with
  | nil =>
    refine ⟨w::l,1,by simp,?_⟩
    cases m <;> rfl
  | cons a ds ih =>
    cases ha : (action m a).1 with
    | inr r =>
      refine ⟨w::l,1,by simp,?_⟩
      simp [OracleTM.run,OracleTM.step,cfg,tm,atD,walk,dig,delta,ha,Tape.move]
    | inl m' =>
      obtain ⟨l',hr⟩ := ih l.tail (l.headD none) (w::ws) (dig (action m a).2) (z::zs)
      refine ⟨w::l',?_⟩
      rw [List.length_cons, show 2*(ds.length+1)+1 = 2*ds.length+1+1+1 by omega]
      apply Reach.pre _ (hr.post _)
      · cases l <;> simp [OracleTM.step,cfg,tm,atD,dig,delta,ha,Tape.move]
      · simp [OracleTM.step,cfg,tm,walk,dig,delta,ha,Tape.move]
end Rows
end

noncomputable section
namespace Rows
variable {B : ℕ} [NeZero B]

def bin : List (Fin B) → ℕ
  | [] => 0
  | a::ds => (if a = 0 then 0 else 1) + 2 * bin ds

def val : List (Fin B) → ℕ
  | [] => 0
  | a::ds => a.val + B * val ds

lemma up (h : 2 ≤ B) (ds : List (Fin B)) :
    (walk .inc ds).1 = .next ∧ bin (walk .inc ds).2 = bin ds + 1 ∧
    2^(walk .inc ds).2.length ≤ max (2^ds.length) (2*(bin ds+1)) ∧
    ds.length ≤ (walk .inc ds).2.length := by
  have hn : (1 : Fin B) ≠ 0 := by
    simp [show B ≠ 1 by omega]
  induction ds with
  | nil => simp [walk,finalAct,bin,hn]
  | cons a ds ih =>
    by_cases ha : a = 0
    · simp [walk,action,ha,bin,hn]; omega
    · simp only [walk,action,ha,if_false,bin,if_true,List.length_cons,pow_succ]
      exact ⟨ih.1,by omega,by omega,by omega⟩

def count (B : ℕ) [NeZero B] : ℕ → List (Fin B)
  | 0 => []
  | 1 => [1]
  | n+2 => (walk .inc (count B n)).2

lemma scale (h : 2 ≤ B) (n : ℕ) :
    n ≤ 2*bin (count B n) ∧ 2*bin (count B n) ≤ n+1 ∧
    2^(count B n).length ≤ n+1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [count,bin]
  | one =>
    simp [count,bin,show B ≠ 1 by omega]
  | more n ih _ =>
    rw [count]
    have hh := up h (count B n)
    omega

lemma lower (ds : List (Fin B)) : bin ds < 2^ds.length := by
  induction ds with
  | nil => simp [bin]
  | cons a t ih => simp only [bin,List.length_cons,pow_succ];split <;> omega

lemma down (ds : List (Fin B)) :
    (val ds = 0 ∧ (walk .dec ds).1 = .stop) ∨
    ((walk .dec ds).1 = .emit ∧ val ds = val (walk .dec ds).2 + 1 ∧
     (walk .dec ds).2.length = ds.length) := by
  have h := NeZero.pos B
  induction ds with
  | nil => simp [val,walk,finalAct]
  | cons a t ih =>
    by_cases ha : a = 0
    · simp only [ha,val,Fin.val_zero,zero_add,walk,action,if_true,List.length_cons]
      rcases ih with ⟨hz,hw⟩|⟨hw,hv,hl⟩
      · exact Or.inl ⟨by simp [hz],hw⟩
      · exact Or.inr ⟨hw,by simp only [topD,hv,mul_add,mul_one]; omega,by omega⟩
    · have hp : a.val ≠ 0 := by simpa using ha
      right
      simp only [walk,action,ha,if_false,val,predD,List.length_cons]
      exact ⟨trivial,by omega,trivial⟩

lemma filled (ds : List (Fin B)) :
    (walk .fill ds).1 = .ready ∧ (walk .fill ds).2.length = ds.length+1 ∧
    val (walk .fill ds).2 + 1 = B^(ds.length+1) := by
  have h := NeZero.pos B
  induction ds with
  | nil => simp [walk,finalAct,topD,val,Nat.sub_add_cancel h]
  | cons a t ih =>
    simp only [walk,action,List.length_cons,val,topD]
    refine ⟨ih.1,by rw [ih.2.1],?_⟩
    rw [pow_succ',← ih.2.2,mul_add,mul_one]
    omega
end Rows
end

noncomputable section
open KarpLiptonOM CookPvsNP LaconicBarrier NoisyOWMPC
namespace Rows
variable {B : ℕ} [NeZero B]
abbrev tape (l : List (Cell B)) (n : ℕ) : Tape (Sym B) :=
  ⟨l,(List.replicate n bit).headD none,(List.replicate n bit).tail⟩
def sent (ds : List (Fin B)) : Tape (Sym B) := ⟨[],none,ds.map dig⟩
lemma bounce (s : St) (m : Mode) (ds : List (Fin B)) (l : List (Cell B))
    (w : Cell B) (ws : List (Cell B))
    (hs : delta B s w none = (.go m,(w,.left),(none,.right))) :
    ∃ l', Reach (2*ds.length+2)
      (cfg s ⟨l,w,ws⟩ (sent ds))
      (cfg (.back (walk m ds).1) ⟨l',w,ws⟩ (sent (walk m ds).2)) := by
  obtain ⟨l',hr⟩ := sweep m ds l.tail (l.headD none) (w::ws) none []
  refine ⟨l',Reach.pre ?_ hr⟩
  have h : s = .scan ∨ s = .back .ready := by
    cases s <;> simp [delta] at hs ⊢
    · rename_i r; cases r <;> simp at hs ⊢
  rcases h with rfl|rfl <;> cases l <;>
    simp [OracleTM.step,cfg,tm,sent,atD,hs,Tape.move]

lemma readPair (h : 2 ≤ B) (a n : ℕ) (l : List (Cell B)) :
    ∃ l', Reach (2*(count B a).length+4)
      (cfg .scan (tape l (n+1)) (sent (count B a)))
      (cfg .scan (tape l' (n-1)) (sent (count B (a+2)))) := by
  obtain ⟨l',hr⟩ := bounce .scan .inc (count B a) l bit (List.replicate n bit) rfl
  rw [(up h _).1] at hr
  have hv : (walk .inc (count B a)).2 ≠ [] := by
    intro he
    have hx := (up h (count B a)).2.1
    rw [he,bin] at hx
    omega
  simp only [tape,List.replicate_succ,List.headD_cons,List.tail_cons,count]
  refine ⟨none::none::l',(hr.post (show (tm B).step ∅ _ = (tm B).step ∅ _ from rfl)).post ?_⟩
  cases he : (walk .inc (count B a)).2 with
  | nil => contradiction
  | cons u ds =>
    cases n <;> rfl

lemma count_len (h : 2 ≤ B) (a : ℕ) : (count B a).length ≤ a := by
  have hh := (scale h a).2.2
  have ht := Nat.lt_two_pow_self (n := (count B a).length)
  omega

/-- Consume pairs of input symbols, rounding the number of pairs up. -/
lemma reading (h : 2 ≤ B) (a n : ℕ) (l : List (Cell B)) :
    ∃ l', Reach ((n+1)*(2*(n+a)+6))
      (cfg .scan (tape l n) (sent (count B a)))
      (cfg .scan (tape l' 0) (sent (count B (2*((n+1)/2)+a)))) := by
  induction n using Nat.twoStepInduction generalizing a l with
  | zero =>
    simp only [show 2*((0+1)/2)+a = a by omega]
    exact ⟨l,0,Nat.zero_le _,rfl⟩
  | one =>
    obtain ⟨l',hr⟩ := readPair h a 0 l
    rw [show 2*((1+1)/2)+a=a+2 by omega]
    obtain ⟨t,ht,hr⟩ := hr
    exact ⟨l',t,by have := count_len h a; omega,hr⟩
  | more n ih _ =>
    obtain ⟨l',hr⟩ := readPair h a (n+1) l
    obtain ⟨l'',ht⟩ := ih (a+2) l'
    rw [show 2*((n+2+1)/2)+a = 2*((n+1)/2)+(a+2) by omega]
    exact ⟨l'',hr.chain ht (by have := count_len h a; nlinarith)⟩
end Rows
end

noncomputable section
open KarpLiptonOM CookPvsNP LaconicBarrier NoisyOWMPC
namespace Rows
variable {B : ℕ} [NeZero B]

/-- On each successful decrement emit two bits. Underflow emits the final bit. -/
lemma output (ds : List (Fin B)) (l : List (Cell B)) (w : Cell B) (n : ℕ) :
    ∃ c : (tm B).Cfg, Reach ((val ds+1)*(2*ds.length+4))
      (cfg (.back .ready) ⟨l,w,List.replicate n bit⟩ (sent ds)) c ∧
      c.state = St.done ∧ c.work.bits (tm B).ι = unary (2*val ds+1+n) := by
  generalize hv : val ds = v
  induction v generalizing ds l w n with
  | zero =>
    obtain ⟨l',hr⟩ := bounce (.back .ready) .dec ds l w (List.replicate n bit) rfl
    have hs : (walk .dec ds).1 = .stop := by
      rcases down ds with h|h
      · exact h.2
      · omega
    rw [hs] at hr
    let z := cfg (.back .stop) ⟨l',w,List.replicate n bit⟩ (sent (walk .dec ds).2)
    let F := (tm B).step ∅
    refine ⟨F (F z),?_,?_,?_⟩
    · rw [zero_add,one_mul]
      exact (hr.post rfl).post rfl
    · cases l' <;> rfl
    · have h : (F (F z)).work.head = bit ∧ (F (F z)).work.right = List.replicate n bit := by
        cases l' <;> exact ⟨rfl,rfl⟩
      unfold Tape.bits
      rw [h.1,h.2]
      change ((bit :: List.replicate n bit).takeWhile
        (fun s : Cell B => decide (s = bit ∨ s = some (.inl (some false))))).map
        (fun s => decide (s = bit)) = unary (2*0+1+n)
      rw [show 2*0+1+n=n+1 by omega,← List.replicate_succ]
      generalize n+1 = k
      induction k with
      | zero => rfl
      | succ k ih => simp only [unary,List.replicate_succ,List.takeWhile_cons,eq_self,
          true_or,decide_true,ite_true,List.map_cons] at ih ⊢; rw [ih]
  | succ v ih =>
    obtain ⟨l',hr⟩ := bounce (.back .ready) .dec ds l w (List.replicate n bit) rfl
    have hs : (walk .dec ds).1 = .emit ∧ val (walk .dec ds).2 = v ∧
        (walk .dec ds).2.length = ds.length := by
      rcases down ds with h|h
      · omega
      · exact ⟨h.1,by omega,h.2.2⟩
    rw [hs.1] at hr
    have ne : (walk .dec ds).2 ≠ [] := by
      intro e
      have h : ds = [] := List.length_eq_zero_iff.mp (by rw [← hs.2.2,e]; rfl)
      simp [h,val] at hv
    have step : Reach (2*ds.length+4)
        (cfg (.back .ready) ⟨l,w,List.replicate n bit⟩ (sent ds))
        (cfg (.back .ready) ⟨l'.tail.tail,l'.tail.headD none,List.replicate (n+2) bit⟩
          (sent (walk .dec ds).2)) := by
      refine (hr.post (show (tm B).step ∅ _ = (tm B).step ∅ _ from rfl)).post ?_
      cases he : (walk .dec ds).2 with
      | nil => contradiction
      | cons x xs =>
        match l' with
        | [] => rfl
        | [_] => rfl
        | _::_::_ => rfl
    obtain ⟨c,hc,hf,ho⟩ := ih _ _ _ _ hs.2.1
    rw [hs.2.2] at hc
    exact ⟨c,step.chain hc (by nlinarith),hf,by rw [ho]; congr 1;omega⟩
end Rows
end

noncomputable section
open KarpLiptonOM CookPvsNP LaconicBarrier NoisyOWMPC
namespace Rows
def digits (B : ℕ) [NeZero B] (n : ℕ) := count B (2*((n+1)/2))
def height (B : ℕ) [NeZero B] (n : ℕ) := (digits B n).length+1
def size (B : ℕ) [NeZero B] (n : ℕ) := 2 * B ^ height B n - 1
def ticks (B : ℕ) [NeZero B] (n : ℕ) :=
  (n+1)*(2*n+6) + (2*(digits B n).length+2) +
    B ^ height B n * (2*height B n+4)

/-- Join the three phases and use the fixed point at the accepting state. -/
lemma computes {B : ℕ} [NeZero B] (hb : 2 ≤ B) (n t : ℕ) (ht : ticks B n ≤ t) :
    RunsWithin (tm B) [unary n] (unary (size B n)) t := by
  let ds := digits B n
  have init : (tm B).init (tupleEnc [unary n]) =
      cfg .scan (tape [] n) (sent (count B 0)) := by
    simp [OracleTM.init,tupleEnc,unary,cfg,tape,sent,count,tm,bit,List.intercalate]
    exact ⟨rfl,Or.inr rfl⟩
  obtain ⟨l,hread⟩ := reading hb 0 n []
  simp only [Nat.add_zero] at hread
  obtain ⟨l',hfill⟩ := bounce .scan .fill ds l none [] rfl
  have hh := filled ds
  rw [hh.1] at hfill
  obtain ⟨c,hout,hd,hbits⟩ := output (walk .fill ds).2 l' none 0
  rw [hh.2.1,hh.2.2] at hout
  have hrun : Reach t ((tm B).init (tupleEnc [unary n])) c := by
    rw [init]
    exact (hread.chain hfill (le_refl _)).chain hout ht
  obtain ⟨u,hu,he⟩ := hrun
  have hc : (tm B).step ∅ c = c := by
    have hd' : c.state = (tm B).qaccept := hd
    simp only [OracleTM.step,hd',true_or,ite_true]
  have heq : (tm B).run ∅ t ((tm B).init (tupleEnc [unary n])) = c := by
    unfold OracleTM.run at he ⊢
    rw [← Nat.sub_add_cancel hu,Function.iterate_add_apply,he,Function.iterate_fixed hc]
  unfold RunsWithin OracleTM.HaltsWithin
  rw [heq]
  refine ⟨Or.inl hd,?_⟩
  rw [hbits]
  unfold size height
  change unary _ = unary (2*B^(ds.length+1)-1)
  rw [← hh.2.2]
  congr 1

lemma bounds (d n : ℕ) (hd : 0 < d) :
    let B := 2^d
    letI : NeZero B := ⟨by unfold B;positivity⟩
    (n+1)^d ≤ B^height B n ∧ B^height B n ≤ (n+2)^(2*d) ∧ height B n ≤ n+2 := by
  let B := 2^d
  have hb : 2 ≤ B := Nat.le_self_pow (by omega) 2
  let _ : NeZero B := ⟨by omega⟩
  have hl := lower (digits B n)
  have hs := scale hb (2*((n+1)/2))
  have he := count_len hb (2*((n+1)/2))
  have h1 : n+1 ≤ 2^height B n := by
    unfold height digits
    unfold digits at hl
    rw [pow_succ]
    omega
  have h2 : 2^height B n ≤ (n+2)^2 := by
    unfold height digits
    rw [pow_succ]
    have h := hs.2.2
    have h' : 2*((n+1)/2) ≤ n+1 := by omega
    nlinarith
  have h3 : height B n ≤ n+2 := by unfold height digits; omega
  have h4 : B ^ height B n = (2 ^ height B n)^d := by
    change (2^d)^_ = _
    rw [← pow_mul, Nat.mul_comm,pow_mul]
  change (n+1)^d ≤ B^height B n ∧ B^height B n ≤ (n+2)^(2*d) ∧ height B n ≤ n+2
  rw [h4,pow_mul]
  exact ⟨Nat.pow_le_pow_left h1 _,Nat.pow_le_pow_left h2 _,h3⟩

lemma polynomial (d : ℕ) (hd : 0 < d) : PolyParam (size (2^d)) := by
  have bound (n : ℕ) : size (2^d) n ≤ (n+2)^(2*d+8) ∧ ticks (2^d) n ≤ (n+2)^(2*d+8) := by
    obtain ⟨_,hp,hh⟩ := bounds d n hd
    let V := (n+2)^(2*d)
    have hv : 1 ≤ V := by exact (show 0 < V by unfold V; positivity)
    have hh' : (digits (2^d) n).length ≤ n+2 := (Nat.le_succ _).trans hh
    have hc : 2 ≤ (n+2)^8 := by exact le_trans (by omega : 2 ≤ n+2) (Nat.le_self_pow (by decide) _)
    rw [pow_add]
    constructor
    · unfold size
      have hh1 := Nat.mul_le_mul hc hp
      rw [mul_comm ((n+2)^8)] at hh1
      omega
    unfold ticks
    have hy := Nat.mul_le_mul hp (show 2*height (2^d) n + 4 ≤ 2*(n+2)+4 by omega)
    have hx : (n+1)*(2*n+6)+(2*(digits (2^d) n).length+2) ≤ 10*(n+2)^2 := by nlinarith
    have hz : 10*(n+2)^2 + (2*(n+2)+4) ≤ (n+2)^8 := by
      have : 64 ≤ (n+2)^6 := by exact Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 6
      rw [show 8=6+2 by decide,pow_add]
      nlinarith [Nat.mul_le_mul_right ((n+2)^2) this]
    have hx' := hx.trans (Nat.le_mul_of_pos_left _ hv)
    exact (Nat.add_le_add hx' hy).trans (by rw [← mul_add];exact Nat.mul_le_mul_left _ hz)
  refine ⟨⟨2*d+8,fun n => (bound n).1⟩,2*d+8,tm (2^d),fun n => ?_⟩
  apply computes (Nat.le_self_pow hd.ne' _)
  simpa [tupleEnc,unary,List.intercalate] using (bound n).2
end Rows
end

noncomputable section
open NoisyOWMPC Filter
namespace Rows

lemma rows (d : ℕ) (hd : 5 ≤ d) :
    ∃ M : ℕ → ℕ, AdmissibleM M ∧ ∀ n, (n+1)^d ≤ M n := by
  have pos : 0 < d := by omega
  let M := size (2^d)
  have h (n : ℕ) : M n + 1 = 2^(d * height (2^d) n+1) := by
    unfold M size
    rw [Nat.sub_add_cancel (by exact (show 0 < 2*(2^d)^height (2^d) n by positivity)),
        pow_succ',pow_mul]
  have hl (n : ℕ) : (n+1)^d ≤ M n := by
    have he := (bounds d n pos).1
    unfold M size
    have : 0 < (2^d)^height (2^d) n := by positivity
    omega
  refine ⟨M,⟨polynomial d pos,fun n => ⟨?_,⟨_,h n⟩,?_⟩⟩,hl⟩
  · apply Nat.odd_iff.mpr
    have he := h n
    rw [pow_succ] at he
    omega
  · exact (Nat.pow_le_pow_left (Nat.le_succ _) 5).trans
      ((Nat.pow_le_pow_right (by omega : 0 < n+1) hd).trans (hl n))

lemma power (M : ℕ → ℕ) (d : ℕ) (hl : ∀ n, (n+1)^d ≤ M n) (n : ℕ)
    (s : ℝ) (hs : 0 ≤ s) :
    (n:ℝ)^((d:ℝ)*s) ≤ (M n:ℝ)^s := by
  rw [Real.rpow_natCast_mul (by positivity)]
  exact Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ n) d).trans (hl n)) hs

lemma small (M : ℕ → ℕ) (d : ℕ) (hl : ∀ n, (n+1)^d ≤ M n)
    (c K : ℝ) (hd : c+1 ≤ (d:ℝ)*(1/10)) :
    ∀ᶠ n : ℕ in atTop, K * (M n:ℝ)^(-(1/10:ℝ)) ≤ (n:ℝ)^(-c) := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop K)] with n hn hK
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  have hM : (0:ℝ) < M n := by exact_mod_cast (show 0 < M n from lt_of_lt_of_le (by positivity) (hl n))
  have hh := (Real.rpow_le_rpow_of_exponent_le h1 hd).trans
    (power M d hl n _ (by norm_num))
  rw [Real.rpow_add h0,Real.rpow_one] at hh
  rw [Real.rpow_neg hM.le,Real.rpow_neg h0.le,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left hK (by positivity)).trans hh

/-- One exponent works for both access and release labels. -/
lemma long (M : ℕ → ℕ) (d a : ℕ) (hl : ∀ n, (n+1)^d ≤ M n) (hm : AdmissibleM M)
    (hd : (2*a:ℝ)+1 ≤ (d:ℝ)*(1/5))
    (t : ℕ) (Gr : (M ℓ G : ℕ) → LayeredGraph M) (hg : IsA8Family Gr t (2/5)) :
    ∀ᶠ n : ℕ in atTop, (n+2)^a ≤ (Gr (M n) (M n^t) (gPar (M n))).κ := by
  obtain ⟨A,_,_,N,hA,_,_,_,hg⟩ := hg
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop N,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/A))] with n hn hn' ha
  have hnn : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnM : n ≤ M n := (Nat.le_self_pow (by decide : 5 ≠ 0) n).trans (hm.2 n).2.2
  have hM : (2:ℝ) ≤ M n := by exact_mod_cast hn.trans hnM
  have hm1 : (1:ℝ) ≤ M n := by linarith
  have hM0 : 0 < M n := by omega
  have hG : (M n:ℝ)^(2/5:ℝ) ≤ gPar (M n) := Nat.le_ceil _
  have hGM : gPar (M n) ≤ M n := Nat.ceil_le.mpr
    ((Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (2/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hgraph := (hg _ (hn'.trans hnM) (hm.2 n).2.1 _ _
    (show 1 ≤ M n ^ t by exact Nat.one_le_pow t _ hM0)
    (by simp) hG hGM).2.1
  have hlog : 1 ≤ Real.logb 2 (M n) := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num) hM
    have he : Real.logb 2 2 = 1 := div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    rwa [he] at hh
  have hs : (M n:ℝ)^(1/5:ℝ) ≤ Real.sqrt (gPar (M n)) := by
    rw [show (1/5:ℝ) = (2/5)*(1/2) by norm_num, Real.rpow_mul (by positivity),Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (by positivity) hG (by norm_num)
  have hw := (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ n) hd).trans
    ((power M d hl n _ (by norm_num)).trans hs)
  rw [Real.rpow_add (by linarith),Real.rpow_one,Real.rpow_mul_natCast (by positivity),
      Real.rpow_two] at hw
  have hna := (div_le_iff₀ hA).mp ha
  have he : ((n+2:ℕ):ℝ)^a ≤ ((n:ℝ)^2)^a := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hu : ((n+2:ℕ):ℝ)^a ≤ (Gr (M n) (M n^t) (gPar (M n))).κ := by
    apply le_trans _ hgraph
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hlog)
    apply le_trans _ (mul_le_mul_of_nonneg_left hw hA.le)
    nlinarith only [he,mul_le_mul_of_nonneg_left hna (by positivity : 0 ≤ ((n:ℝ)^2)^a)]
  exact_mod_cast hu
end Rows
end

open Filter NoisyOWMPC

theorem no_degradation {k : ℕ} {X : Type} {Y : Fin k → Type} [∀ i, Fintype (Y i)]
    (C : ∀ i, DMC X (Y i)) (β : ∀ i, X → Y i → Bool) (hβ : NoisePreserving C β) (i : Fin k) :
    ¬ Degraded (C i).P (minusP C i) := by
  classical
  rintro ⟨K, hK, hd⟩
  let L : (∀ j, Y j) → Y i → ℝ := fun y => K (fun j => y j)
  have hs : IsStoch L := ⟨fun _ => hK.1 _, fun _ => hK.2 _⟩
  -- A resampling from the complement is independent of the original output.
  have factor (x : X) (z : Y i) (f : Y i → ℝ) :
      ∑ y, jointP C x y * L y z * f (y i) =
        (∑ a, (C i).P x a * f a) * (C i).P x z := by
    let g := fun t : Y i × (∀ j : {j : Fin k // j ≠ i}, Y j) =>
      ((C i).P x t.1 * f t.1) * (minusP C i x t.2 * K t.2 z)
    calc
      _ = ∑ y, g (Equiv.piSplitAt i Y y) := by
        apply Finset.sum_congr rfl
        intro y _
        unfold jointP
        rw [Fintype.prod_eq_mul_prod_compl i]
        rw [Finset.prod_subtype (p := fun j => j ≠ i) ({i}ᶜ : Finset (Fin k)) (by simp)]
        change ((C i).P x (y i) * minusP C i x (fun j => y j)) * L y z * f (y i) =
          ((C i).P x (y i) * f (y i)) * (minusP C i x (fun j => y j) * L y z)
        ring
      _ = ∑ t, g t := (Equiv.piSplitAt i Y).sum_comp g
      _ = _ := by
        rw [Fintype.sum_prod_type, hd x z, Finset.sum_mul]
        simp only [g, Finset.mul_sum]
  have hm (x : X) (z : Y i) : ∑ y, jointP C x y * L y z = (C i).P x z := by
    simpa only [mul_one, (C i).sum_one, one_mul] using factor x z (fun _ => 1)
  obtain ⟨⟨u, hp, hq⟩, hinv, _⟩ := hβ i
  have agree := hinv L hs hm u
  rw [Finset.sum_comm] at agree
  let b : Y i → ℝ := fun a => if β i u a then 1 else 0
  let p := ∑ a, (C i).P u a * b a
  change 0 < p at hp
  change p < 1 at hq
  have hfalse : (∑ a, (C i).P u a * (1 - b a)) = 1 - p := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, (C i).sum_one, p]
  have prob (z : Y i) :
      (∑ a, (C i).P u a * (if β i u z = β i u a then 1 else 0)) =
        p * b z + (1 - p) * (1 - b z) := by
    cases hz : β i u z
    · have h : ∀ a, (if false = β i u a then (1 : ℝ) else 0) = 1 - b a := by
        intro a
        simp only [b]
        cases β i u a <;> simp
      simp only [h, hfalse]
      simp [b, hz]
    · simp [b, hz, p]
  have eq : p * p + (1 - p) * (1 - p) = 1 := by
    calc
      _ = p * (∑ z, (C i).P u z * b z) +
          (1 - p) * (∑ z, (C i).P u z * (1 - b z)) := by rw [hfalse]
      _ = ∑ z, ∑ y, jointP C u y * L y z * (if β i u z = β i u (y i) then 1 else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro z _
        rw [factor u z (fun a => if β i u z = β i u a then 1 else 0), prob]
        ring
      _ = 1 := agree
  nlinarith [mul_pos hp (sub_pos.mpr hq)]

lemma uniform_cut {k : ℕ} (a : Fin k → ℝ) (h : ∀ i, 0 < a i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, t ≤ a i := by
  rcases isEmpty_or_nonempty (Fin k) with he|he
  · exact ⟨1,one_pos,fun i => isEmptyElim i⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  exact ⟨a i,h i,fun j => hi j (Finset.mem_univ _)⟩

set_option maxHeartbeats 800000 in
theorem solution {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]
    (C : ∀ i, DMC X (Y i)) (β : ∀ i, X → Y i → Bool) (hβ : NoisePreserving C β) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℚ, 0 < τ → (τ : ℝ) < τ₀ →
      ∀ e0 : ∀ i, Y i → ℚ, (∀ i b, 0 ≤ e0 i b) → (∀ i, ∑ b, e0 i b = 1) →
      ∀ GrA : (M ℓ G : ℕ) → LayeredGraph M, IsA8Family GrA 2 (2 / 5) →
      ∀ GrR : (M ℓ G : ℕ) → LayeredGraph M, IsA8Family GrR 8 (2 / 5) →
      ∀ apx : ℕ → ∀ i, X → Y i → ℚ, IsApx C apx →
      ∃ K : ℝ,
        (∀ M : ℕ → ℕ, AdmissibleM M →
          (1 < k → ∀ i, ∃ α δacc : ℕ → ℝ, Negligible α ∧ Negligible δacc ∧
            (accessTest C apx M i GrA τ (e0 i)).IsRecAccess C α δacc ∧
            ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, lam ≤ (accessTest C apx M i GrA τ (e0 i)).κ lam) ∧
          (∀ i, ∃ η δrel : ℕ → ℝ,
            (∃ lam₀ : ℕ, ∀ lam ≥ lam₀, η lam ≤ K * (M lam : ℝ) ^ (-(1 / 10 : ℝ)) ∧
              δrel lam ≤ K * (M lam : ℝ) ^ (-(1 / 10 : ℝ))) ∧
            (releaseTest C apx β M i GrR).IsRecRelease C η δrel ∧
            ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, lam ≤ (releaseTest C apx β M i GrR).κ lam)) ∧
        ∀ c : ℝ, 0 < c → ∀ p : ℕ → ℕ, PolyBounded p → ∃ M : ℕ → ℕ, AdmissibleM M ∧
          (1 < k → ∀ i, ∃ α δacc : ℕ → ℝ,
            (accessTest C apx M i GrA τ (e0 i)).IsRecAccess C α δacc ∧
            ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, α lam ≤ (lam : ℝ) ^ (-c) ∧ δacc lam ≤ (lam : ℝ) ^ (-c) ∧
              p lam ≤ (accessTest C apx M i GrA τ (e0 i)).κ lam) ∧
          (∀ i, ∃ η δrel : ℕ → ℝ, (releaseTest C apx β M i GrR).IsRecRelease C η δrel ∧
            ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, η lam ≤ (lam : ℝ) ^ (-c) ∧ δrel lam ≤ (lam : ℝ) ^ (-c) ∧
              p lam ≤ (releaseTest C apx β M i GrR).κ lam) := by
  classical
  have cut (i : Fin k) : ∃ t : ℝ, 0 < t ∧ (1 < k → ∀ τ : ℚ, 0 < τ → (τ:ℝ) < t →
      ∀ e0 : Y i → ℚ, (∀ b, 0 ≤ e0 b) → ∑ b, e0 b = 1 →
      ∀ Gr : (M ℓ G : ℕ) → LayeredGraph M, IsA8Family Gr 2 (2 / 5) →
      ∀ apx : ℕ → ∀ i, X → Y i → ℚ, IsApx C apx →
      ∀ M : ℕ → ℕ, AdmissibleM M →
        ∃ α δ : ℕ → ℝ, Negligible α ∧ Negligible δ ∧
          (accessTest C apx M i Gr τ e0).IsRecAccess C α δ ∧
          ∃ n : ℕ, ∀ l ≥ n, l ≤ (accessTest C apx M i Gr τ e0).κ l) := by
    by_cases hk : 1 < k
    · obtain ⟨t,ht,ha⟩ := lemma_5_5 hk C i (no_degradation C β hβ i)
      exact ⟨t,ht,fun _ => ha⟩
    · exact ⟨1,one_pos,fun h => (hk h).elim⟩
  choose t ht ht' using cut
  obtain ⟨T,hT,hmin⟩ := uniform_cut t ht
  refine ⟨T,hT,?_⟩
  intro τ hτ hτ' e0 he he' GrA hA GrR hR apx hapx
  have acc := fun hk i => ht' i hk τ hτ (hτ'.trans_le (hmin i))
    (e0 i) (he i) (he' i) GrA hA apx hapx
  choose K rel using fun i => (lemma_5_10 C β i (hβ i) GrR hR apx hapx).1
  let D := ∑ i, |K i|
  have hD (i : Fin k) : K i ≤ D :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |K j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨D,?_,?_⟩
  · intro M hM
    refine ⟨fun hk i => acc hk i M hM,fun i => ?_⟩
    obtain ⟨η,δ,⟨n,hn⟩,hr⟩ := rel i M hM
    refine ⟨η,δ,⟨n,fun l hl => ?_⟩,hr⟩
    have he := mul_le_mul_of_nonneg_right (hD i) (by positivity : 0 ≤ (M l:ℝ)^(-(1/10:ℝ)))
    exact ⟨(hn l hl).1.trans he,(hn l hl).2.trans he⟩
  · intro c hc p hp
    obtain ⟨a,ha⟩ := hp
    obtain ⟨d,hd⟩ := exists_nat_gt (10*(c+1)+5*(2*(a:ℝ)+1)+5)
    have hd0 : 5 ≤ d := by exact_mod_cast (show (5:ℝ) ≤ d by linarith [Nat.cast_nonneg (α:=ℝ) a])
    have hd1 : 2*(a:ℝ)+1 ≤ (d:ℝ)*(1/5) := by linarith [Nat.cast_nonneg (α:=ℝ) a]
    have hd2 : c+1 ≤ (d:ℝ)*(1/10) := by linarith [Nat.cast_nonneg (α:=ℝ) a]
    obtain ⟨M,hM,hl⟩ := Rows.rows d hd0
    refine ⟨M,hM,?_,?_⟩
    · intro hk i
      obtain ⟨α,δ,hα,hδ,ha',_⟩ := acc hk i M hM
      obtain ⟨n,hn⟩ := hα.2 c hc
      obtain ⟨s,hs⟩ := hδ.2 c hc
      refine ⟨α,δ,ha',eventually_atTop.mp ?_⟩
      filter_upwards [eventually_ge_atTop n,eventually_ge_atTop s,
        Rows.long M d a hl hM hd1 2 GrA (by simpa using hA)] with l h1 h2 h3
      exact ⟨hn l h1,hs l h2,(ha l).trans h3⟩
    · intro i
      obtain ⟨η,δ,⟨n,hn⟩,hr,_⟩ := rel i M hM
      refine ⟨η,δ,hr,eventually_atTop.mp ?_⟩
      filter_upwards [eventually_ge_atTop n,Rows.small M d hl c (K i) hd2,
        Rows.long M d a hl hM hd1 8 GrR (by norm_num;exact hR)] with l h1 h2 h3
      exact ⟨(hn l h1).1.trans h2,(hn l h1).2.trans h2,(ha l).trans h3⟩

