-- Prove2me | solution 1 for VHC.exists_weak_condorcet_in_P
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T01:45:28.784594+00:00
-- url     : https://prove2.me/submissions/b26e5c58-a27b-43e6-9456-9174207f6db3

import Definitions.hex_dc.hex_7d.Def_VHC_Elections
import Definitions.hex_cc.hex_95.Def_CookPvsNP_StackProgram
import Theorems.hex_bc.hex_7b.Thm_CookPvsNP_stack_copy
import Theorems.hex_1a.hex_6b.Thm_CookPvsNP_stack_basic_macros
import Theorems.hex_e4.hex_0f.Thm_CookPvsNP_stack_transfer
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Theorems.hex_10.hex_71.Thm_CookPvsNP_stack_program_polytime
import Theorems.hex_87.hex_40.Thm_CookPvsNP_polynomial_absorb
import Definitions.hex_1e.hex_6f.Def_VHC_IndependentMemberAdd
import Theorems.hex_8b.hex_82.Thm_CookPvsNP_mem_P_of_polyReducible


namespace VHC.UnaryCompare
open CookPvsNP
variable {K : Type} [DecidableEq K]

-- The two operand stacks begin with unary fields. All remaining data are arbitrary.
def fields (i j : K) (base : K → List Sym) (s t : List Sym) (k : K) :=
  if k = i then s else if k = j then t else base k

def digits (n : ℕ) (s : List Sym) := List.replicate n Sym.one ++ .stop :: s

def syncTest (i j : K) (h : K → Option Sym) : Bool :=
  decide (h i = some .one ∧ h j = some .one)

def sync (i j : K) : StackProg K Sym :=
  .loop (syncTest i j) (.act (fun _ k => if k = i ∨ k = j then .pop else .keep))

private theorem digits_succ (n : ℕ) (s : List Sym) : digits (n+1) s = .one :: digits n s := by
  simp [digits,List.replicate_succ]

private theorem pop_both (i j : K) (hd : i ≠ j) (base : K → List Sym) (s t : List Sym) :
    StackProg.applyAct (fun (_ : K → Option Sym) k => if k = i ∨ k = j then .pop else .keep)
      (fields i j base (.one::s) (.one::t)) = fields i j base s t := by
  funext k
  by_cases h : k = i <;> by_cases h' : k = j <;>
    simp_all [fields,StackProg.applyAct,StackAct.apply]

theorem sync_exec (i j : K) (hd : i ≠ j) (base : K → List Sym)
    (n m : ℕ) (s t : List Sym) :
    StackProg.Exec (sync i j) (fields i j base (digits n s) (digits m t))
      (fields i j base (digits (n-m) s) (digits (m-n) t)) (3*min n m+1) := by
  induction n generalizing m with
  | zero =>
    simpa [sync] using (StackProg.Exec.loopFalse (test := syncTest i j)
      (p := .act (fun _ k => if k = i ∨ k = j then .pop else .keep))
      (s := fields i j base (digits 0 s) (digits m t)) (by simp [syncTest,fields,digits]))
  | succ n ih =>
    cases m with
    | zero =>
      simpa [sync] using (StackProg.Exec.loopFalse (test := syncTest i j)
        (p := .act (fun _ k => if k = i ∨ k = j then .pop else .keep))
        (s := fields i j base (digits (n+1) s) (digits 0 t)) (by simp [syncTest,fields,digits,Ne.symm hd]))
    | succ m =>
      have step := StackProg.Exec.act
        (fun (_ : K → Option Sym) k => if k = i ∨ k = j then StackAct.pop else .keep)
        (fields i j base (.one::digits n s) (.one::digits m t))
      rw [pop_both _ _ hd] at step
      have run := StackProg.Exec.loopTrue (test := syncTest i j)
        (by simp [syncTest,fields,Ne.symm hd]) step (ih m)
      simpa [sync,digits_succ,Nat.succ_sub_succ_eq_sub,Nat.succ_min_succ,
        Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using run

def atStops (i j : K) (h : K → Option Sym) : Bool :=
  decide (h i = some .stop ∧ h j = some .stop)

theorem test_after_sync (i j : K) (hd : i ≠ j) (base : K → List Sym) (n m : ℕ) (s t : List Sym) :
    atStops i j (fun k => (fields i j base (digits (n-m) s) (digits (m-n) t) k).head?) =
      decide (n = m) := by
  have stop (u : ℕ) (r : List Sym) : (digits u r).head? = some .stop ↔ u = 0 := by
    cases u <;> simp [digits,List.replicate_succ]
  simp [atStops,fields,Ne.symm hd,stop,Nat.sub_eq_zero_iff_le]
  rcases lt_trichotomy n m with h | rfl | h
  · simp [Nat.le_of_lt h, Nat.not_le_of_gt h, Nat.ne_of_lt h]
  · simp
  · simp [Nat.le_of_lt h, Nat.not_le_of_gt h, Nat.ne_of_gt h]

private def eat (i : K) : StackProg K Sym :=
  .act (fun _ k => if k = i then .pop else .keep)

private def skipDigits (i : K) : StackProg K Sym :=
  .loop (fun h => decide (h i = some .one)) (eat i)

def skip (i : K) : StackProg K Sym := .seq (skipDigits i) (eat i)

/-- The current fields are on separate stacks. This abstraction also allows
unrelated scratch stacks to hold arbitrary values. -/
private theorem eat_exec (i : K) (base : K → List Sym) (a : Sym) (t : List Sym) :
    (eat i).Exec (Function.update base i (a::t)) (Function.update base i t) 1 := by
  unfold eat
  have h := StackProg.Exec.act (fun (_ : K → Option Sym) k => if k = i then StackAct.pop else .keep)
    (Function.update base i (a::t))
  convert h using 1
  funext k
  by_cases hk : k = i <;> simp [StackProg.applyAct,StackAct.apply,hk,Function.update]

private theorem skipDigits_exec (i : K) (base : K → List Sym) (n : ℕ) (t : List Sym) :
    (skipDigits i).Exec (Function.update base i (digits n t))
      (Function.update base i (.stop :: t)) (3*n+1) := by
  induction n with
  | zero => apply StackProg.Exec.loopFalse; simp [digits]
  | succ n ih =>
    have h := StackProg.Exec.loopTrue (test := fun h : K → Option Sym => decide (h i = some .one))
      (by simp) (eat_exec i base .one (digits n t)) ih
    simpa [digits_succ,skipDigits,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem skip_exec (i : K) (base : K → List Sym) (n : ℕ) (t : List Sym) :
    (skip i).Exec (Function.update base i (digits n t)) (Function.update base i t) (3*n+3) :=
  StackProg.Exec.seq (skipDigits_exec i base n t) (eat_exec i base .stop t)

private def flag (k : K) (a : Sym) : StackProg K Sym :=
  .act (fun _ j => if j = k then .push a else .keep)

private theorem flag_exec (k : K) (a : Sym) (base : K → List Sym) :
    (flag k a).Exec base (Function.update base k (a::base k)) 1 := by
  unfold flag
  have h := StackProg.Exec.act (fun (_ : K → Option Sym) j => if j = k then StackAct.push a else .keep) base
  convert h using 1
  funext j
  by_cases hj : j = k <;> simp [StackProg.applyAct,StackAct.apply,hj,Function.update]

def compareProg (i j out : K) : StackProg K Sym :=
  .seq (sync i j)
    (.seq (.branch (atStops i j) (flag out .one) (flag out .stop))
      (.seq (skip i) (skip j)))

/-- Compare two encoded numbers and consume both fields. The result is pushed
onto a third stack as a single symbol. The two input suffixes survive. -/
theorem compare_exec (i j out : K) (hij : i ≠ j) (hio : i ≠ out) (hjo : j ≠ out)
    (base : K → List Sym) (n m : ℕ) (s t : List Sym) :
    ∃ steps ≤ 3*(n+m)+12, (compareProg i j out).Exec
      (fields i j base (digits n s) (digits m t))
      (fields i j (Function.update base out ((if n = m then Sym.one else .stop)::base out)) s t) steps := by
  let initial := fields i j base (digits (n-m) s) (digits (m-n) t)
  let result := if n = m then Sym.one else .stop
  let changed := Function.update base out (result :: base out)
  let tests := StackProg.branch (atStops i j) (flag out .one) (flag out .stop)
  have htest := test_after_sync i j hij base n m s t
  have branchRun : tests.Exec initial (Function.update initial out (result::initial out)) 2 := by
    dsimp only [tests]
    by_cases h : n = m
    · rw [show result = Sym.one from if_pos h]
      exact StackProg.Exec.branchTrue (n := 1) (test := atStops i j) (q := flag out .stop) (s := initial) (htest.trans (decide_eq_true h)) (flag_exec out .one initial)
    · rw [show result = Sym.stop from if_neg h]
      exact StackProg.Exec.branchFalse (n := 1) (test := atStops i j) (p := flag out .one) (s := initial) (htest.trans (decide_eq_false h)) (flag_exec out .stop initial)
  have post : Function.update initial out (result::initial out) =
      fields i j changed (digits (n-m) s) (digits (m-n) t) := by
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> by_cases ho : k = out <;>
      simp_all [initial,fields,changed,Function.update]
  rw [post] at branchRun
  have clean₁ := skip_exec i (fields i j changed s (digits (m-n) t)) (n-m) s
  have clean₂ := skip_exec j (fields i j changed s t) (m-n) t
  have upd₁ (u v w : List Sym) : Function.update (fields i j changed v w) i u = fields i j changed u w := by
    funext k; by_cases h : k = i <;> simp [Function.update,fields,h]
  have upd₂ (u v w : List Sym) : Function.update (fields i j changed u v) j w = fields i j changed u w := by
    funext k; by_cases h : k = j <;> simp [Function.update,fields,h,Ne.symm hij]
  simp only [upd₁] at clean₁
  simp only [upd₂] at clean₂
  refine ⟨_,?_,StackProg.Exec.seq (sync_exec i j hij base n m s t)
    (StackProg.Exec.seq branchRun (StackProg.Exec.seq clean₁ clean₂))⟩
  omega

end VHC.UnaryCompare


namespace VHC.MemberScan
open CookPvsNP UnaryCompare
inductive Reg where | input | key | work | scratch | output
  deriving DecidableEq
instance : Fintype Reg where
  elems := {.input,.key,.work,.scratch,.output}
  complete := by intro x; cases x <;> simp
abbrev Key (X : Type) := Reg ⊕ X
private abbrev inp {X : Type} : Key X := .inl .input
private abbrev key {X : Type} : Key X := .inl .key
private abbrev work {X : Type} : Key X := .inl .work
private abbrev tmp {X : Type} : Key X := .inl .scratch
private abbrev out {X : Type} : Key X := .inl .output

def state {X : Type} (base : X → List Sym) (s q w r : List Sym) : Key X → List Sym
  | .inl .input => s
  | .inl .key => q
  | .inl .work => w
  | .inl .scratch => []
  | .inl .output => r
  | .inr k => base k

variable {X : Type} [DecidableEq X]

def body : StackProg (Key X) Sym :=
  .seq (popProg inp) (.seq (copyProg key work tmp) (compareProg inp work out))

def loop : StackProg (Key X) Sym :=
  .loop (fun h => decide (h inp = some .cons)) body

private theorem one (base : X → List Sym) (a n : ℕ) (s r : List Sym) :
    ∃ k ≤ 3*a + 9*n + 24,
      body.Exec (state base (.cons :: digits a s) (digits n []) [] r)
        (state base s (digits n []) [] ((if a = n then Sym.one else .stop)::r)) k := by
  let q := digits n []
  have pop := (stack_basic_macros inp (state base (.cons :: digits a s) q [] r)).2.1
  have h₁ : Function.update (state base (.cons :: digits a s) q [] r) inp (digits a s) =
        state base (digits a s) q [] r := by
    funext k; rcases k with k | k; · cases k <;> rfl
    rfl
  change (popProg inp).Exec _ (Function.update _ inp (digits a s)) 1 at pop
  rw [h₁] at pop
  have cp := stack_copy key work tmp (by simp [key,work]) (by simp [key,tmp]) (by simp [work,tmp])
    (state base (digits a s) q [] r) rfl
  have h₂ : Function.update (state base (digits a s) q [] r) work (q ++ []) =
        state base (digits a s) q q r := by
    rw [List.append_nil]
    funext k; rcases k with k | k; · cases k <;> rfl
    rfl
  change (copyProg key work tmp).Exec _ (Function.update _ work (q ++ [])) (6*q.length+3) at cp
  rw [h₂] at cp
  let base' := state base s q [] r
  obtain ⟨k,hk,hcmp⟩ := compare_exec (K := Key X) inp work out (by simp [inp,work])
    (by simp [inp,out]) (by simp [work,out]) base' a n s []
  have ea : fields inp work base' (digits a s) q = state base (digits a s) q q r := by
    funext z; rcases z with z | z; · cases z <;> rfl
    rfl
  let flag := if a = n then Sym.one else .stop
  have eb : fields inp work (Function.update base' out (flag::base' out)) s [] =
        state base s q [] (flag::r) := by
    funext z; rcases z with z | z; · cases z <;> rfl
    rfl
  rw [ea,eb] at hcmp
  refine ⟨_,?_,StackProg.Exec.seq pop (StackProg.Exec.seq cp hcmp)⟩
  simp [q,digits] at *
  omega

def bit (n a : ℕ) : Sym := if a = n then .one else .stop

/-- One flag per input vertex, in reverse order. The subprogram preserves
the comparison key and all stacks external to the scan. -/
theorem vertexTests (base : X → List Sym) (xs : List ℕ) (n : ℕ) (s r : List Sym) :
    ∃ k ≤ (9*n+28)*xs.length + 3*xs.sum + 1,
      loop.Exec (state base (Code.code xs ++ s) (digits n []) [] r)
        (state base (.nil::s) (digits n []) [] ((xs.map (bit n)).reverse ++ r)) k := by
  induction xs generalizing r with
  | nil =>
    refine ⟨1,by simp,?_⟩
    exact StackProg.Exec.loopFalse (by rfl)
  | cons a xs ih =>
    have ec : Code.code (a::xs) ++ s = Sym.cons :: digits a (Code.code xs ++ s) := by
      change ((a::xs).flatMap (fun x => Sym.cons :: Code.code x) ++ [Sym.nil]) ++ s = _
      simp only [List.flatMap_cons,List.cons_append,List.append_assoc]
      change _ = Sym.cons :: (List.replicate a Sym.one ++ Sym.stop :: _)
      simp only [show Code.code a = List.replicate a Sym.one ++ [.stop] from rfl,show Code.code xs = xs.flatMap (fun x => Sym.cons :: Code.code x) ++ [.nil] from rfl,List.append_assoc,List.singleton_append,List.nil_append]
    obtain ⟨j,hj,bodyRun⟩ := one base a n (Code.code xs ++ s) r
    obtain ⟨k,hk,tailRun⟩ := ih (bit n a :: r)
    have step := StackProg.Exec.loopTrue (test := fun h : Key X → Option Sym => decide (h inp = some .cons))
      (by rfl) bodyRun tailRun
    refine ⟨1+j+1+k,?_,?_⟩
    · simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
      omega
    · rw [ec]
      simpa only [loop,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using step

theorem found_iff (xs : List ℕ) (n : ℕ) :
    Sym.one ∈ (xs.map (bit n)).reverse ↔ n ∈ xs := by
  simp [bit,List.mem_map]

/-- Discard failed comparisons until a successful flag or the end is reached. -/
def findMatch : StackProg (Key X) Sym :=
  .loop (fun h => decide (h out = some .stop)) (popProg out)

def membership : StackProg (Key X) Sym := .seq loop findMatch

theorem find_exec (base : X → List Sym) (s q r : List Sym) :
    ∃ t k, k ≤ 3*r.length+1 ∧
      findMatch.Exec (state base s q [] r) (state base s q [] t) k ∧
      t = r.dropWhile (· == Sym.stop) := by
  induction r with
  | nil => exact ⟨[],1,by simp,StackProg.Exec.loopFalse (by rfl),rfl⟩
  | cons a r ih =>
    by_cases h : a = .stop
    · subst a
      obtain ⟨t,k,hk,hr,ht⟩ := ih
      have hp := (stack_basic_macros out (state base s q [] (.stop::r))).2.1
      have e : Function.update (state base s q [] (.stop::r)) out r = state base s q [] r := by
        funext u; rcases u with u | u; · cases u <;> rfl
        rfl
      change (popProg out).Exec _ (Function.update _ out r) 1 at hp
      rw [e] at hp
      have run := StackProg.Exec.loopTrue (test := fun h : Key X → Option Sym => decide (h out = some .stop))
        (by rfl) hp hr
      exact ⟨t,_,by simp only [List.length_cons] <;> omega,run,by simpa using ht⟩
    · exact ⟨a::r,1,by omega,StackProg.Exec.loopFalse (by simpa [state,out] using h),by simp [h]⟩

theorem membership_bounded (base : X → List Sym) (xs : List ℕ) (n : ℕ) (s : List Sym) :
    ∃ t k, k ≤ (9*n+31)*xs.length+3*xs.sum+3 ∧
      membership.Exec (state base (Code.code xs ++ s) (digits n []) [] [])
        (state base (.nil::s) (digits n []) [] t) k ∧
      t.length ≤ xs.length ∧ (t.head? = some .one ↔ n ∈ xs) := by
  obtain ⟨j,hj,hr⟩ := vertexTests base xs n s []
  simp only [List.append_nil] at hr
  obtain ⟨t,k,hk,hs,ht⟩ := find_exec base (.nil::s) (digits n []) ((xs.map (bit n)).reverse)
  refine ⟨t,_,?_,StackProg.Exec.seq hr hs,?_,?_⟩
  · simp only [List.length_reverse,List.length_map] at hk
    rw [show 9*n+31 = (9*n+28)+3 by omega,Nat.add_mul]
    omega
  · have sub (l : List Sym) : (l.dropWhile (· == Sym.stop)).length ≤ l.length := by
      induction l with
      | nil => simp
      | cons a l ih => cases a <;> simp_all <;> omega
    rw [ht]
    simpa using sub ((xs.map (bit n)).reverse)
  · have detect (r : List Sym) (h : ∀ a ∈ r, a = .one ∨ a = .stop) :
        (r.dropWhile (· == Sym.stop)).head? = some .one ↔ Sym.one ∈ r := by
      induction r with
      | nil => simp
      | cons a r ih =>
        have hr' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
        rcases h a (by simp) with rfl | rfl <;> simp [hr']
    rw [ht,detect,found_iff]
    intro a ha
    simp only [List.mem_reverse,List.mem_map] at ha
    obtain ⟨b,_,rfl⟩ := ha
    by_cases e : b = n <;> simp [bit,e]

theorem membership_exec (base : X → List Sym) (xs : List ℕ) (n : ℕ) (s : List Sym) :
    ∃ t k, k ≤ (9*n+31)*xs.length+3*xs.sum+3 ∧
      membership.Exec (state base (Code.code xs ++ s) (digits n []) [] [])
        (state base (.nil::s) (digits n []) [] t) k ∧
      (t.head? = some .one ↔ n ∈ xs) := by
  obtain ⟨t,k,hk,he,_,ht⟩ := membership_bounded base xs n s
  exact ⟨t,k,hk,he,ht⟩

end VHC.MemberScan


namespace VHC.PrefersScan
open CookPvsNP

/-- Prepending a candidate only changes a comparison at the first occurrence
of one of its two arguments. The rule also covers repeats and missing names. -/
theorem cons_iff (x a b : ℕ) (l : List ℕ) :
    Prefers (x::l) a b ↔ if x=b then False else if x=a then b∈l else Prefers l a b := by
  by_cases hb : x=b
  · subst x; simp [Prefers]
  · by_cases ha : x=a
    · subst x
      simp [Prefers,hb,Ne.symm hb,List.idxOf_cons_ne _ hb]
    · simp [Prefers,ha,hb,Ne.symm ha,Ne.symm hb,List.idxOf_cons_ne _ ha,List.idxOf_cons_ne _ hb]

inductive Cell where | leftMask | rightMask | seen | wins
  deriving DecidableEq
open Cell
instance : Fintype Cell where
  elems := {leftMask,rightMask,seen,wins}
  complete := by intro j; cases j <;> simp

private def flag (b : Bool) : List Sym := if b then [.one] else []
def state (p q : List Sym) (b w : Bool) : Cell → List Sym
  | .leftMask => p | .rightMask => q | .seen => flag b | .wins => flag w
@[simp] theorem wins_head (p q : List Sym) (b w : Bool) : ((state p q b w) wins).head?.isSome = w := by
  cases w <;> rfl

private def setFlag (hd : Option Sym) (value : Bool) : StackAct Sym :=
  if value then if hd.isSome then .keep else .push .one else .pop
private theorem setFlag_eq (a b : Bool) : (setFlag (flag a).head? b).apply (flag a) = flag b := by
  cases a <;> cases b <;> rfl

private def update (h : Cell → Option Sym) : Cell → StackAct Sym
  | .leftMask | .rightMask => .pop
  | .seen => setFlag (h seen) (decide (h rightMask=some .one) || (h seen).isSome)
  | .wins => setFlag (h wins)
      (if h rightMask=some .one then false else if h leftMask=some .one then (h seen).isSome else (h wins).isSome)
private def more (h : Cell → Option Sym) := (h leftMask).isSome
def scan : StackProg Cell Sym := .loop more (.act update)

private theorem transition (a b x : ℕ) (xs ys : List Sym) (suffix : List ℕ) :
    (StackProg.act update).Exec
      (state (MemberScan.bit a x::xs) (MemberScan.bit b x::ys) (decide (b∈suffix)) (decide (Prefers suffix a b)))
      (state xs ys (decide (b∈x::suffix)) (decide (Prefers (x::suffix) a b))) 1 := by
  have eq : StackProg.applyAct update
      (state (MemberScan.bit a x::xs) (MemberScan.bit b x::ys) (decide (b∈suffix)) (decide (Prefers suffix a b))) =
      state xs ys (decide (b∈x::suffix)) (decide (Prefers (x::suffix) a b)) := by
    funext j; cases j <;>
      by_cases hb : x=b <;> by_cases ha : x=a <;> by_cases seen : b∈suffix <;> by_cases wins : Prefers suffix a b <;>
        simp_all [StackProg.applyAct,update,setFlag,state,flag,MemberScan.bit,cons_iff,StackAct.apply] <;> omega
  rw [← eq]; exact .act _ _

/-- Simultaneous reverse equality masks compute strict first-occurrence order. -/
theorem run (a b : ℕ) (xs suffix : List ℕ) :
    scan.Exec
      (state (xs.map (MemberScan.bit a)) (xs.map (MemberScan.bit b))
        (decide (b∈suffix)) (decide (Prefers suffix a b)))
      (state [] [] (decide (b∈xs.reverse++suffix)) (decide (Prefers (xs.reverse++suffix) a b)))
      (3*xs.length+1) := by
  induction xs generalizing suffix with
  | nil => exact .loopFalse (by rfl)
  | cons x xs ih =>
    have e := StackProg.Exec.loopTrue (test := more)
      (show more (fun j => (state ((x::xs).map (MemberScan.bit a)) ((x::xs).map (MemberScan.bit b))
        (decide (b∈suffix)) (decide (Prefers suffix a b)) j).head?) = true by rfl)
      (transition a b x _ _ suffix) (ih (x::suffix))
    simpa [scan,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e

end VHC.PrefersScan


namespace VHC.CutField
open CookPvsNP
variable {K : Type} [DecidableEq K]

def regs (i scratch o : K) (base : K → List Sym) (s t r : List Sym) (k : K) :=
  if k = i then s else if k = scratch then t else if k = o then r else base k

def move (i scratch : K) (h : K → Option Sym) (k : K) : StackAct Sym :=
  if k = i then .pop else if k = scratch then
    match h i with | some x => .push x | none => .keep
  else .keep

def before (i : K) (d : Sym) (h : K → Option Sym) := (h i).isSome && decide (h i ≠ some d)

def cut (i scratch o : K) (d : Sym) : StackProg K Sym :=
  .seq (.loop (before i d) (.act (move i scratch)))
    (.seq (.act (move i scratch)) (transferProg scratch (fun k => decide (k = o))))

private theorem move_exec (i j o : K) (hij : i ≠ j) (base : K → List Sym) (a : Sym) (s t r : List Sym) :
    (StackProg.act (move i j)).Exec (regs i j o base (a::s) t r) (regs i j o base s (a::t) r) 1 := by
  have h := StackProg.Exec.act (move i j) (regs i j o base (a::s) t r)
  convert h using 1
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [StackProg.applyAct,regs,move,StackAct.apply]

private theorem loop_exec (i j o : K) (hij : i ≠ j) (base : K → List Sym) (d : Sym)
    (w : List Sym) (hd : d ∉ w) (s t r : List Sym) :
    (StackProg.loop (before i d) (.act (move i j))).Exec
      (regs i j o base (w ++ d :: s) t r) (regs i j o base (d::s) (w.reverse ++ t) r)
      (3*w.length+1) := by
  induction w generalizing t with
  | nil => simpa using (StackProg.Exec.loopFalse (test := before i d) (p := .act (move i j))
      (s := regs i j o base (d::s) t r) (by simp [before,regs]))
  | cons a w ih =>
    have ha : a ≠ d := by intro e; subst a; simp at hd
    have hw := ih (fun hm => hd (List.mem_cons_of_mem _ hm)) (a::t)
    have h := StackProg.Exec.loopTrue (test := before i d)
      (by simp [before,regs,ha]) (move_exec i j o hij base a (w ++ d::s) t r) hw
    simpa [List.append_assoc,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

/-- Detach the first delimiter-terminated field, including its delimiter, and
prefix it in forward order to the output stack. The scratch stack is cleared. -/
theorem cut_exec (i j o : K) (hij : i ≠ j) (hio : i ≠ o) (hjo : j ≠ o)
    (base : K → List Sym) (d : Sym) (w : List Sym) (hd : d ∉ w) (s r : List Sym) :
    (cut i j o d).Exec (regs i j o base (w ++ d::s) [] r)
      (regs i j o base s [] (w ++ d::r)) (6*w.length+8) := by
  have h := loop_exec i j o hij base d w hd s [] r
  simp only [List.append_nil] at h
  have p := move_exec i j o hij base d s w.reverse r
  let src := regs i j o base s (d::w.reverse) r
  have tr := stack_transfer j (fun k => decide (k=o)) src
  have res : transferStore j (fun k => decide (k=o)) src = regs i j o base s [] (w ++ d::r) := by
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> by_cases ho : k = o <;>
      simp_all [transferStore,regs,src,Ne.symm hij,List.append_assoc]
  rw [res] at tr
  have len : (src j).length = w.length+1 := by simp [src,regs,Ne.symm hij]
  rw [len] at tr
  have run := StackProg.Exec.seq h (StackProg.Exec.seq p tr)
  rw [show 6*w.length+8 = 3*w.length+1+1+(1+1+(3*(w.length+1)+1)) by omega]
  exact run

/-- Framed specification for composing extractions in an arbitrary store. -/
theorem cut_at (i j o : K) (hij : i ≠ j) (hio : i ≠ o) (hjo : j ≠ o)
    (st : K → List Sym) (d : Sym) (w : List Sym) (hd : d ∉ w) (s : List Sym)
    (hi : st i = w ++ d :: s) (hj : st j = []) :
    (cut i j o d).Exec st
      (Function.update (Function.update st i s) o (w ++ d :: st o)) (6*w.length+8) := by
  have h := cut_exec i j o hij hio hjo st d w hd s (st o)
  have e : regs i j o st (w ++ d :: s) [] (st o) = st := by
    funext k
    by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;> simp_all [regs]
  rw [e] at h
  convert h using 1
  funext k
  by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;>
    simp_all [regs,Function.update]

private theorem loop_missing (i j o : K) (hij : i ≠ j) (base : K → List Sym) (d : Sym)
    (w : List Sym) (hd : d ∉ w) (t r : List Sym) :
    (StackProg.loop (before i d) (.act (move i j))).Exec
      (regs i j o base w t r) (regs i j o base [] (w.reverse ++ t) r)
      (3*w.length+1) := by
  induction w generalizing t with
  | nil => simpa using (StackProg.Exec.loopFalse (test := before i d) (p := .act (move i j))
      (s := regs i j o base [] t r) (by simp [before,regs]))
  | cons a w ih =>
    have ha : a ≠ d := by intro e; subst a; simp at hd
    have hw := ih (fun hm => hd (List.mem_cons_of_mem _ hm)) (a::t)
    have h := StackProg.Exec.loopTrue (test := before i d)
      (by simp [before,regs,ha]) (move_exec i j o hij base a w t r) hw
    simpa [List.append_assoc,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h


/-- Without a delimiter the field extractor drains the whole input, with the
same linear bound. This covers malformed words in the Cook clock. -/
theorem missing_at (i j o : K) (hij : i ≠ j) (hio : i ≠ o) (hjo : j ≠ o)
    (st : K → List Sym) (d : Sym) (hd : d ∉ st i) (hj : st j = []) :
    (cut i j o d).Exec st (Function.update (Function.update st i []) o (st i ++ st o))
      (6*(st i).length+5) := by
  let w := st i
  let r := st o
  have scan := loop_missing i j o hij st d w hd [] r
  simp only [List.append_nil] at scan
  let mid := regs i j o st [] w.reverse r
  have nop : (StackProg.act (move i j)).Exec mid mid 1 := by
    convert StackProg.Exec.act (move i j) mid using 1
    funext k
    by_cases hi : k = i <;> by_cases h : k = j <;>
      simp_all [mid,regs,StackProg.applyAct,move,StackAct.apply]
  have tr := stack_transfer j (fun k => decide (k=o)) mid
  have len : (mid j).length = w.length := by simp [mid,regs,Ne.symm hij]
  rw [len] at tr
  have run := StackProg.Exec.seq scan (StackProg.Exec.seq nop tr)
  have init : regs i j o st w [] r = st := by
    funext k
    by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;> simp_all [regs,w,r]
  have fin : transferStore j (fun k => decide (k=o)) mid =
      Function.update (Function.update st i []) o (w ++ st o) := by
    funext k
    by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;>
      simp_all [transferStore,mid,regs,w,r,Function.update,Ne.symm hij]
  rw [init,fin] at run
  change (cut i j o d).Exec _ _ (6*w.length+5)
  rw [show 6*w.length+5 = 3*w.length+1+1+(1+1+(3*w.length+1)) by omega]
  exact run

end VHC.CutField


namespace VHC.StackFrame
open CookPvsNP
variable {L K A : Type}

/-- Run a stack program on the right register bank, preserving the left bank. -/
def right : StackProg K A → StackProg (L ⊕ K) A
  | .act f => .act fun h => Sum.elim (fun _ => .keep) (f (fun k => h (.inr k)))
  | .seq p q => .seq (right p) (right q)
  | .branch c p q => .branch (fun h => c (fun k => h (.inr k))) (right p) (right q)
  | .loop c p => .loop (fun h => c (fun k => h (.inr k))) (right p)

theorem right_exec (bank : L → List A) {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (run : p.Exec s t n) : (right p).Exec (Sum.elim bank s) (Sum.elim bank t) n := by
  induction run with
  | act f s =>
    let g := fun (h : L ⊕ K → Option A) => Sum.elim (fun _ : L => StackAct.keep) (f (fun k => h (.inr k)))
    change (StackProg.act g).Exec (Sum.elim bank s) (Sum.elim bank (StackProg.applyAct f s)) 1
    convert StackProg.Exec.act g (Sum.elim bank s) using 1
    funext j; cases j <;> rfl
  | seq _ _ ih jh => exact .seq ih jh
  | branchTrue h _ ih => exact .branchTrue h ih
  | branchFalse h _ ih => exact .branchFalse h ih
  | loopFalse h => exact .loopFalse h
  | loopTrue h _ _ ih jh => exact .loopTrue h ih jh

/-- Run a stack program on the left register bank, preserving the left bank. -/
def left : StackProg K A → StackProg (K ⊕ L) A
  | .act f => .act fun h => Sum.elim (f (fun k => h (.inl k))) (fun _ => .keep)
  | .seq p q => .seq (left p) (left q)
  | .branch c p q => .branch (fun h => c (fun k => h (.inl k))) (left p) (left q)
  | .loop c p => .loop (fun h => c (fun k => h (.inl k))) (left p)

theorem left_exec (bank : L → List A) {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (run : p.Exec s t n) : (left p).Exec (Sum.elim s bank) (Sum.elim t bank) n := by
  induction run with
  | act f s =>
    let g := fun (h : K ⊕ L → Option A) => Sum.elim (f (fun k => h (.inl k))) (fun _ : L => StackAct.keep)
    change (StackProg.act g).Exec (Sum.elim s bank) (Sum.elim (StackProg.applyAct f s) bank) 1
    convert StackProg.Exec.act g (Sum.elim s bank) using 1
    funext j; cases j <;> rfl
  | seq _ _ ih jh => exact .seq ih jh
  | branchTrue h _ ih => exact .branchTrue h ih
  | branchFalse h _ ih => exact .branchFalse h ih
  | loopFalse h => exact .loopFalse h
  | loopTrue h _ _ ih jh => exact .loopTrue h ih jh

theorem final_unique {K A : Type} {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (h : p.Exec s t n) : ∀ {u m}, p.Exec s u m → t = u := by
  induction h with
  | act => intro u m hu; cases hu; rfl
  | seq _ _ ih₁ ih₂ =>
    intro u m hu
    cases hu with
    | seq h₁ h₂ => cases ih₁ h₁; exact ih₂ h₂
  | branchTrue test _ ih =>
    intro u m hu
    cases hu with
    | branchTrue _ h => exact ih h
    | branchFalse bad _ => simp_all
  | branchFalse test _ ih =>
    intro u m hu
    cases hu with
    | branchTrue bad _ => simp_all
    | branchFalse _ h => exact ih h
  | loopFalse test =>
    intro u m hu
    cases hu with
    | loopFalse => rfl
    | loopTrue bad _ _ => simp_all
  | loopTrue test _ _ ih₁ ih₂ =>
    intro u m hu
    cases hu with
    | loopFalse bad => simp_all
    | loopTrue _ h₁ h₂ => cases ih₁ h₁; exact ih₂ h₂

end VHC.StackFrame


namespace VHC.CookScan
open CookPvsNP
variable {A Q : Type} [Fintype Q] (D : DFA A Q)

noncomputable abbrev machine : TM A := by
  classical
  exact {
    Q := Q ⊕ Bool
    q₀ := Sum.inl D.start
    qaccept := Sum.inr true
    qreject := Sum.inr false
    accept_ne_reject := by simp
    δ := fun q a => match q, a with
      | .inl p, some x => (.inl (D.step p x), some x, .right)
      | .inl p, none => (.inr (decide (p ∈ D.accept)), none, .right)
      | .inr b, t => (.inr b, t, .right)
  }

def cfg (q : Q) (left : List (Option A)) (xs : List A) :
    Cfg A (Q ⊕ Bool) :=
  ⟨.inl q, left, (xs.map some).headD none, (xs.map some).tail⟩

open Classical in
theorem scan (q : Q) (l : List (Option A)) (xs : List A) :
    ((machine D).run (xs.length + 1) (cfg q l xs)).state =
      Sum.inr (decide (D.evalFrom q xs ∈ D.accept)) := by
  classical
  induction xs generalizing q l with
  | nil => by_cases h : q ∈ D.accept <;> simp [cfg, TM.run, TM.step, TM.IsHalting, machine,h]
  | cons x xs ih =>
    unfold TM.run
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (machine D).step (cfg q l (x :: xs)) = cfg (D.step q x) (some x :: l) xs := by
      simp [TM.step, TM.IsHalting, cfg, machine]
    rw [e]
    exact ih (D.step q x) (some x :: l)

theorem stable {Γ : Type} (M : TM Γ) (c : Cfg Γ M.Q) (h : M.IsHalting c) (n : ℕ) :
    M.run n c = c := by
  apply Function.iterate_fixed
  simp [TM.step, h]

theorem acceptsAt {Γ : Type} (M : TM Γ) (x : List Γ) (t : ℕ) (h : M.HaltsWithin t x) :
    M.Accepts x ↔ (M.run t (M.init x)).state = M.qaccept := by
  refine ⟨?_, fun e => ⟨t,e⟩⟩
  rintro ⟨n,hn⟩
  rcases le_total n t with hnt | htn
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hnt
    rw [Nat.add_comm, TM.run, Function.iterate_add_apply]
    exact (congrArg Cfg.state (stable M _ (Or.inl hn) d)).trans hn
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le htn
    rw [Nat.add_comm, TM.run, Function.iterate_add_apply] at hn
    exact (congrArg Cfg.state (stable M _ h d)).symm.trans hn

theorem dfa_in_P [Fintype A] : (D.accepts : Lang A) ∈ P A := by
  classical
  refine ⟨A, inferInstance, Function.Embedding.refl A, machine D, 1, ?_, ?_⟩
  · intro w
    simp only [pow_one, Function.Embedding.coe_refl, List.map_id_fun]
    have hs := scan D D.start [] w
    change (machine D).IsHalting ((machine D).run (w.length + 1) (cfg D.start [] w))
    unfold TM.IsHalting
    rw [hs]
    by_cases h : D.evalFrom D.start w ∈ D.accept <;> simp [h, machine]
  · intro w
    simp only [Function.Embedding.coe_refl, List.map_id_fun]
    have hs := scan D D.start [] w
    change ((machine D).run (w.length + 1) ((machine D).init w)).state = _ at hs
    have hh : (machine D).HaltsWithin (w.length + 1) w := by
      unfold TM.HaltsWithin TM.IsHalting
      rw [hs]
      by_cases h : D.evalFrom D.start w ∈ D.accept <;> simp [h, machine]
    change D.evalFrom D.start w ∈ D.accept ↔ (machine D).Accepts w
    rw [acceptsAt _ _ _ hh, hs]
    change _ ↔ Sum.inr (α := Q) _ = .inr true
    simp

end VHC.CookScan


namespace VHC.CodeScan
open CookPvsNP
abbrev L := Lang Sym
def pref {α : Type} [Code α] (K : L) : L :=
  {s | ∃ (a : α) (t : List Sym), t ∈ K ∧ s = Code.code a ++ t}

-- A step either rejects, finishes the current field, or requests its next symbol.
abbrev Next (Q : Type) := Option (Option Q)
def rest {Q : Type} (D : Q → L → L) (r : Next Q) (K : L) : L :=
  match r with
  | none => ∅
  | some none => K
  | some (some q) => D q K

structure Reader (α : Type) [Code α] where
  Q : Type
  [fin : Fintype Q]
  start : Q
  step : Q → Sym → Next Q
  den : Q → L → L
  initial : ∀ K, den start K = pref (α := α) K
  empty : ∀ q K, [] ∉ den q K
  deriv : ∀ q a K s, a :: s ∈ den q K ↔ s ∈ rest den (step q a) K

attribute [instance] Reader.fin

private theorem nz : Code.code (0 : ℕ) = [Sym.stop] := rfl
private theorem ns (n : ℕ) : Code.code (n+1) = Sym.one :: Code.code n := by
  change List.replicate (n+1) Sym.one ++ [Sym.stop] = _
  rw [List.replicate_succ]; rfl

def natural : Reader ℕ where
  Q := Unit
  start := ()
  step _ a := match a with
    | .one => some (some ())
    | .stop => some none
    | _ => none
  den _ K := pref (α := ℕ) K
  initial _ := rfl
  empty _ K := by rintro ⟨n,t,_,h⟩; cases n <;> simp [nz,ns] at h
  deriv _ a K s := by
    constructor
    · rintro ⟨n,t,ht,h⟩
      cases n with
      | zero => simp [nz] at h; obtain ⟨rfl,rfl⟩ := h; exact ht
      | succ n => simp [ns] at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨n,t,ht,rfl⟩
    · cases a with
      | one => rintro ⟨n,t,ht,rfl⟩; exact ⟨n+1,t,ht,by simp [ns]⟩
      | stop => intro h; exact ⟨0,s,h,rfl⟩
      | cons | nil => exact False.elim

private def route {Q R : Type} (f : Q → R) (done_ : Next R) : Next Q → Next R
  | none => none
  | some none => done_
  | some (some q) => some (some (f q))

def pair {α β : Type} [Code α] [Code β] (p : Reader α) (r : Reader β) : Reader (α × β) where
  Q := p.Q ⊕ r.Q
  start := .inl p.start
  step q a := match q with
    | .inl i => route Sum.inl (some (some (.inr r.start))) (p.step i a)
    | .inr j => route Sum.inr (some none) (r.step j a)
  den q K := match q with
    | .inl i => p.den i (r.den r.start K)
    | .inr j => r.den j K
  initial K := by
    change p.den p.start (r.den r.start K) = _
    rw [p.initial,r.initial]
    ext s
    constructor
    · rintro ⟨a,_,⟨b,t,ht,rfl⟩,rfl⟩
      exact ⟨(a,b),t,ht,(List.append_assoc ..).symm⟩
    · rintro ⟨⟨a,b⟩,t,ht,rfl⟩
      exact ⟨a,_,⟨b,t,ht,rfl⟩,List.append_assoc ..⟩
  empty q K := by cases q with | inl i => exact p.empty _ _ | inr j => exact r.empty _ _
  deriv q a K s := by
    cases q with
    | inl i =>
      refine (p.deriv i a _ _).trans ?_
      rcases e : p.step i a with _ | (_ | j) <;> simp [e,route,rest]
    | inr i =>
      refine (r.deriv i a _ _).trans ?_
      rcases e : r.step i a with _ | (_ | j) <;> simp [e,route,rest]

private theorem ln {α : Type} [Code α] : Code.code ([] : List α) = [Sym.nil] := rfl
private theorem lc {α : Type} [Code α] (x : α) (xs : List α) :
    Code.code (x::xs) = Sym.cons :: (Code.code x ++ Code.code xs) := by
  change ((x::xs).flatMap _ ++ [Sym.nil]) = _
  simp [List.append_assoc]; rfl

def list {α : Type} [Code α] (p : Reader α) : Reader (List α) where
  Q := Option p.Q
  start := none
  step q a := match q with
    | some i => route some (some (some none)) (p.step i a)
    | none => match a with
      | .nil => some none
      | .cons => some (some (some p.start))
      | _ => none
  den q K := match q with
    | none => pref (α := List α) K
    | some i => p.den i (pref (α := List α) K)
  initial _ := rfl
  empty q K := by
    cases q with
    | some i => exact p.empty _ _
    | none => rintro ⟨xs,t,ht,h⟩; cases xs <;> simp [ln,lc] at h
  deriv q a K s := by
    cases q with
    | some i =>
      refine (p.deriv i a _ _).trans ?_
      rcases e : p.step i a with _ | (_ | j) <;> simp [e,route,rest]
    | none =>
      constructor
      · rintro ⟨xs,t,ht,h⟩
        cases xs with
        | nil => simp [ln] at h; obtain ⟨rfl,rfl⟩ := h; exact ht
        | cons x xs =>
          simp [lc,List.append_assoc] at h
          obtain ⟨rfl,rfl⟩ := h
          change _ ∈ p.den p.start _
          rw [p.initial]
          exact ⟨x,_,⟨xs,t,ht,rfl⟩,rfl⟩
      · cases a with
        | nil => intro h; exact ⟨[],s,h,rfl⟩
        | cons =>
          change s ∈ p.den p.start _ → _
          rw [p.initial]
          rintro ⟨x,_,⟨xs,t,ht,rfl⟩,rfl⟩
          exact ⟨x::xs,t,ht,by simp [lc,List.append_assoc]⟩
        | one | stop => exact False.elim

def dfa {α : Type} [Code α] (p : Reader α) : DFA Sym (Next p.Q) where
  start := some (some p.start)
  step q a := match q with
    | some (some i) => p.step i a
    | _ => none
  accept := {some none}

theorem dfa_codes {α : Type} [Code α] (p : Reader α) :
    Set.range (Code.code (α := α)) = ((dfa p).accepts : Lang Sym) := by
  let D := dfa p
  have spec (s : List Sym) (q : Next p.Q) :
      D.evalFrom q s ∈ D.accept ↔ s ∈ rest p.den q {[]} := by
    induction s generalizing q with
    | nil =>
      rcases q with _ | (_ | i) <;> simp [D,dfa,rest,p.empty]
    | cons a s ih =>
      rw [DFA.evalFrom_cons,ih]
      rcases q with _ | (_ | i)
      · simp [D,dfa,rest]
      · simp [D,dfa,rest]
      · exact (p.deriv i a _ _).symm
  have eqn : Set.range (Code.code (α := α)) = (D.accepts : Lang Sym) := by
    ext s
    change (∃ x, Code.code x = s) ↔ D.evalFrom (some (some p.start)) s ∈ D.accept
    rw [spec]
    change _ ↔ s ∈ p.den p.start _
    rw [p.initial]
    simp [pref,eq_comm]
  exact eqn

theorem codes_in_P {α : Type} [Code α] (p : Reader α) :
    Set.range (Code.code (α := α)) ∈ P Sym := by
  rw [dfa_codes p]
  exact CookScan.dfa_in_P _

/-- Type-directed compilation for the schemas used by the election reductions. -/
class HasReader (α : Type) [Code α] where
  reader : Reader α

instance : HasReader ℕ := ⟨natural⟩
instance {α β : Type} [Code α] [Code β] [HasReader α] [HasReader β] : HasReader (α × β) :=
  ⟨pair HasReader.reader HasReader.reader⟩
instance {α : Type} [Code α] [HasReader α] : HasReader (List α) := ⟨list HasReader.reader⟩

theorem validCodes {α : Type} [Code α] [HasReader α] :
    Set.range (Code.code (α := α)) ∈ P Sym := codes_in_P HasReader.reader

theorem memberAddCodes :
    Set.range (Code.code (α := List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ)) ∈ P Sym :=
  validCodes

end VHC.CodeScan


namespace VHC.StackGuard
open CookPvsNP
variable {K Q : Type} [DecidableEq K] [DecidableEq Q]

abbrev Bank (Q : Type) := Option Q
abbrev Key (Q K : Type) := Bank Q ⊕ K
private abbrev rev : Key Q K := .inl none
private abbrev mark (q : Q) : Key Q K := .inl (some q)

private def bank (q : Q) (r : List Sym) : Bank Q → List Sym
  | none => r
  | some j => if j = q then [.one] else []

private def config (i : K) (q : Q) (r s : List Sym) : Key Q K → List Sym :=
  Sum.elim (bank q r) (fun j => if j = i then s else [])

private noncomputable def advance (D : DFA Sym Q) (i : K) (h : Key Q K → Option Sym) :
    Key Q K → StackAct Sym := by
  classical
  exact fun j => match j with
    | .inr x => if x = i then .pop else .keep
    | .inl none => match h (.inr i) with | some a => .push a | none => .keep
    | .inl (some t) =>
      if ∃ q a, h (mark q) = some .one ∧ h (.inr i) = some a ∧ D.step q a = t then
        if (h (mark t)).isSome then .keep else .push .one
      else .pop

private theorem advance_exec (D : DFA Sym Q) (i : K) (q : Q) (a : Sym) (s r : List Sym) :
    (StackProg.act (advance D i)).Exec (config i q r (a::s)) (config i (D.step q a) (a::r) s) 1 := by
  classical
  convert StackProg.Exec.act (advance D i) (config i q r (a::s)) using 1
  funext j
  rcases j with (_ | t) | x
  · simp [StackProg.applyAct,advance,config,bank,StackAct.apply]
  · have transition : (∃ q' a', ((config i q r (a::s)) (mark q')).head? = some .one ∧
        ((config i q r (a::s)) (.inr i)).head? = some a' ∧ D.step q' a' = t) ↔ D.step q a = t := by
      simp [config,bank,mark,apply_ite]
    simp only [StackProg.applyAct,advance,transition]
    by_cases new : D.step q a = t
    · rw [if_pos new]
      subst t
      by_cases old : D.step q a = q <;> simp [config,bank,mark,StackAct.apply,old]
    · rw [if_neg new]
      by_cases old : t = q <;> simp only [config,bank,Sum.elim_inl,if_neg (Ne.symm new),StackAct.apply] <;> simp [old]
  · by_cases h : x = i <;> simp [StackProg.applyAct,config,advance,h,StackAct.apply]

private noncomputable def scan (D : DFA Sym Q) (i : K) : StackProg (Key Q K) Sym :=
  .loop (fun h => (h (.inr i)).isSome) (.act (advance D i))

private theorem scan_exec (D : DFA Sym Q) (i : K) (s : List Sym) (q : Q) (r : List Sym) :
    (scan D i).Exec (config i q r s) (config i (D.evalFrom q s) (s.reverse ++ r) []) (3*s.length+1) := by
  induction s generalizing q r with
  | nil =>
    simpa [scan] using (StackProg.Exec.loopFalse (p := .act (advance D i))
      (test := fun h => (h (.inr i)).isSome) (s := config i q r []) (by simp [config]))
  | cons a s ih =>
    have h := StackProg.Exec.loopTrue (test := fun h : Key Q K → Option Sym => (h (.inr i)).isSome)
      (by simp [config]) (advance_exec D i q a s r) (ih (D.step q a) (a::r))
    simpa [scan,DFA.evalFrom_cons,List.append_assoc,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h



private noncomputable def accepts (D : DFA Sym Q) (h : Key Q K → Option Sym) : Bool := by
  classical
  exact decide (∃ q ∈ D.accept, h (mark q) = some .one)

private noncomputable def wrapper (D : DFA Sym Q) (i : K) (p : StackProg K Sym) :
    StackProg (Key Q K) Sym :=
  .seq (pushProg (mark D.start) .one) <| .seq (scan D i) <|
    .seq (transferProg rev (fun j => decide (j = .inr i))) <|
    .branch (accepts D) (StackFrame.right p) (.act (fun _ _ => .keep))

private def start (i : K) (w : List Sym) (j : K) := if j = i then w else []

/-- A polynomial source clock is required only on the DFA language.
The compiled Cook machine halts on all strings and returns the empty word
outside that language. -/
theorem guarded_polytime [Fintype K] [Fintype Q] (D : DFA Sym Q) (i o : K) (hio : o ≠ i)
    (p : StackProg K Sym) (f : List Sym → List Sym) (C d : ℕ)
    (spec : ∀ w ∈ D.accepts, ∃ t n, p.Exec (start i w) t n ∧ t o = f w ∧
      n ≤ C*(w.length+1)^d) :
    ∃ g : List Sym → List Sym, PolyTimeComputable g ∧
      (∀ w ∈ D.accepts, g w = f w) ∧ (∀ w ∉ D.accepts, g w = []) := by
  classical
  let g := fun w => if w ∈ D.accepts then f w else []
  refine ⟨g,?_,fun w hw => if_pos hw,fun w hw => if_neg hw⟩
  obtain ⟨e,he⟩ := polynomial_absorb (C+6) (d+1) 10
  apply stack_program_polytime (wrapper D i p) (.inr i) (.inr o) g e
  intro w
  let init := fun j : Key Q K => if j = .inr i then w else []
  let q := D.evalFrom D.start w
  let bank' := bank q []
  let ready := config i q [] w
  have prep := (stack_basic_macros (mark D.start) init).1 Sym.one
  have ep : Function.update init (mark D.start) (.one :: init (mark D.start)) =
      config i D.start [] w := by
    funext j; rcases j with (_ | j) | j
    · rfl
    · by_cases h : j = D.start <;> simp [config,bank,init,mark,Function.update,h]
    · simp [config,init,mark,Function.update]
  rw [ep] at prep
  have sc := scan_exec D i w D.start []
  simp only [List.append_nil] at sc
  let mid := config i q w.reverse []
  have tr := stack_transfer rev (fun j : Key Q K => decide (j = .inr i)) mid
  have et : transferStore rev (fun j : Key Q K => decide (j = .inr i)) mid = ready := by
    funext j; rcases j with (_ | j) | j
    · rfl
    · rfl
    · by_cases h : j = i <;> simp [mid,ready,config,bank,transferStore,rev,h]
  rw [et,show (mid rev).length = w.length by simp [mid,config,rev,bank]] at tr
  have acc : accepts D (fun j => (ready j).head?) = true ↔ w ∈ D.accepts := by
    change _ ↔ q ∈ D.accept
    simp [accepts,ready,config,bank,mark,apply_ite]
  have pow1 : w.length+1 ≤ (w.length+1)^(d+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < w.length+1) (by omega : 1 ≤ d+1)
  have powd := Nat.pow_le_pow_right (by omega : 0 < w.length+1) (by omega : d ≤ d+1)
  have bound (n : ℕ) (hn : n ≤ C*(w.length+1)^d+1) :
      1+1+(3*w.length+1+1+(3*w.length+1+1+(1+n))) ≤ w.length^e+e := by
    apply le_trans _ (he w.length)
    have hm := Nat.mul_le_mul_left C powd
    rw [Nat.add_mul] <;> omega
  by_cases h : w ∈ D.accepts
  · obtain ⟨t,n,run,out,hn⟩ := spec w h
    have lifted := StackFrame.right_exec bank' run
    have br : (StackProg.branch (accepts D) (StackFrame.right p) (.act (fun _ _ => .keep))).Exec
        ready (Sum.elim bank' t) (1+n) := .branchTrue (acc.mpr h) lifted
    exact ⟨_,_,bound n (by omega),.seq prep (.seq sc (.seq tr br)),by simp [g,h,out]⟩
  · have br : (StackProg.branch (accepts D) (StackFrame.right p) (.act (fun _ _ => .keep))).Exec
        ready ready 2 := .branchFalse (by
          cases e : accepts D (fun j => (ready j).head?) with
          | false => rfl
          | true => exact False.elim (h (acc.mp e))) (StackProg.Exec.act _ ready)
    exact ⟨_,_,bound 1 (by omega),.seq prep (.seq sc (.seq tr br)),by simp [g,h,ready,config,hio]⟩

theorem compile_codes {α : Type} [Code α] [CodeScan.HasReader α] [Fintype K]
    (i o : K) (hio : o ≠ i) (p : StackProg K Sym) (out : α → List Sym) (C d : ℕ)
    (spec : ∀ x : α, ∃ t n, p.Exec (fun j => if j = i then Code.code x else []) t n ∧
      t o = out x ∧ n ≤ C*((Code.code x).length+1)^d) :
    ∃ g : List Sym → List Sym, PolyTimeComputable g ∧
      (∀ x, g (Code.code x) = out x) ∧ (∀ w, (¬ ∃ x : α, w = Code.code x) → g w = []) := by
  classical
  let D := CodeScan.dfa (CodeScan.HasReader.reader (α := α))
  have mem (w : List Sym) : w ∈ D.accepts ↔ ∃ x : α, Code.code x = w := by
    rw [← CodeScan.dfa_codes]; rfl
  let f := fun w => if h : ∃ x : α, Code.code x = w then out h.choose else []
  have correct (x : α) : f (Code.code x) = out x := by
    have hx : ∃ y : α, Code.code y = Code.code x := ⟨x,rfl⟩
    simp only [f,dif_pos hx]
    obtain ⟨t,n,hr,ho,_⟩ := spec hx.choose
    obtain ⟨t',n',hr',ho',_⟩ := spec x
    rw [hx.choose_spec] at hr
    rw [← ho,← ho',StackFrame.final_unique hr hr']
  obtain ⟨g,hp,yes,no⟩ := guarded_polytime D i o hio p f C d (by
    intro w hw
    obtain ⟨x,rfl⟩ := (mem w).mp hw
    rw [correct]
    obtain ⟨t,n,run,ho,ht⟩ := spec x
    refine ⟨t,n,?_,ho,ht⟩
    convert run using 1
    funext j; by_cases h : j = i <;> simp [start,h])
  refine ⟨g,hp,fun x => (yes _ ((mem _).mpr ⟨x,rfl⟩)).trans (correct x),?_⟩
  intro w hw
  apply no w
  intro hc
  obtain ⟨x,hx⟩ := (mem w).mp hc
  exact hw ⟨x,hx.symm⟩

end VHC.StackGuard


namespace VHC.PrefersCode
open CookPvsNP
abbrev Side := MemberScan.Key Unit
abbrev K := Side ⊕ (Side ⊕ PrefersScan.Cell)
abbrev input : K := .inl (.inl .input)
abbrev out : K := .inl (.inr ())
private abbrev tmp : K := .inl (.inl .scratch)
private abbrev leftKey : K := .inl (.inl .key)
private abbrev rightKey : K := .inr (.inl (.inl .key))
private abbrev rightInp : K := .inr (.inl (.inl .input))
private abbrev leftBits : K := .inl (.inl .output)
private abbrev rightBits : K := .inr (.inl (.inl .output))
private abbrev leftDest : K := .inr (.inr .leftMask)
private abbrev rightDest : K := .inr (.inr .rightMask)
private def side (w q f : List Sym) : Side → List Sym := MemberScan.state (fun _ => []) w q [] f
private def banks (l r : Side → List Sym) (p : PrefersScan.Cell → List Sym) : K → List Sym :=
  Sum.elim l (Sum.elim r p)
private def answer (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=out then .push (if (h (.inr (.inr .wins))).isSome then .one else .stop) else .keep

def machine : StackProg K Sym :=
  .seq (CutField.cut input tmp leftKey .stop) <| .seq (CutField.cut input tmp rightKey .stop) <|
  .seq (copyProg input rightInp tmp) <| .seq (StackFrame.left MemberScan.loop) <|
  .seq (StackFrame.right (StackFrame.left MemberScan.loop)) <| .seq (copyProg leftBits leftDest tmp) <|
  .seq (copyProg rightBits rightDest tmp) <| .seq (StackFrame.right (StackFrame.right PrefersScan.scan)) (.act answer)

theorem run (a b : ℕ) (xs : List ℕ) :
    let w := Code.code (a,b,xs)
    ∃ d n, machine.Exec (fun j => if j=input then w else []) d n ∧
      d out=[if Prefers xs a b then Sym.one else .stop] ∧ n≤150*(w.length+1)^2 := by
  intro w
  let P := PrefersScan.state [] [] false false
  let blank := side [] [] []
  let init := banks (side w [] []) blank P
  let rest := Code.code b ++ Code.code xs
  let ad := List.replicate a Sym.one
  let bd := List.replicate b Sym.one
  have ca := CutField.cut_at input tmp leftKey (by decide) (by decide) (by decide) init .stop ad (by simp [ad]) rest
    (by change (ad++[Sym.stop])++rest=_; simp) rfl
  let mid := banks (side rest (Code.code a) []) blank P
  have ea : Function.update (Function.update init input rest) leftKey (ad++ .stop :: init leftKey)=mid := by
    funext j; rcases j with (j|j)|j; · cases j <;> rfl
    · rfl
    · rfl
  rw [ea] at ca
  have cb := CutField.cut_at input tmp rightKey (by decide) (by decide) (by decide) mid .stop bd (by simp [bd]) (Code.code xs)
    (by change (bd++[Sym.stop])++Code.code xs=_; simp) rfl
  let l := side (Code.code xs) (Code.code a) []
  let r := side (Code.code xs) (Code.code b) []
  let before := banks l (side [] (Code.code b) []) P
  have eb : Function.update (Function.update mid input (Code.code xs)) rightKey (bd++ .stop :: mid rightKey)=before := by
    funext j; rcases j with (j|j)|((j|j)|j) <;> cases j <;> rfl
  rw [eb] at cb
  have cp := stack_copy input rightInp tmp (by decide) (by decide) (by decide) before rfl
  have ep : Function.update before rightInp (before input ++ before rightInp) = banks l r P := by
    funext j; rcases j with (j|j)|((j|j)|j) <;> cases j <;> first | rfl | exact List.append_nil _
  rw [ep] at cp
  let mask := fun u => (xs.map (MemberScan.bit u)).reverse
  let L := side [.nil] (Code.code a) (mask a)
  let R := side [.nil] (Code.code b) (mask b)
  obtain ⟨u,hu,lr⟩ := MemberScan.vertexTests (fun _ : Unit => []) xs a [] []
  obtain ⟨v,hv,rr⟩ := MemberScan.vertexTests (fun _ : Unit => []) xs b [] []
  simp only [List.append_nil] at lr rr
  have left := StackFrame.left_exec (Sum.elim r P) lr
  have right := StackFrame.right_exec L (StackFrame.left_exec P rr)
  let s := banks L R P
  have cl := stack_copy leftBits leftDest tmp (by decide) (by decide) (by decide) s rfl
  let s' := banks L R (PrefersScan.state (mask a) [] false false)
  have el : Function.update s leftDest (s leftBits ++ s leftDest) = s' := by
    funext j; rcases j with j|(j|j); · rfl
    · rfl
    · cases j <;> first | rfl | exact List.append_nil _
  rw [el] at cl
  have cr := stack_copy rightBits rightDest tmp (by decide) (by decide) (by decide) s' rfl
  have er : Function.update s' rightDest (s' rightBits ++ s' rightDest) =
      banks L R (PrefersScan.state (mask a) (mask b) false false) := by
    funext j; rcases j with j|(j|j); · rfl
    · rfl
    · cases j <;> first | rfl | exact List.append_nil _
  rw [er] at cr
  have ord := PrefersScan.run a b xs.reverse []
  simp only [List.map_reverse,List.reverse_reverse,List.append_nil,List.length_reverse,List.not_mem_nil,
    decide_false,show decide (Prefers [] a b)=false by simp [Prefers]] at ord
  have lift := StackFrame.right_exec L (StackFrame.right_exec R ord)
  let final := banks L R (PrefersScan.state [] [] (decide (b∈xs)) (decide (Prefers xs a b)))
  have endStep := StackProg.Exec.act answer final
  have eq : init = fun j => if j=input then w else [] := by
    funext j; rcases j with (j|j)|((j|j)|j) <;> cases j <;> rfl
  rw [eq] at ca
  have all := StackProg.Exec.seq ca (.seq cb (.seq cp (.seq left (.seq right (.seq cl (.seq cr (.seq lift endStep)))))))
  refine ⟨_,_,all,?_,?_⟩
  · change [if (final (.inr (.inr .wins))).head?.isSome then _ else _] = _
    change [if ((PrefersScan.state [] [] (decide (b∈xs)) (decide (Prefers xs a b))) .wins).head?.isSome then _ else _] = _
    simp
  · let M := w.length+1
    have size : M=a+b+(Code.code xs).length+3 := by
      change (Code.code a ++ (Code.code b ++ Code.code xs)).length+1=_; simp [Code.code] <;> omega
    have counts (l : List ℕ) : l.sum+l.length ≤ (Code.code l).length := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        have eq : Code.code (x::xs)=Sym.cons::(Code.code x++Code.code xs) := by simp [Code.code,List.append_assoc]
        rw [eq]; simp only [List.sum_cons,List.length_cons,List.length_append]; have hh : (Code.code x).length=x+1 := by simp [Code.code]
        omega
    have small := counts xs
    have am := Nat.mul_le_mul (show 9*a+28≤37*M by omega) (show xs.length≤M by omega)
    have bm := Nat.mul_le_mul (show 9*b+28≤37*M by omega) (show xs.length≤M by omega)
    have mono : M≤M^2 := by simpa using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤2)
    rw [Nat.mul_assoc,← pow_two] at am bm
    have ll : (s leftBits).length=xs.length := by change (mask a).length=_; simp [mask]
    have rl : (s' rightBits).length=xs.length := by change (mask b).length=_; simp [mask]
    change 6*ad.length+8+1+(6*bd.length+8+1+(6*(Code.code xs).length+3+1+(u+1+(v+1+
      (6*(s leftBits).length+3+1+(6*(s' rightBits).length+3+1+(3*xs.length+1+1+1))))))) ≤ 150*M^2
    rw [ll,rl]; simp only [ad,bd,List.length_replicate] <;> omega

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × ℕ × List ℕ, f (Code.code x)=[if Prefers x.2.2 x.1 x.2.1 then .one else .stop]) ∧
    ∀ w, (¬∃ x : ℕ × ℕ × List ℕ, w=Code.code x) → f w=[] :=
  StackGuard.compile_codes input out (by decide) machine _ 150 2 (fun ⟨a,b,xs⟩ => run a b xs)

end VHC.PrefersCode


namespace VHC.GateOutput
open CookPvsNP YoungControl
variable {K : Type} [DecidableEq K]

inductive Part (K : Type) where
  | symbol (a : Sym)
  | field (j : K)

def word (st : K → List Sym) : Part K → List Sym
  | .symbol a => [a]
  | .field j => st j

def build (out tmp : K) : List (Part K) → StackProg K Sym
  | [] => .act fun _ _ => .keep
  | .symbol a :: xs => .seq (build out tmp xs) (pushProg out a)
  | .field j :: xs => .seq (build out tmp xs) (copyProg j out tmp)

def safe (out tmp : K) : Part K → Prop
  | .symbol _ => True
  | .field j => j ≠ out ∧ j ≠ tmp

theorem build_exec (out tmp : K) (hot : out ≠ tmp) (xs : List (Part K)) (st : K → List Sym)
    (ht : st tmp = []) (legal : ∀ x ∈ xs, safe out tmp x) :
    ∃ n ≤ 6*(xs.flatMap (word st)).length + 4*xs.length + 1,
      (build out tmp xs).Exec st
        (Function.update st out (xs.flatMap (word st) ++ st out)) n := by
  induction xs with
  | nil =>
    refine ⟨1,by simp,?_⟩
    have h : (StackProg.act fun (_ : K → Option Sym) (_ : K) => StackAct.keep).Exec st st 1 :=
      StackProg.Exec.act _ st
    simpa [build] using h
  | cons x xs ih =>
    obtain ⟨n,hn,h⟩ := ih (fun y hy => legal y (List.mem_cons_of_mem _ hy))
    let t := Function.update st out (xs.flatMap (word st) ++ st out)
    have ht' : t tmp = [] := by simp [t,Ne.symm hot,ht]
    cases x with
    | symbol a =>
      have put := (stack_basic_macros out t).1 a
      have run := StackProg.Exec.seq h put
      refine ⟨n+1+1,by simp [word,Nat.mul_add] at * <;> omega,?_⟩
      simpa [build,t,word,Function.update_idem] using run
    | field j =>
      have hj := legal (.field j) (by simp)
      obtain ⟨hjo,hjt⟩ := hj
      have cp := stack_copy j out tmp hjo hjt hot t ht'
      have run := StackProg.Exec.seq h cp
      refine ⟨n+1+(6*(t j).length+3),by simp [word,t,hjo,Nat.mul_add] at * <;> omega,?_⟩
      simpa [build,t,word,hjo,List.append_assoc,Function.update_idem] using run

open Part in
def gateRecipe (v u edges k p a : K) : List (Part K) :=
  [symbol .cons,field a,symbol .cons,symbol .one,field a,field v,field u,
   symbol .cons,field a,symbol .one,field a,symbol .cons,field a,field p,field edges,
   field k,field a]

theorem gateRecipe_word (V U : List ℕ) (E : List (ℕ × ℕ)) (k p a : ℕ)
    (v u edges budget pref fresh : K) (st : K → List Sym)
    (hv : st v = Code.code V) (hu : st u = Code.code U) (he : st edges = Code.code E)
    (hk : st budget = Code.code k) (hp : st pref = Code.code p) (ha : st fresh = Code.code a) :
    (gateRecipe v u edges budget pref fresh).flatMap (word st) =
      Code.code (a::(a+1)::V,U,(a,a+1)::(a,p)::E,k,a) := by
  have natSucc : Code.code (a+1) = Sym.one :: Code.code a := by
    change List.replicate (a+1) Sym.one ++ [.stop] = .one :: (List.replicate a .one ++ [.stop])
    simp [List.replicate_succ]
  have enc {T : Type} [Code T] (x : T) (xs : List T) :
      Code.code (x::xs) = Sym.cons :: Code.code x ++ Code.code xs := by
    change ((x::xs).flatMap (fun y => Sym.cons :: Code.code y) ++ [Sym.nil]) = _
    simp [Code.code,List.append_assoc]
  have pair {T S : Type} [Code T] [Code S] (x : T) (y : S) : Code.code (x,y) = Code.code x ++ Code.code y := rfl
  simp [gateRecipe,word,hv,hu,he,hk,hp,ha,pair,enc,natSucc,List.append_assoc]

end VHC.GateOutput


namespace VHC.StackReset
open CookPvsNP
variable {K A : Type}

theorem stack_length {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (run : p.Exec s t n) (j : K) : (t j).length ≤ (s j).length+n := by
  induction run with
  | act f s =>
    unfold StackProg.applyAct
    cases f (fun k => (s k).head?) j <;> simp [StackAct.apply] <;> omega
  | seq _ _ ih jh => omega
  | branchTrue _ _ ih => omega
  | branchFalse _ _ ih => omega
  | loopFalse _ => omega
  | loopTrue _ _ _ ih jh => omega

variable [Fintype K] [DecidableEq K]
private noncomputable def more (o : K) (h : K → Option A) : Bool := by
  classical exact decide (∃ j, j ≠ o ∧ (h j).isSome)
private def discard (o : K) (_ : K → Option A) (j : K) : StackAct A :=
  if j=o then .keep else .pop
noncomputable def reset (o : K) : StackProg K A := .loop (more o) (.act (discard o))
def saved (o : K) (acc : List A) (j : K) := if j=o then acc else []

theorem reset_exec (o : K) (m : ℕ) (s : K → List A) (h : ∀ j, j ≠ o → (s j).length ≤ m) :
    ∃ t ≤ 3*m+1, (reset o).Exec s (saved o (s o)) t := by
  classical
  induction m generalizing s with
  | zero =>
    have empty (j) (hj : j ≠ o) : s j = [] := List.length_eq_zero_iff.mp (by have := h j hj <;> omega)
    have e : s = saved o (s o) := by funext j; by_cases hj : j=o <;> simp_all [saved]
    have idle : ¬ ∃ j, j ≠ o ∧ ((s j).head?).isSome := by
      rintro ⟨j,hj,hactive⟩
      simp [empty j hj] at hactive
    exact ⟨1,by omega,by rw [← e]; exact .loopFalse (by simpa [more] using idle)⟩
  | succ m ih =>
    by_cases active : ∃ j, j ≠ o ∧ ((s j).head?).isSome
    · let next := StackProg.applyAct (discard o) s
      have keep : next o = s o := by simp [next,StackProg.applyAct,discard,StackAct.apply]
      have bound (j) (hj : j ≠ o) : (next j).length ≤ m := by
        have := h j hj
        simp [next,StackProg.applyAct,discard,hj,StackAct.apply] <;> omega
      obtain ⟨n,hn,q⟩ := ih next bound
      rw [keep] at q
      exact ⟨1+1+1+n,by omega,.loopTrue (by simpa [more] using active) (StackProg.Exec.act _ _) q⟩
    · have e : saved o (s o) = s := by
        funext j; by_cases hj : j=o
        · simp [saved,hj]
        · simp only [saved,if_neg hj]
          cases eq : s j with
          | nil => rfl
          | cons a l => exact False.elim (active ⟨j,hj,by simp [eq]⟩)
      rw [e]
      exact ⟨1,by omega,.loopFalse (by simpa [more] using active)⟩

/-- A transducer returning a suffix-extended output can be reused on the next
item with every work register empty. Cleanup time is independent of the output
stack's size. -/
theorem exec_then_reset (o : K) {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (run : p.Exec s t n) (M : ℕ) (small : ∀ j, j ≠ o → (s j).length ≤ M) :
    ∃ k ≤ 4*n+3*M+2, (p.seq (reset o)).Exec s (saved o (t o)) k := by
  obtain ⟨k,hk,done⟩ := reset_exec o (M+n) t (fun j hj => (stack_length run j).trans (by have := small j hj <;> omega))
  exact ⟨n+1+k,by omega,.seq run done⟩

end VHC.StackReset


namespace VHC.MarginCount
open CookPvsNP
inductive Outer where | src | akey | bkey | ballot | tmp | count
  deriving DecidableEq
open Outer
instance : Fintype Outer where
  elems := {src,akey,bkey,ballot,tmp,count}
  complete := by intro j; cases j <;> simp
abbrev K := Outer ⊕ PrefersCode.K
abbrev i : K := .inl src
private abbrev j : K := .inl tmp
private abbrev row : K := .inl ballot
abbrev ctr : K := .inl count
private abbrev input : K := .inr PrefersCode.input
private abbrev flag : K := .inr PrefersCode.out
private def bank (w a b r c : List Sym) : Outer → List Sym
  | .src => w | .akey => a | .bkey => b | .ballot => r | .tmp => [] | .count => c
def st (w a b r c : List Sym) : K → List Sym := Sum.elim (bank w a b r c) (fun _ => [])
private def parts : List (GateOutput.Part K) := [.field (.inl akey),.field (.inl bkey),.field row]
private def tick (h : K → Option Sym) (k : K) : StackAct Sym :=
  if k=flag then .pop else if k=ctr ∧ h flag=some .one then .push .one else .keep
noncomputable def step : StackProg K Sym :=
  .seq (popProg i) <| .seq (CutField.cut i j row .nil) <| .seq (GateOutput.build input j parts) <|
  .seq (StackFrame.right (PrefersCode.machine.seq (StackReset.reset PrefersCode.out))) <|
  .seq (.act tick) (transferProg row (fun _ => false))

theorem one (a b : ℕ) (L : List ℕ) (tail : List Sym) (c M : ℕ)
    (hw : (Code.code (a,b,L)).length+1 ≤ M) :
    ∃ n ≤ 700*M^2, step.Exec
      (st (.cons :: (Code.code L ++ tail)) (Code.code a) (Code.code b) [] (Code.code c))
      (st tail (Code.code a) (Code.code b) [] (Code.code (if Prefers L a b then c+1 else c))) n := by
  let p := L.flatMap (fun x => Sym.cons :: Code.code x)
  let w := Code.code (a,b,L)
  let S := fun s r => st s (Code.code a) (Code.code b) r (Code.code c)
  let ist := S (.cons :: (Code.code L ++ tail)) []
  have pop := (stack_basic_macros i ist).2.1
  have eq : Function.update ist i (ist i).tail = S (Code.code L ++ tail) [] := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [eq] at pop
  have cut := CutField.cut_at i j row (by decide) (by decide) (by decide) (S (Code.code L ++ tail) []) .nil p
    (by simp [p,Code.code]) tail (by change (p++[Sym.nil])++tail=_; simp) rfl
  let mid := S tail (Code.code L)
  have ec : Function.update (Function.update (S (Code.code L ++ tail) []) i tail) row (p++ .nil :: S (Code.code L ++ tail) [] row)=mid := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [ec] at cut
  obtain ⟨m,hm,build⟩ := GateOutput.build_exec input j (by decide) parts mid rfl (by
    intro x h; simp [parts] at h; rcases h with rfl|rfl|rfl <;> simp [GateOutput.safe,input,j,row])
  have word : parts.flatMap (GateOutput.word mid)=w := by
    change Code.code a ++ (Code.code b ++ (Code.code L ++ [])) = _; simp [w,Code.code]
  rw [word,show mid input=[] by rfl,List.append_nil] at build
  let ext := bank tail (Code.code a) (Code.code b) (Code.code L) (Code.code c)
  have initial : Function.update mid input w = Sum.elim ext (fun k => if k=PrefersCode.input then w else []) := by
    funext k; rcases k with k|k; · rfl
    by_cases h : k=PrefersCode.input
    · subst k; rfl
    · have hh : (Sum.inr k : K) ≠ input := fun e => h (Sum.inr.inj e)
      rw [Function.update_of_ne hh]; change [] = (if k=PrefersCode.input then w else []); rw [if_neg h]
  rw [initial] at build
  obtain ⟨dst,n,check,ans,hn⟩ := PrefersCode.run a b L
  obtain ⟨k,hk,r⟩ := StackReset.exec_then_reset PrefersCode.out check M (by
    intro z hz; split <;> first | omega | simp)
  rw [ans] at r
  have worker := StackFrame.right_exec ext r
  let res := if Prefers L a b then Sym.one else .stop
  let done := Sum.elim ext (StackReset.saved PrefersCode.out [res])
  let post := st tail (Code.code a) (Code.code b) (Code.code L) (Code.code (if Prefers L a b then c+1 else c))
  have ticked : (StackProg.act tick).Exec done post 1 := by
    have eqt : StackProg.applyAct tick done = post := by
      funext z; rcases z with z|z
      · cases z <;> by_cases h : Prefers L a b <;> simp [tick,done,post,ext,flag,ctr,st,bank,res,StackProg.applyAct,StackAct.apply,h,StackReset.saved,Code.code,List.replicate_succ]
      · by_cases h : z=PrefersCode.out
        · subst z; rfl
        · have hh : (Sum.inr z : K) ≠ flag := fun e => h (Sum.inr.inj e)
          simp only [StackProg.applyAct,tick,if_neg hh,ctr,reduceCtorEq,false_and,if_false,StackAct.apply]
          change StackReset.saved PrefersCode.out [res] z = []; exact if_neg h
    rw [← eqt]; exact StackProg.Exec.act _ _
  have clear := stack_transfer row (fun _ : K => false) post
  have eqr : transferStore row (fun _ => false) post = st tail (Code.code a) (Code.code b) []
      (Code.code (if Prefers L a b then c+1 else c)) := by
    funext z; rcases z with z|z; · cases z <;> rfl
    rfl
  rw [eqr] at clear
  have all := StackProg.Exec.seq pop (.seq cut (.seq build (.seq worker (.seq ticked clear))))
  refine ⟨_,?_,all⟩
  rw [word] at hm
  change m≤6*w.length+4*3+1 at hm
  have h := hn.trans (Nat.mul_le_mul_left 150 (Nat.pow_le_pow_left hw 2))
  have ls : (Code.code L).length = p.length+1 := by change (p++[Sym.nil]).length=_; simp
  have le : (Code.code L).length≤w.length := by change _ ≤ (Code.code a ++ (Code.code b ++ Code.code L)).length; simp <;> omega
  have mono : M≤M^2 := by simpa using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤2)
  change w.length+1≤M at hw
  change 1+1+(6*p.length+8+1+(m+1+(k+1+(1+1+(3*(Code.code L).length+1))))) ≤ 700*M^2
  omega

private def more (h : K → Option Sym) := decide (h i=some Sym.cons)
noncomputable def scan : StackProg K Sym := .loop more step

theorem scan_run (a b : ℕ) (xs : List (List ℕ)) (c M : ℕ)
    (small : ∀ L ∈ xs, (Code.code (a,b,L)).length+1 ≤ M) :
    ∃ n ≤ (700*M^2+2)*xs.length+1, scan.Exec
      (st (Code.code xs) (Code.code a) (Code.code b) [] (Code.code c))
      (st [.nil] (Code.code a) (Code.code b) [] (Code.code (c+margin xs a b))) n := by
  induction xs generalizing c with
  | nil => exact ⟨1,by simp,.loopFalse (by rfl)⟩
  | cons L xs ih =>
    have shape : Code.code (L::xs) = Sym.cons :: (Code.code L ++ Code.code xs) := by simp [Code.code,List.append_assoc]
    obtain ⟨k,hk,step⟩ := one a b L (Code.code xs) c M (small L (by simp))
    obtain ⟨n,hn,rest⟩ := ih (if Prefers L a b then c+1 else c) (fun z h => small z (List.mem_cons_of_mem _ h))
    have e := StackProg.Exec.loopTrue (test := more)
      (show more (fun j => (st (.cons :: (Code.code L ++ Code.code xs)) (Code.code a) (Code.code b) [] (Code.code c) j).head?) = true by rfl) step rest
    refine ⟨1+k+1+n,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_succ] <;> omega
    · rw [shape]
      by_cases h : Prefers L a b <;> simpa [scan,h,margin,List.filter_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using e

noncomputable def machine : StackProg K Sym :=
  .seq (CutField.cut i j (.inl akey) .stop) <| .seq (CutField.cut i j (.inl bkey) .stop) <|
  .seq (pushProg ctr .stop) scan

theorem machine_run (a b : ℕ) (xs : List (List ℕ)) :
    let w := Code.code (a,b,xs)
    ∃ d n, machine.Exec (fun j => if j=i then w else []) d n ∧
      d ctr=Code.code (margin xs a b) ∧ n≤750*(w.length+1)^3 := by
  dsimp only
  let w := Code.code (a,b,xs)
  let M := w.length+1
  let ad := List.replicate a Sym.one
  let bd := List.replicate b Sym.one
  let av := Code.code a
  let bv := Code.code b
  let ballotList := Code.code xs
  let rest := bv ++ ballotList
  let init := st w [] [] [] []
  have ca := CutField.cut_at i j (.inl akey) (by decide) (by decide) (by decide) init .stop ad (by simp [ad]) rest
    (by change (ad++[Sym.stop])++rest=_; simp) rfl
  let mid := st rest av [] [] []
  have ea : Function.update (Function.update init i rest) (.inl akey) (ad++ .stop :: init (.inl akey))=mid := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [ea] at ca
  have cb := CutField.cut_at i j (.inl bkey) (by decide) (by decide) (by decide) mid .stop bd
    (by simp [bd]) ballotList (by change (bd++[Sym.stop])++ballotList=_; simp) rfl
  let pre := st ballotList av bv [] []
  have eb : Function.update (Function.update mid i ballotList) (.inl bkey) (bd++ .stop :: mid (.inl bkey))=pre := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [eb] at cb
  have push := (stack_basic_macros ctr pre).1 Sym.stop
  have ep : Function.update pre ctr (.stop :: pre ctr) = st ballotList av bv [] (Code.code (0:ℕ)) := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [ep] at push
  have bounds (ls : List (List ℕ)) : ls.length ≤ (Code.code ls).length ∧
      ∀ x ∈ ls, (Code.code x).length ≤ (Code.code ls).length := by
    induction ls with
    | nil => simp
    | cons x ls ih =>
      have eq : Code.code (x::ls)=Sym.cons::(Code.code x++Code.code ls) := by simp [Code.code,List.append_assoc]
      rw [eq]; simp only [List.length_cons,List.length_append,List.mem_cons]
      constructor
      · omega
      · intro z h; rcases h with rfl|h
        · omega
        · have := ih.2 z h <;> omega
  have size : M=av.length+bv.length+ballotList.length+1 := by
    change (av++(bv++ballotList)).length+1=_; simp [Nat.add_assoc]
  obtain ⟨n,hn,run⟩ := scan_run a b xs 0 M (by
    intro L h; have sm := (bounds xs).2 L h; change (Code.code L).length≤ballotList.length at sm
    change (av++(bv++Code.code L)).length+1≤M; simp only [List.length_append] <;> omega)
  have ei : init = fun k => if k=i then w else [] := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [ei] at ca
  have all := StackProg.Exec.seq ca (.seq cb (.seq push run))
  refine ⟨_,_,all,?_,?_⟩
  · change Code.code (0+margin xs a b)=_; rw [Nat.zero_add]
  · have l := (bounds xs).1
    change xs.length≤ballotList.length at l
    have nn := hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (700*M^2+2) (show xs.length≤M by omega)) 1)
    rw [show (700*M^2+2)*M=700*M^3+2*M by rw [Nat.add_mul,Nat.mul_assoc,← Nat.pow_succ]] at nn
    have mono : M≤M^3 := by simpa using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤3)
    have sa : ad.length+1=av.length := by change ad.length+1=(ad++[Sym.stop]).length; simp
    have sb : bd.length+1=bv.length := by change bd.length+1=(bd++[Sym.stop]).length; simp
    change 6*ad.length+8+1+(6*bd.length+8+1+(1+1+n)) ≤ 750*M^3
    omega

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × ℕ × List (List ℕ), f (Code.code x) = Code.code (margin x.2.2 x.1 x.2.1)) ∧
    ∀ w, (¬∃ x : ℕ × ℕ × List (List ℕ), w=Code.code x) → f w=[] := by
  apply StackGuard.compile_codes i ctr (by decide) machine _ 750 3
  exact fun ⟨a,b,xs⟩ => machine_run a b xs

end VHC.MarginCount


namespace VHC.WeakContest
open CookPvsNP

private instance : DecidableEq MarginCount.K := inferInstance
private instance : Fintype MarginCount.K := inferInstance

abbrev K := Unit ⊕ (MarginCount.K ⊕ MarginCount.K)
abbrev result : K := .inl ()
abbrev first : K := .inr (.inl MarginCount.i)
abbrev second : K := .inr (.inr MarginCount.i)
private abbrev leftCount : K := .inr (.inl MarginCount.ctr)
private abbrev rightCount : K := .inr (.inr MarginCount.ctr)
private def banks (l r : MarginCount.K → List Sym) : K → List Sym :=
  Sum.elim (fun _ => []) (Sum.elim l r)
def initial (l r : List Sym) := banks (fun j => if j=MarginCount.i then l else [])
  (fun j => if j=MarginCount.i then r else [])

private def decideAct (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=result then .push (if h leftCount=some .stop then .one else .stop) else .keep
private noncomputable def work : StackProg K Sym :=
  .seq (StackFrame.right (StackFrame.left MarginCount.machine)) <|
  .seq (StackFrame.right (StackFrame.right MarginCount.machine)) <|
  .seq (UnaryCompare.sync leftCount rightCount) (.act decideAct)
noncomputable def machine := work.seq (StackReset.reset result)

/-- Run both margin counts, cancel pairs of unary marks, and keep exactly the
one-symbol answer. This worker can be reused for the next rival. -/
theorem run (a b : ℕ) (xs : List (List ℕ)) :
    let l := Code.code (a,b,xs)
    let r := Code.code (b,a,xs)
    ∃ k ≤ 6200*(l.length+1)^3, machine.Exec (initial l r)
      (StackReset.saved result [if margin xs a b ≤ margin xs b a then .one else .stop]) k := by
  intro l r
  let M := l.length+1
  have size : r.length=l.length := by
    change (Code.code b ++ (Code.code a ++ Code.code xs)).length = (Code.code a ++ (Code.code b ++ Code.code xs)).length
    simp [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
  obtain ⟨pl,n,rl,ol,hl⟩ := MarginCount.machine_run a b xs
  obtain ⟨pr,m,rr,or',hr⟩ := MarginCount.machine_run b a xs
  let rs := fun j => if j=MarginCount.i then r else []
  have L := StackFrame.right_exec (fun _ : Unit => ([] : List Sym)) (StackFrame.left_exec rs rl)
  have R := StackFrame.right_exec (fun _ : Unit => ([] : List Sym)) (StackFrame.right_exec pl rr)
  let z := banks pl pr
  let x := margin xs a b
  let y := margin xs b a
  have q := UnaryCompare.sync_exec leftCount rightCount (by decide) z x y [] []
  have eq : UnaryCompare.fields leftCount rightCount z (UnaryCompare.digits x []) (UnaryCompare.digits y []) = z := by
    funext k
    by_cases h : k=leftCount
    · subst k; simp only [UnaryCompare.fields,if_true,ite_true]; exact ol.symm
    · by_cases h' : k=rightCount
      · subst k; simp only [UnaryCompare.fields,if_neg h,ite_true]; exact or'.symm
      · simp [UnaryCompare.fields,h,h']
  rw [eq] at q
  let fin := UnaryCompare.fields leftCount rightCount z (UnaryCompare.digits (x-y) []) (UnaryCompare.digits (y-x) [])
  have judge := StackProg.Exec.act decideAct fin
  have all := StackProg.Exec.seq L (.seq R (.seq q judge))
  have answer : StackProg.applyAct decideAct fin result = [if x≤y then .one else .stop] := by
    change [if (UnaryCompare.digits (x-y) []).head?=some Sym.stop then Sym.one else Sym.stop] = _
    by_cases h : x≤y
    · simp [Nat.sub_eq_zero_of_le h,h,UnaryCompare.digits]
    · have e : ∃ d, x-y=d+1 := ⟨x-y-1,by omega⟩
      obtain ⟨d,hd⟩ := e
      simp [hd,h,UnaryCompare.digits,List.replicate_succ]
  obtain ⟨k,hk,done⟩ := StackReset.exec_then_reset result all M (by
    intro j hj
    rcases j with j|(j|j)
    · exact Nat.zero_le _
    · change (if j=MarginCount.i then l else []).length ≤ M
      split <;> simp [M]
    · change (if j=MarginCount.i then r else []).length ≤ M
      split <;> simp [size,M])
  rw [answer] at done
  have sl : x ≤ xs.length := List.length_filter_le ..
  have ns (ls : List (List ℕ)) : ls.length ≤ (Code.code ls).length := by
    induction ls with
    | nil => simp
    | cons c cs ih =>
      have f : Code.code (c::cs)=Sym.cons::(Code.code c++Code.code cs) := by simp [Code.code,List.append_assoc]
      rw [f]; simp only [List.length_cons,List.length_append] <;> omega
  have lens : (Code.code xs).length ≤ l.length := by
    change _ ≤ (Code.code a++(Code.code b++Code.code xs)).length; simp <;> omega
  have mono : M≤M^3 := by simpa only [pow_one] using Nat.pow_le_pow_right (show 0<M from Nat.zero_lt_succ _) (by decide : 1≤3)
  change m≤750*(r.length+1)^3 at hr
  rw [size] at hr
  change n≤750*M^3 at hl
  change m≤750*M^3 at hr
  have lo : min x y≤l.length := (min_le_left _ _).trans (sl.trans ((ns xs).trans lens))
  change k ≤ 4*(n+1+(m+1+(3*min x y+1+1+1)))+3*M+2 at hk
  exact ⟨k,by change k≤6200*M^3; dsimp only [M] at * <;> omega,done⟩

end VHC.WeakContest


namespace VHC.WeakOpponents
open CookPvsNP
inductive Outer where | stream | pref | profile | key | tmp | failed
  deriving DecidableEq
open Outer
instance : Fintype Outer where
  elems := {stream,pref,profile,key,tmp,failed}
  complete := by intro j; cases j <;> simp
private instance : DecidableEq WeakContest.K := inferInstance
private instance : Fintype WeakContest.K := inferInstance
abbrev K := Outer ⊕ WeakContest.K
private abbrev i : K := .inl stream
private abbrev t : K := .inl tmp
private abbrev u : K := .inl key
private abbrev flag : K := .inr WeakContest.result
private abbrev l : K := .inr WeakContest.first
private abbrev r : K := .inr WeakContest.second
def bank (w p v k : List Sym) (bad : Bool) : Outer → List Sym
  | .stream => w | .pref => p | .profile => v | .key => k | .tmp => []
  | .failed => if bad then [.one] else []
def st (w p v k : List Sym) (bad : Bool) : K → List Sym := Sum.elim (bank w p v k bad) (fun _ => [])
private def leftParts : List (GateOutput.Part K) := [.field u,.field (.inl pref),.field (.inl profile)]
private def rightParts : List (GateOutput.Part K) := [.field (.inl pref),.field u,.field (.inl profile)]
private def collect (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=flag then .pop else if j=.inl failed ∧ h flag=some .stop ∧ h (.inl failed)=none then .push .one else .keep
noncomputable def step : StackProg K Sym :=
  .seq (popProg i) <| .seq (CutField.cut i t u .stop) <|
  .seq (GateOutput.build l t leftParts) <| .seq (GateOutput.build r t rightParts) <|
  .seq (StackFrame.right WeakContest.machine) <| .seq (.act collect) (transferProg u (fun _ => false))

theorem one (p d : ℕ) (xs : List (List ℕ)) (tail : List Sym) (bad : Bool) (M : ℕ)
    (hw : (Code.code (d,p,xs)).length+1 ≤ M) :
    ∃ n ≤ 6300*M^3, step.Exec (st (.cons :: (Code.code d ++ tail)) (Code.code p) (Code.code xs) [] bad)
      (st tail (Code.code p) (Code.code xs) [] (bad || decide (margin xs p d < margin xs d p))) n := by
  let ctx := fun w k => st w (Code.code p) (Code.code xs) k bad
  let src := ctx (.cons :: (Code.code d ++ tail)) []
  have pop := (stack_basic_macros i src).2.1
  have ep : Function.update src i (src i).tail = ctx (Code.code d ++ tail) [] := by
    funext z; rcases z with z|z; · cases z <;> rfl
    rfl
  rw [ep] at pop
  let dd := List.replicate d Sym.one
  have cut := CutField.cut_at i t u (by decide) (by decide) (by decide) (ctx (Code.code d ++ tail) []) .stop dd
    (by simp [dd]) tail (by change (dd++[Sym.stop])++tail=_; simp) rfl
  let mid := ctx tail (Code.code d)
  have ec : Function.update (Function.update (ctx (Code.code d ++ tail) []) i tail) u (dd++ .stop :: ctx (Code.code d ++ tail) [] u)=mid := by
    funext z; rcases z with z|z; · cases z <;> rfl
    rfl
  rw [ec] at cut
  let A := Code.code (d,p,xs)
  let B := Code.code (p,d,xs)
  let ext := bank tail (Code.code p) (Code.code xs) (Code.code d) bad
  obtain ⟨ca,ha,first⟩ := GateOutput.build_exec l t (by decide) leftParts mid rfl (by
    intro x h; simp [leftParts] at h; rcases h with rfl|rfl|rfl <;> simp [GateOutput.safe,l,t,u])
  have wa : leftParts.flatMap (GateOutput.word mid)=A := by
    change Code.code d ++ (Code.code p ++ (Code.code xs ++ []))=_; simp [A,Code.code]
  rw [wa,show mid l=[] by rfl,List.append_nil] at first
  let mid' := Function.update mid l A
  obtain ⟨cb,hb,second⟩ := GateOutput.build_exec r t (by decide) rightParts mid' rfl (by
    intro x h; simp [rightParts] at h; rcases h with rfl|rfl|rfl <;> simp [GateOutput.safe,r,t,u])
  have wb : rightParts.flatMap (GateOutput.word mid')=B := by
    change Code.code p ++ (Code.code d ++ (Code.code xs ++ []))=_; simp [B,Code.code]
  rw [wb,show mid' r=[] by rfl,List.append_nil] at second
  have packed : Function.update mid' r B = Sum.elim ext (WeakContest.initial A B) := by
    funext z; rcases z with z|(z|(z|z))
    · rfl
    · rfl
    · by_cases h : z=MarginCount.i
      · subst z; rfl
      · have hh : (Sum.inr (Sum.inr (Sum.inl z)) : K) ≠ l := fun e => h (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj e)))
        change mid' _ = (if z=MarginCount.i then A else [])
        rw [if_neg h]; exact Function.update_of_ne hh _ _
    · by_cases h : z=MarginCount.i
      · subst z; rfl
      · have hh : (Sum.inr (Sum.inr (Sum.inr z)) : K) ≠ r := fun e => h (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj e)))
        rw [Function.update_of_ne hh]; change []=(if z=MarginCount.i then B else []); rw [if_neg h]
  rw [packed] at second
  obtain ⟨n,hn,contest⟩ := WeakContest.run d p xs
  have lift := StackFrame.right_exec ext contest
  let res := if margin xs d p ≤ margin xs p d then Sym.one else .stop
  let s := Sum.elim ext (StackReset.saved WeakContest.result [res])
  let post := st tail (Code.code p) (Code.code xs) (Code.code d) (bad || decide (margin xs p d < margin xs d p))
  have update : (StackProg.act collect).Exec s post 1 := by
    have eq : StackProg.applyAct collect s = post := by
      funext z; rcases z with z|z
      · cases z <;> cases bad <;> by_cases h : margin xs d p ≤ margin xs p d <;>
          simp [post,s,ext,bank,st,collect,flag,StackReset.saved,StackProg.applyAct,StackAct.apply,res,h,Nat.lt_of_not_ge,Nat.not_lt.mpr]
      · by_cases h : z=WeakContest.result
        · subst z; rfl
        · have hh : (Sum.inr z : K) ≠ flag := fun e => h (Sum.inr.inj e)
          simp only [StackProg.applyAct,collect,if_neg hh,reduceCtorEq,false_and,if_false,StackAct.apply]
          change StackReset.saved WeakContest.result [res] z=[]; exact if_neg h
    rw [← eq]; exact StackProg.Exec.act _ _
  have clear := stack_transfer u (fun _ : K => false) post
  have dest : transferStore u (fun _ => false) post = st tail (Code.code p) (Code.code xs) [] (bad || decide (margin xs p d < margin xs d p)) := by
    funext z; rcases z with z|z; · cases z <;> rfl
    rfl
  rw [dest] at clear
  have all := StackProg.Exec.seq pop (.seq cut (.seq first (.seq second (.seq lift (.seq update clear)))))
  refine ⟨_,?_,all⟩
  rw [wa] at ha; rw [wb] at hb
  change ca≤6*A.length+4*3+1 at ha
  change cb≤6*B.length+4*3+1 at hb
  have size : B.length=A.length := by
    change (Code.code p++(Code.code d++Code.code xs)).length=(Code.code d++(Code.code p++Code.code xs)).length
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have ds : (Code.code d).length=dd.length+1 := by simp [dd,Code.code]
  have dsmall : (Code.code d).length≤A.length := by change _ ≤ (Code.code d++(Code.code p++Code.code xs)).length; simp
  change A.length+1≤M at hw
  have hn' := hn.trans (Nat.mul_le_mul_left 6200 (Nat.pow_le_pow_left hw 3))
  have mono : M≤M^3 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤3)
  change 1+1+(6*dd.length+8+1+(ca+1+(cb+1+(n+1+(1+1+(3*(Code.code d).length+1)))))) ≤ 6300*M^3
  omega

private def more (h : K → Option Sym) := decide (h i=some Sym.cons)
noncomputable def scan : StackProg K Sym := .loop more step
def defeats (p : ℕ) (xs : List (List ℕ)) (d : ℕ) := decide (margin xs p d < margin xs d p)

theorem run (p : ℕ) (xs : List (List ℕ)) (C : List ℕ) (bad : Bool) (M : ℕ)
    (hw : ∀ d ∈ C, (Code.code (d,p,xs)).length+1 ≤ M) :
    ∃ n ≤ (6300*M^3+2)*C.length+1, scan.Exec (st (Code.code C) (Code.code p) (Code.code xs) [] bad)
      (st [.nil] (Code.code p) (Code.code xs) [] (bad || C.any (defeats p xs))) n := by
  induction C generalizing bad with
  | nil => simpa [Code.code] using (show ∃ n ≤ 1, scan.Exec (st [.nil] (Code.code p) (Code.code xs) [] bad)
      (st [.nil] (Code.code p) (Code.code xs) [] bad) n from ⟨1,by decide,.loopFalse (by rfl)⟩)
  | cons d ds ih =>
    have shape : Code.code (d::ds)=Sym.cons::(Code.code d++Code.code ds) := by simp [Code.code,List.append_assoc]
    obtain ⟨k,hk,row⟩ := one p d xs (Code.code ds) bad M (hw d (by simp))
    obtain ⟨n,hn,rest⟩ := ih (bad || defeats p xs d) (fun u h => hw u (List.mem_cons_of_mem _ h))
    have e := StackProg.Exec.loopTrue (test := more)
      (show more (fun j => (st (.cons::(Code.code d++Code.code ds)) (Code.code p) (Code.code xs) [] bad j).head?) = true by rfl) row rest
    refine ⟨1+k+1+n,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_succ] <;> omega
    · simpa [scan,shape,Bool.or_assoc] using e

end VHC.WeakOpponents


namespace VHC.MemberScan
open CookPvsNP UnaryCompare
variable {X : Type} [DecidableEq X]
private abbrev i : Key X := .inl .input
private abbrev q : Key X := .inl .key
private abbrev z : Key X := .inl .scratch
private abbrev o : Key X := .inl .output

def record (dst : X) : StackProg (Key X) Sym :=
  .act fun h j => if j = .inr dst then
    .push (if h o = some .one then .one else .stop) else .keep

def probe (vertices query dst : X) : StackProg (Key X) Sym :=
  .seq (copyProg (.inr vertices) i z) <| .seq (copyProg (.inr query) q z) <|
  .seq membership <| .seq (record dst) <| .seq (clearProg i) <| .seq (clearProg q) (clearProg o)

theorem probe_exec (vertices query dst : X) (base : X → List Sym)
    (xs : List ℕ) (n : ℕ) (hv : base vertices = Code.code xs) (hq : base query = Code.code n) :
    let bit := if n ∈ xs then Sym.one else Sym.stop
    ∃ k ≤ (9*n+40)*xs.length + 3*xs.sum + 6*(Code.code xs).length + 9*n + 32,
      (probe vertices query dst).Exec (state base [] [] [] [])
        (state (Function.update base dst (bit :: base dst)) [] [] [] []) k := by
  let s := state base [] [] [] []
  have a := stack_copy (.inr vertices) i z (by simp [i]) (by simp [z]) (by simp [i,z]) s (by rfl)
  have e₁ : Function.update s i (s (.inr vertices) ++ s i) = state base (Code.code xs) [] [] [] := by
    funext j; rcases j with j | j
    · cases j <;> simp [s,state,i,Function.update,hv]
    · rfl
  rw [e₁] at a
  let s' := state base (Code.code xs) [] [] []
  have b := stack_copy (.inr query) q z (by simp [q]) (by simp [z]) (by simp [q,z]) s' (by rfl)
  have e₂ : Function.update s' q (s' (.inr query) ++ s' q) = state base (Code.code xs) (digits n []) [] [] := by
    funext j; rcases j with j | j
    · cases j <;> simp [s',state,q,Function.update,hq] <;> rfl
    · rfl
  rw [e₂] at b
  obtain ⟨t,k,hk,hm,ht,hit⟩ := membership_bounded base xs n []
  simp only [List.append_nil] at hm
  let base' := Function.update base dst ((if n ∈ xs then Sym.one else .stop)::base dst)
  let mid := state base [.nil] (digits n []) [] t
  have recd : (record dst).Exec mid (state base' [.nil] (digits n []) [] t) 1 := by
    unfold record
    convert StackProg.Exec.act _ mid using 1
    funext j; rcases j with j | j
    · cases j <;> rfl
    · by_cases e : j = dst <;> simp_all [mid,base',state,o,StackProg.applyAct,StackAct.apply,Function.update]
  have ci := (stack_basic_macros i (state base' [.nil] (digits n []) [] t)).2.2
  have cq := (stack_basic_macros q (state base' [] (digits n []) [] t)).2.2
  have co := (stack_basic_macros o (state base' [] [] [] t)).2.2
  have ei : Function.update (state base' [.nil] (digits n []) [] t) i [] = state base' [] (digits n []) [] t := by
    funext j; rcases j with j | j; · cases j <;> rfl
    rfl
  have eq : Function.update (state base' [] (digits n []) [] t) q [] = state base' [] [] [] t := by
    funext j; rcases j with j | j; · cases j <;> rfl
    rfl
  have eo : Function.update (state base' [] [] [] t) o [] = state base' [] [] [] [] := by
    funext j; rcases j with j | j; · cases j <;> rfl
    rfl
  rw [ei] at ci
  rw [eq] at cq
  rw [eo] at co
  have run := StackProg.Exec.seq a (.seq b (.seq hm (.seq recd (.seq ci (.seq cq co)))))
  refine ⟨_,?_,run⟩
  change 6*(base vertices).length+3+1+(6*(base query).length+3+1+(k+1+(1+1+(3*1+1+1+(3*(digits n []).length+1+1+(3*t.length+1)))))) ≤ _
  rw [hv,hq,show Code.code n = digits n [] from rfl]
  simp only [digits,List.length_append,List.length_replicate,List.length_cons,List.length_nil,Nat.add_mul] at *
  omega

end VHC.MemberScan


namespace VHC.WeakCondorcetCode
open CookPvsNP WeakOpponents WeakOpponents.Outer
private abbrev OuterK := WeakOpponents.K
private instance : DecidableEq OuterK := inferInstance
private instance : Fintype OuterK := inferInstance
abbrev K := MemberScan.Key OuterK
private abbrev raw : OuterK := .inl profile
private abbrev pkey : OuterK := .inl pref
private abbrev listKey : OuterK := .inl stream
private abbrev tmpKey : OuterK := .inl tmp
private abbrev mark : OuterK := .inl key
private abbrev failKey : OuterK := .inl failed
abbrev input : K := .inr raw
abbrev output : K := .inr mark

def accepts (p : ℕ) (C : List ℕ) (V : List (List ℕ)) := decide (p∈C) && !(C.any (defeats p V))

theorem accepts_iff (p : ℕ) (C : List ℕ) (V : List (List ℕ)) :
    accepts p C V ↔ WeakCondorcet C.toFinset V p := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.any_eq_false,defeats,
    decide_eq_false_iff_not,Nat.not_lt,WeakCondorcet,List.mem_toFinset]
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨hp,fun d hd _ => h d hd⟩
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun d hd => ?_⟩
    by_cases eq : d=p
    · subst d; rfl
    · exact h d hd eq

private def setup : StackProg OuterK Sym :=
  .seq (CutField.cut raw tmpKey pkey .stop) (CutField.cut raw tmpKey listKey .nil)
private def seedFailure (h : OuterK → Option Sym) (k : OuterK) : StackAct Sym :=
  if k=mark then .pop else if k=failKey ∧ h mark=some .stop then .push .one else .keep
private def finish (h : OuterK → Option Sym) (k : OuterK) : StackAct Sym :=
  if k=mark then .push (if h failKey=none then .one else .stop) else .keep

noncomputable def machine : StackProg K Sym :=
  .seq (StackFrame.right setup) <| .seq (MemberScan.probe listKey pkey mark) <|
  StackFrame.right (.seq (.act seedFailure) (.seq scan (.act finish)))

theorem machine_run (p : ℕ) (C : List ℕ) (V : List (List ℕ)) :
    let w := Code.code (p,C,V)
    ∃ dst n, machine.Exec (fun j => if j=input then w else []) dst n ∧
      dst output=[if accepts p C V then .one else .stop] ∧ n≤6500*(w.length+1)^4 := by
  intro w
  let M := w.length+1
  let px := Code.code p
  let cs := Code.code C
  let vs := Code.code V
  let ds := C.flatMap (fun n => Sym.cons :: Code.code n)
  let d := List.replicate p Sym.one
  let ini := st [] [] w [] false
  let rest := cs ++ vs
  have cp := CutField.cut_at raw tmpKey pkey (by decide) (by decide) (by decide) ini .stop d (by simp [d]) rest
    (by change (d++[Sym.stop])++rest=_; simp) rfl
  let mid := st [] px rest [] false
  have e : Function.update (Function.update ini raw rest) pkey (d++ .stop :: ini pkey)=mid := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [e] at cp
  have cc := CutField.cut_at raw tmpKey listKey (by decide) (by decide) (by decide) mid .nil ds
    (by simp [ds,Code.code]) vs (by change (ds++[Sym.nil])++vs=_; simp) rfl
  let base := st cs px vs [] false
  have e' : Function.update (Function.update mid raw vs) listKey (ds++ .nil :: mid listKey)=base := by
    funext k; rcases k with k|k; · cases k <;> rfl
    rfl
  rw [e'] at cc
  let zero := fun _ : MemberScan.Reg => ([] : List Sym)
  have parse := StackFrame.right_exec zero (StackProg.Exec.seq cp cc)
  have eqFrame (s : OuterK → List Sym) : MemberScan.state s [] [] [] [] = Sum.elim zero s := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  have iniEq : Sum.elim zero ini = fun j => if j=input then w else [] := by
    funext j; rcases j with j|(j|j); · cases j <;> rfl
    · cases j <;> rfl
    · rfl
  rw [iniEq] at parse
  obtain ⟨k,hk,probe⟩ := MemberScan.probe_exec listKey pkey mark base C p rfl rfl
  rw [eqFrame,eqFrame] at probe
  let recd := Function.update base mark ((if p∈C then Sym.one else .stop)::base mark)
  have go : (StackProg.act seedFailure).Exec recd (st cs px vs [] (decide (p∉C))) 1 := by
    have eq : StackProg.applyAct seedFailure recd = st cs px vs [] (decide (p∉C)) := by
      funext z; rcases z with z|z
      · by_cases h : p∈C
        · have hh : decide (p∉C)=false := by simp [h]
          cases z <;> simp only [recd,if_pos h,hh] <;> rfl
        · have hh : decide (p∉C)=true := by simp [h]
          cases z <;> simp only [recd,if_neg h,hh] <;> rfl
      · rfl
    rw [← eq]; exact StackProg.Exec.act _ _
  have lens (ls : List ℕ) : ls.sum+ls.length≤(Code.code ls).length ∧ ∀ z∈ls, (Code.code z).length≤(Code.code ls).length := by
    induction ls with
    | nil => simp
    | cons x ls ih =>
      have eq : Code.code (x::ls)=Sym.cons::(Code.code x++Code.code ls) := by simp [Code.code,List.append_assoc]
      have nx : (Code.code x).length=x+1 := by simp [Code.code]
      rw [eq]; simp only [List.length_cons,List.sum_cons,List.length_append,List.mem_cons]
      constructor
      · omega
      · intro z hz; rcases hz with rfl|hz
        · omega
        · have := ih.2 z hz <;> omega
  have size : M=px.length+cs.length+vs.length+1 := by change (px++(cs++vs)).length+1=_; simp [Nat.add_assoc]
  obtain ⟨n,hn,op⟩ := WeakOpponents.run p V C (decide (p∉C)) M (by
    intro x hx; have sm := (lens C).2 x hx; change (Code.code x).length≤cs.length at sm
    change (Code.code x++(px++vs)).length+1≤M; simp only [List.length_append] <;> omega)
  let bad := decide (p∉C) || C.any (defeats p V)
  let fin := st [.nil] px vs [] bad
  have last := StackProg.Exec.act finish fin
  have restRun := StackFrame.right_exec zero (StackProg.Exec.seq go (.seq op last))
  have all := StackProg.Exec.seq parse (.seq probe restRun)
  refine ⟨_,_,all,?_,?_⟩
  · change [if (fin failKey).head?=none then Sym.one else .stop]=_
    by_cases h : p∈C <;> cases he : C.any (defeats p V) <;> simp [fin,bad,accepts,failKey,st,WeakOpponents.bank,he,h]
  · have l := (lens C).1
    change C.sum+C.length≤cs.length at l
    have cslen : cs.length=ds.length+1 := by change (ds++[Sym.nil]).length=_; simp
    have psize : px.length=p+1 := by simp [px,Code.code]
    have kbound := Nat.mul_le_mul (show 9*p+40≤49*M by omega) (show C.length≤M by omega)
    rw [Nat.mul_assoc,← pow_two] at kbound
    have nn := hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (6300*M^3+2) (show C.length≤M by omega)) 1)
    rw [show (6300*M^3+2)*M=6300*M^4+2*M by rw [Nat.add_mul,Nat.mul_assoc,← Nat.pow_succ]] at nn
    have m1 : M≤M^4 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤4)
    have m2 : M^2≤M^4 := Nat.pow_le_pow_right (by omega) (by decide)
    change k ≤ (9*p+40)*C.length+3*C.sum+6*cs.length+9*p+32 at hk
    change 6*d.length+8+1+(6*ds.length+8)+1+(k+1+(1+1+(n+1+1)))≤6500*M^4
    simp only [d,List.length_replicate] <;> omega

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : ℕ × List ℕ × List (List ℕ), f (Code.code x)=[if accepts x.1 x.2.1 x.2.2 then .one else .stop]) ∧
    ∀ w, (¬∃ x : ℕ × List ℕ × List (List ℕ), w=Code.code x) → f w=[] :=
  StackGuard.compile_codes input output (by decide) machine _ 6500 4 (fun ⟨p,C,V⟩ => machine_run p C V)

end VHC.WeakCondorcetCode


namespace VHC.FlagLanguage
open CookPvsNP
private def finalOne : DFA Sym Bool where
  step := fun _ x => decide (x=Sym.one)
  start := false
  accept := {true}

/-- A total Cook transducer deciding a typed predicate by a one-symbol flag
decides the corresponding raw coded language, including on malformed inputs. -/
theorem in_P {α : Type} [Code α] (pred : α → Prop) (test : α → Bool)
    (correct : ∀ x, test x ↔ pred x)
    (code : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x, f (Code.code x)=[if test x then Sym.one else .stop]) ∧
      ∀ w, (¬∃ x : α, w=Code.code x) → f w=[]) : langOf pred ∈ P Sym := by
  obtain ⟨f,hf,yes,no⟩ := code
  apply mem_P_of_polyReducible _ finalOne.accepts _ (CookScan.dfa_in_P finalOne)
  refine ⟨f,hf,?_⟩
  intro w
  constructor
  · rintro ⟨x,h,rfl⟩
    rw [yes,if_pos ((correct x).2 h)]
    exact rfl
  · intro h
    by_cases valid : ∃ x : α, w=Code.code x
    · obtain ⟨x,rfl⟩ := valid
      refine ⟨x,(correct x).1 ?_,rfl⟩
      rw [yes] at h
      cases e : test x
      · rw [e] at h; exact False.elim (Bool.noConfusion (show false=true from h))
      · rfl
    · rw [no _ valid] at h
      exact False.elim (Bool.noConfusion (show false=true from h))

end VHC.FlagLanguage


namespace VHC.WeakWinnerExists
open CookPvsNP

inductive Outer where | stream | candidates | profile | key | tmp | found
  deriving DecidableEq
open Outer
instance : Fintype Outer where
  elems := {stream,candidates,profile,key,tmp,found}
  complete := by intro j; cases j <;> simp
private abbrev W := WeakCondorcetCode.K
private instance : DecidableEq W := inferInstance
private instance : Fintype W := inferInstance
abbrev K := Outer ⊕ W
private abbrev i : K := .inl stream
private abbrev c : K := .inl candidates
private abbrev v : K := .inl profile
private abbrev u : K := .inl key
private abbrev t : K := .inl tmp
private abbrev o : K := .inl found
private abbrev arg : K := .inr WeakCondorcetCode.input
private abbrev flag : K := .inr WeakCondorcetCode.output
private def bank (xs C V d : List Sym) (yes : Bool) : Outer → List Sym
  | .stream => xs | .candidates => C | .profile => V | .key => d | .tmp => []
  | .found => if yes then [.one] else []
private def st (xs C V d : List Sym) (yes : Bool) : K → List Sym := Sum.elim (bank xs C V d yes) (fun _ => [])
private def parts : List (GateOutput.Part K) := [.field u,.field c,.field v]
private def collect (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=flag then .pop else if j=o ∧ h flag=some .one ∧ h o=none then .push .one else .keep
private noncomputable def work : StackProg W Sym :=
  .seq WeakCondorcetCode.machine (StackReset.reset WeakCondorcetCode.output)
private noncomputable def step : StackProg K Sym :=
  .seq (popProg i) <| .seq (CutField.cut i t u .stop) <| .seq (GateOutput.build arg t parts) <|
  .seq (StackFrame.right work) <| .seq (.act collect) (transferProg u (fun _ => false))

private theorem one (d : ℕ) (C : List ℕ) (V : List (List ℕ)) (tail : List Sym) (yes : Bool) :
    let w := Code.code (d,C,V)
    ∃ n ≤ 26100*(w.length+1)^4, step.Exec
      (st (.cons :: (Code.code d ++ tail)) (Code.code C) (Code.code V) [] yes)
      (st tail (Code.code C) (Code.code V) [] (yes || WeakCondorcetCode.accepts d C V)) n := by
  intro w
  let M := w.length+1
  let ctx := fun a k => st a (Code.code C) (Code.code V) k yes
  let src := ctx (.cons :: (Code.code d ++ tail)) []
  have pop := (stack_basic_macros i src).2.1
  have e : Function.update src i (src i).tail = ctx (Code.code d ++ tail) [] := by
    funext z; rcases z with z|z; · cases z <;> rfl
    rfl
  rw [e] at pop
  let dd := List.replicate d Sym.one
  have cut := CutField.cut_at i t u (by decide) (by decide) (by decide) (ctx (Code.code d ++ tail) []) .stop dd
    (by simp [dd]) tail (by change (dd++[Sym.stop])++tail=_; simp) rfl
  let mid := ctx tail (Code.code d)
  have ec : Function.update (Function.update (ctx (Code.code d ++ tail) []) i tail) u (dd++ .stop :: ctx (Code.code d ++ tail) [] u)=mid := by
    funext z; rcases z with z|z; · cases z <;> rfl
    rfl
  rw [ec] at cut
  obtain ⟨k,hk,push⟩ := GateOutput.build_exec arg t (by decide) parts mid rfl (by
    intro x hx; simp [parts] at hx; rcases hx with rfl|rfl|rfl <;> simp [GateOutput.safe,arg,t,u,c,v])
  have pack : parts.flatMap (GateOutput.word mid)=w := by
    change Code.code d ++ (Code.code C ++ (Code.code V ++ []))=_; simp [w,Code.code]
  rw [pack,show mid arg=[] by rfl,List.append_nil] at push
  let inner := fun z : W => if z=WeakCondorcetCode.input then w else []
  let outer := bank tail (Code.code C) (Code.code V) (Code.code d) yes
  have ep : Function.update mid arg w = Sum.elim outer inner := by
    funext j; rcases j with j|j
    · rfl
    · by_cases h : j=WeakCondorcetCode.input
      · subst j; simp [arg,inner]
      · have ne : Sum.inr j ≠ arg := fun e => h (Sum.inr.inj e)
        rw [Function.update_of_ne ne]; change []=(if j=_ then w else []); rw [if_neg h]
  rw [ep] at push
  obtain ⟨dst,n,run,out,hn⟩ := WeakCondorcetCode.machine_run d C V
  obtain ⟨r,hr,reset⟩ := StackReset.exec_then_reset WeakCondorcetCode.output run M (by
    intro j _; change (if j=WeakCondorcetCode.input then w else []).length≤M; split <;> simp [M])
  rw [out] at reset
  have sub := StackFrame.right_exec outer reset
  let ok := WeakCondorcetCode.accepts d C V
  let s := Sum.elim outer (StackReset.saved WeakCondorcetCode.output [if ok then Sym.one else .stop])
  let post := st tail (Code.code C) (Code.code V) (Code.code d) (yes || ok)
  have act : (StackProg.act collect).Exec s post 1 := by
    have eq : StackProg.applyAct collect s=post := by
      funext j; rcases j with j|j
      · cases j <;> cases yes <;> cases h : ok <;> simp [s,post,st,outer,bank,ok,collect,o,flag,StackReset.saved,StackProg.applyAct,StackAct.apply,← h]
      · by_cases h : j=WeakCondorcetCode.output
        · subst j; rfl
        · have ne : (Sum.inr j : K) ≠ flag := fun e => h (Sum.inr.inj e)
          simp only [StackProg.applyAct,collect,if_neg ne,reduceCtorEq,false_and,if_false,StackAct.apply]
          change StackReset.saved WeakCondorcetCode.output _ j=[]; exact if_neg h
    rw [← eq]; exact .act _ _
  have clear := stack_transfer u (fun _ : K => false) post
  have e' : transferStore u (fun _ => false) post = st tail (Code.code C) (Code.code V) [] (yes || ok) := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [e'] at clear
  refine ⟨_,?_,StackProg.Exec.seq pop (.seq cut (.seq push (.seq sub (.seq act clear))))⟩
  rw [pack] at hk
  change k≤6*w.length+4*3+1 at hk
  have dl : (Code.code d).length=dd.length+1 := by simp [dd,Code.code]
  have sm : (Code.code d).length≤w.length := by change _≤(Code.code d++(Code.code C++Code.code V)).length; simp
  have mono : M≤M^4 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤4)
  change n≤6500*M^4 at hn
  change 1+1+(6*dd.length+8+1+(k+1+(r+1+(1+1+(3*(Code.code d).length+1)))))≤26100*M^4
  dsimp only [M] at * <;> omega

private def live (h : K → Option Sym) := decide (h i=some Sym.cons)
private noncomputable def loop : StackProg K Sym := .loop live step
private def accepts (C : List ℕ) (V : List (List ℕ)) (d : ℕ) := WeakCondorcetCode.accepts d C V

private theorem run (C : List ℕ) (V : List (List ℕ)) (xs : List ℕ) (yes : Bool) (M : ℕ)
    (hw : ∀ d∈xs, (Code.code (d,C,V)).length+1≤M) :
    ∃ n ≤ (26100*M^4+2)*xs.length+1, loop.Exec
      (st (Code.code xs) (Code.code C) (Code.code V) [] yes)
      (st [.nil] (Code.code C) (Code.code V) [] (yes || xs.any (accepts C V))) n := by
  induction xs generalizing yes with
  | nil => exact ⟨1,by simp,by simpa [loop,Code.code] using (StackProg.Exec.loopFalse (test := live)
      (p := step) (s := st [.nil] (Code.code C) (Code.code V) [] yes) (by rfl))⟩
  | cons d ds ih =>
    have eq : Code.code (d::ds)=Sym.cons :: (Code.code d++Code.code ds) := by simp [Code.code,List.append_assoc]
    obtain ⟨k,hk,row⟩ := one d C V (Code.code ds) yes
    obtain ⟨n,hn,rest⟩ := ih (yes || accepts C V d) (fun a ha => hw a (List.mem_cons_of_mem _ ha))
    have l := StackProg.Exec.loopTrue (test := live) (by rfl) row rest
    have bound := hk.trans (Nat.mul_le_mul_left 26100 (Nat.pow_le_pow_left (hw d (by simp)) 4))
    exact ⟨1+k+1+n,by simp only [List.length_cons,Nat.mul_succ] <;> omega,by simpa [loop,eq,Bool.or_assoc,accepts] using l⟩

private def finish (h : K → Option Sym) (j : K) : StackAct Sym :=
  if j=o ∧ h o=none then .push .stop else .keep
private noncomputable def machine : StackProg K Sym :=
  .seq (CutField.cut v t c .nil) <| .seq (copyProg c i t) <| .seq loop (.act finish)

theorem polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : List ℕ × List (List ℕ), f (Code.code x)=[if x.1.any (accepts x.1 x.2) then .one else .stop]) ∧
    ∀ w, (¬∃ x : List ℕ × List (List ℕ), w=Code.code x) → f w=[] := by
  apply StackGuard.compile_codes v o (by decide) machine _ 830000 5
  rintro ⟨C,V⟩
  let w := Code.code (C,V)
  let M := w.length+1
  let cs := Code.code C
  let vs := Code.code V
  let ds := C.flatMap (fun n => Sym.cons :: Code.code n)
  let ini := st [] [] w [] false
  have cut := CutField.cut_at v t c (by decide) (by decide) (by decide) ini .nil ds
    (by simp [ds,Code.code]) vs (by change (ds++[Sym.nil])++vs=_; simp) rfl
  let mid := st [] cs vs [] false
  have eq : Function.update (Function.update ini v vs) c (ds++ .nil :: ini c)=mid := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [eq] at cut
  have ei : ini = fun j => if j=v then w else [] := by
    funext j; rcases j with j|j; · cases j <;> rfl
    rfl
  rw [ei] at cut
  have cp := stack_copy c i t (by decide) (by decide) (by decide) mid rfl
  let base := st cs cs vs [] false
  have e' : Function.update mid i (mid c++mid i)=base := by
    funext j; rcases j with j|j; · cases j <;> simp [mid,base,st,bank,c,i]
    rfl
  rw [e'] at cp
  have len (ls : List ℕ) : ls.length≤(Code.code ls).length ∧ ∀ d∈ls, (Code.code d).length≤(Code.code ls).length := by
    induction ls with
    | nil => simp
    | cons a as ih =>
      have eq : Code.code (a::as)=Sym.cons::(Code.code a++Code.code as) := by simp [Code.code,List.append_assoc]
      rw [eq]; simp only [List.length_cons,List.length_append,List.mem_cons]
      constructor
      · omega
      · intro z hz; rcases hz with rfl|hz
        · omega
        · have := ih.2 z hz <;> omega
  have size : M=cs.length+vs.length+1 := by change (cs++vs).length+1=_; simp [Nat.add_assoc]
  obtain ⟨n,hn,rows⟩ := run C V C false (2*M) (by
    intro d hd; have sm := (len C).2 d hd; change _≤cs.length at sm
    change (Code.code d++(cs++vs)).length+1≤2*M; simp only [List.length_append] <;> omega)
  let yes := C.any (accepts C V)
  let fin := st [.nil] cs vs [] yes
  have last := StackProg.Exec.act finish fin
  simp only [Bool.false_or] at rows
  refine ⟨_,_,StackProg.Exec.seq cut (.seq cp (.seq rows last)),?_,?_⟩
  · change (if o=o ∧ (fin o).head?=none then StackAct.push Sym.stop else .keep).apply (fin o) = _
    change _ = [if yes then Sym.one else .stop]
    cases e : yes <;> simp [fin,st,bank,o,e,StackAct.apply]
  · have dslen : cs.length=ds.length+1 := by change (ds++[Sym.nil]).length=_; simp
    have bound := hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (show C.length≤M by have := (len C).1; change _≤cs.length at this <;> omega)) 1)
    rw [show (26100*(2*M)^4+2)*M=417600*M^5+2*M by rw [Nat.mul_pow,Nat.add_mul,← Nat.mul_assoc,Nat.mul_assoc 417600,← Nat.pow_succ]] at bound
    have mono : M≤M^5 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<M) (by decide : 1≤5)
    change 6*ds.length+8+1+(6*cs.length+3+1+(n+1+1))≤830000*M^5
    omega

theorem in_P : langOf (fun x : List ℕ × List (List ℕ) =>
    ∃ d∈x.1, WeakCondorcet x.1.toFinset x.2 d) ∈ P Sym := by
  apply FlagLanguage.in_P _ (fun x => x.1.any (accepts x.1 x.2)) _ polytime
  intro x
  simp only [List.any_eq_true,accepts,WeakCondorcetCode.accepts_iff]
end VHC.WeakWinnerExists

open CookPvsNP VHC
theorem solution : langOf (fun x : List ℕ × List (List ℕ) => ∃ d∈x.1, WeakCondorcet x.1.toFinset x.2 d) ∈ CookPvsNP.P Sym := VHC.WeakWinnerExists.in_P
