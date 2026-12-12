-- Prove2me | solution 1 for PopRAM.fact_3
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-12T15:33:06.963929+00:00
-- url     : https://prove2.me/submissions/d81a9886-69da-4806-b6e0-c2972a95bcac

import Mathlib
import Definitions.hex_00.hex_81.Def_PopRAM_Reductions

set_option autoImplicit false

namespace PopRAM.BitPass
variable {w : ℕ}
abbrev File (w : ℕ) := ℕ → BitVec w

def write (F : File w) (d i : ℕ) (b : Bool) := Function.update F d (setBit (F d) i b)

private theorem read (F : File w) (d i : ℕ) (b : Bool) (r j : ℕ) (lt : j < w) :
    (write F d i b r).getLsbD j = if r = d ∧ j = i then b else (F r).getLsbD j := by
  by_cases rd : r = d
  · subst r; by_cases eq : j = i
    · subst j; cases b <;> simp [write,setBit,lt]
    · cases b <;> simp [write,setBit,lt,eq]
  · simp [write,rd]

/-- At the start of iteration `i`, the low bits of `d` are already final.
All higher bits, including those at aliased source registers, are original. -/
def image (F : File w) (d : ℕ) (x : BitVec w) : ℕ → File w
  | 0 => F
  | i+1 => write (image F d x i) d i (x.getLsbD i)

private theorem bit (F : File w) (d : ℕ) (x : BitVec w) (i r j : ℕ) (lt : j < w) :
    (image F d x i r).getLsbD j = if r = d ∧ j < i then x.getLsbD j else (F r).getLsbD j := by
  induction i with
  | zero => simp [image]
  | succ i ih =>
    rw [image,read _ _ _ _ _ _ lt,ih]
    by_cases rd : r = d
    · by_cases eq : j = i
      · subst j; simp [rd]
      · simp [rd,eq,show j < i+1 ↔ j < i by omega]
    · simp [rd]

theorem fresh (F : File w) (d : ℕ) (x : BitVec w) (i r : ℕ) (lt : i < w) :
    (image F d x i r).getLsbD i = (F r).getLsbD i := by rw [bit _ _ _ _ _ _ lt]; simp

theorem final (F : File w) (d : ℕ) (x : BitVec w) : image F d x w = Function.update F d x := by
  funext r; apply BitVec.eq_of_getLsbD_eq; intro j lt
  rw [bit _ _ _ _ _ _ lt]; by_cases eq : r = d <;> simp [eq,lt]

theorem bind {α β : Type} (z : RM w α) (k : α → RM w β) (s : RF w) :
    (z >>= k).run s = (k (z.run s).1).run (z.run s).2 := rfl

theorem pass {α : Type} (body : ℕ → α → RM w (ForInStep α)) (acc : ℕ → α)
    (F : File w) (d : ℕ) (x : BitVec w) (a k : ℕ)
    (step : ∀ i, i < w → ∀ c, (body i (acc i)).run ⟨image F d x i,c⟩ =
      (.yield (acc (i+1)),⟨write (image F d x i) d i (x.getLsbD i),c+k⟩)) :
    (forIn (List.range w) (acc 0) body).run ⟨F,a⟩ = (acc w,⟨Function.update F d x,a+k*w⟩) := by
  have loop (n i : ℕ) (eq : i+n = w) :
      (forIn (List.range' i n) (acc i) body).run ⟨image F d x i,a+k*i⟩ = (acc w,⟨Function.update F d x,a+k*w⟩) := by
    induction n generalizing i with
    | zero => rw [Nat.add_zero] at eq; subst i; rw [final,List.range'_zero,List.forIn_nil]; rfl
    | succ n ih =>
      rw [List.range'_succ,List.forIn_cons,bind,step i (by omega)]
      have next := ih (i+1) (by omega)
      rw [Nat.mul_succ,←Nat.add_assoc] at next
      exact next
  rw [List.range_eq_range']; simpa only [image,Nat.mul_zero,Nat.add_zero] using loop w 0 (Nat.zero_add _)

private theorem carryTable (x y c : Bool) :
    let n := x.toNat + y.toNat + c.toNat
    decide (n % 2 = 1) = (x ^^ (y ^^ c)) ∧ n / 2 = (Bool.atLeastTwo x y c).toNat := by
  cases x <;> cases y <;> cases c <;> decide

def sum (x y : BitVec w) (c : Bool) := x + y + (BitVec.ofBool c).setWidth w

theorem column (x y : BitVec w) (c : Bool) (i : ℕ) (lt : i < w) :
    let n := (x.getLsbD i).toNat + (y.getLsbD i).toNat + (BitVec.carry i x y c).toNat
    decide (n % 2 = 1) = (sum x y c).getLsbD i ∧ n / 2 = (BitVec.carry (i+1) x y c).toNat := by
  dsimp only [sum]; rw [BitVec.getLsbD_add_add_bool lt,BitVec.carry_succ]; exact carryTable _ _ _

theorem plus (x y : BitVec w) : sum x y false = x+y := by simp [sum]
theorem minus (x y : BitVec w) : sum x (~~~y) true = x-y := by
  rw [BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add,←BitVec.add_assoc]; simp [sum]; exact BitVec.setWidth_ofNat_one_eq_ofNat_one_of_lt (by decide : 0 < 1)

end PopRAM.BitPass

namespace PopRAM.BitPass
variable {w : ℕ}

def single (d k : ℕ) (bit : File w → ℕ → Bool) (i : ℕ) (_ : PUnit) : RM w (ForInStep PUnit) :=
  fun s => (.yield .unit,⟨write s.regs d i (bit s.regs i),s.calls+k⟩)

theorem singles (F : File w) (d a k : ℕ) (x : BitVec w) (bit : File w → ℕ → Bool)
    (h : ∀ i, i < w → bit (image F d x i) i = x.getLsbD i) :
    (forIn (List.range w) .unit (single d k bit)).run ⟨F,a⟩ = (.unit,⟨Function.update F d x,a+k*w⟩) := by
  apply pass _ (fun _ => PUnit.unit)
  intro i lt c; simp only [single,StateT.run,h i lt]

theorem copy (F : File w) (r d a : ℕ) :
    (COPYd r d).run ⟨F,a⟩ = ((),⟨Function.update F d (F r),a+2*w⟩) := by
  have h := singles F d a 2 (F r) (fun f i => (f r).getLsbD i) (fun i lt => fresh F d _ i r lt)
  exact congrArg (fun z => ((),z.2)) h

theorem load (F : File w) (x : ℤ) (d a : ℕ) :
    (LOADr x d).run ⟨F,a⟩ = ((),⟨Function.update F d (BitVec.ofInt w x),a+1*w⟩) := by
  have h := singles F d a 1 (BitVec.ofInt w x) (fun _ i => (BitVec.ofInt w x).getLsbD i) (fun _ _ => rfl)
  exact congrArg (fun z => ((),z.2)) h

def alu (r d k : ℕ) (bit : File w → ℕ → ℕ) (i carry : ℕ) : RM w (ForInStep ℕ) := fun s =>
  let t := (s.regs r).getLsbD i |>.toNat
  let n := t + bit s.regs i + carry
  (.yield (n/2),⟨write s.regs d i (decide (n%2=1)),s.calls+k⟩)

theorem arithmetic (F : File w) (r d a k : ℕ) (y : BitVec w) (c : Bool) (bit : File w → ℕ → ℕ)
    (h : ∀ x i, i < w → bit (image F d x i) i = (y.getLsbD i).toNat) :
    ((forIn (List.range w) c.toNat (alu r d k bit)).run ⟨F,a⟩).2 =
      ⟨Function.update F d (sum (F r) y c),a+k*w⟩ := by
  let carry (i) := (BitVec.carry i (F r) y c).toNat
  have init : c.toNat = carry 0 := by simp [carry]
  rw [init]
  refine congrArg Prod.snd (show (forIn (List.range w) (carry 0) (alu r d k bit)).run ⟨F,a⟩ =
    (carry w,⟨Function.update F d (sum (F r) y c),a+k*w⟩) from ?_)
  apply pass _ carry
  intro i lt n; have col := column (F r) y c i lt
  simp only [StateT.run,alu,carry,fresh F d _ i r lt,h _ i lt,col.1,col.2]

private theorem inv (x : BitVec w) {i} (lt : i < w) : 1-(x.getLsbD i).toNat = ((~~~x).getLsbD i).toNat := by
  rw [BitVec.getLsbD_not]; cases x.getLsbD i <;> simp [lt]

private theorem one {i} (lt : i < w) : (if i = 0 then 1 else 0) = ((1 : BitVec w).getLsbD i).toNat := by
  by_cases eq : i = 0 <;> simp [BitVec.getLsbD_one,eq,show 0 < w by omega]

theorem add (F : File w) (r s d a : ℕ) :
    (ADDr r s d).run ⟨F,a⟩ = ((),⟨Function.update F d (F r + F s),a+3*w⟩) := by
  have h := arithmetic F r d a 3 (F s) false (fun f i => ((f s).getLsbD i).toNat)
    (by intro x i lt; rw [fresh F d _ i s lt])
  rw [plus] at h; exact congrArg (fun z => ((),z)) h

theorem sub (F : File w) (r s d a : ℕ) :
    (SUBr r s d).run ⟨F,a⟩ = ((),⟨Function.update F d (F r - F s),a+3*w⟩) := by
  have h := arithmetic F r d a 3 (~~~(F s)) true (fun f i => 1-((f s).getLsbD i).toNat)
    (by intro x i lt; rw [fresh F d _ i s lt,inv _ lt])
  rw [minus] at h; exact congrArg (fun z => ((),z)) h

theorem inc (F : File w) (r a : ℕ) : (INCr r).run ⟨F,a⟩ = ((),⟨Function.update F r (F r+1),a+2*w⟩) := by
  have h := arithmetic F r r a 2 1 false (fun _ i => if i = 0 then 1 else 0) (fun _ _ lt => one lt)
  rw [plus] at h; exact congrArg (fun z => ((),z)) h

theorem dec (F : File w) (r a : ℕ) : (DECr r).run ⟨F,a⟩ = ((),⟨Function.update F r (F r-1),a+2*w⟩) := by
  have h := arithmetic F r r a 2 (~~~(1 : BitVec w)) true (fun _ i => 1-(if i = 0 then 1 else 0))
    (by intro x i lt; rw [one lt,inv _ lt])
  rw [minus] at h; exact congrArg (fun z => ((),z)) h

end PopRAM.BitPass

namespace PopRAM.BitPass
variable {w : ℕ}

private theorem signed (x : BitVec w) (m : ℕ) (bound : m ≤ 2^(w-1)) :
    validAddr m x = if x.toNat < m then some x.toNat else none := by
  cases h : x.msb with
  | false => simp [validAddr,BitVec.toInt_eq_toNat_of_msb h]
  | true =>
    have hn := BitVec.toInt_neg_of_msb_true h
    have hi : 2^(w-1) ≤ x.toNat := by simpa only [BitVec.msb_eq_decide,decide_eq_true_eq] using h
    simp [validAddr,not_le_of_gt hn,not_lt_of_ge (bound.trans hi)]

private theorem prefixBit (x : BitVec w) (i : ℕ) :
    x.toNat % 2^(i+1) = x.toNat % 2^i + (if x.getLsbD i then 2^i else 0) := by
  rw [Nat.mod_pow_succ,← Nat.toNat_testBit]
  change _ + _ * (x.getLsbD i).toNat = _
  cases x.getLsbD i <;> simp

abbrev Address := Option (Option ℕ) × ℕ

def scan (m p : ℕ) (i : ℕ) (z : Address) : RM w (ForInStep Address) := fun s =>
  let b := (s.regs p).getLsbD i
  let r := z.2
  let result := if b && decide (m ≤ r + 2^i) then ForInStep.done (some none,r)
    else ForInStep.yield (none,r + if b then 2^i else 0)
  (result,⟨s.regs,s.calls+1⟩)

def source (m p : ℕ) (i : ℕ) (z : Address) : RM w (ForInStep Address) := do
  let b ← GET p i
  if b && decide (m ≤ z.2+2^i) then pure (.done (some none,z.2))
  else pure (.yield (none,z.2 + if b then 2^i else 0))

private theorem same (m p : ℕ) : source (w := w) m p = scan m p := by
  funext i z s
  change (source m p i z).run s = (scan m p i z).run s
  rw [source,bind]
  change (if ((s.regs p).getLsbD i && decide (m ≤ z.2 + 2^i)) then
    (pure (ForInStep.done (some none,z.2)) : RM w (ForInStep Address))
    else pure (.yield (none,z.2 + if (s.regs p).getLsbD i then 2^i else 0))).run ⟨s.regs,s.calls+1⟩ = _
  split <;> rename_i h <;> simp only [StateT.run,scan,h,↓reduceIte] <;> rfl

def decoded (z : Address) := z.1.getD (some z.2)

theorem address (F : File w) (p m : ℕ) (pos : 1 ≤ m) (bound : m ≤ 2^(w-1)) :
    ∃ k ≤ w, (SET m p).run ⟨F,0⟩ = (validAddr m (F p),⟨F,k⟩) := by
  let x := F p
  let r (i : ℕ) := x.toNat % 2^i
  have loop (n i : ℕ) (size : i+n=w) (good : r i < m) :
      ∃ k ≤ w, ∃ z, (forIn (List.range' i n) (none,r i) (scan m p)).run ⟨F,i⟩ = (z,⟨F,k⟩) ∧
        decoded z = validAddr m x := by
    induction n generalizing i with
    | zero =>
      rw [Nat.add_zero] at size; subst i
      refine ⟨w,le_rfl,(none,r w),rfl,?_⟩
      have hr : r w = x.toNat := Nat.mod_eq_of_lt x.isLt
      rw [signed x m bound,←hr,if_pos good]; rfl
    | succ n ih =>
      have next : r (i+1) = r i + (if x.getLsbD i then 2^i else 0) := prefixBit x i
      rw [List.range'_succ,List.forIn_cons,bind]
      by_cases stop : (x.getLsbD i && decide (m ≤ r i + 2^i)) = true
      · have yes := Bool.and_eq_true _ _ |>.mp stop
        have ge : m ≤ x.toNat := by
          apply le_trans _ (Nat.mod_le _ (2^(i+1)))
          change m ≤ r (i+1); rw [next,if_pos yes.1]; exact of_decide_eq_true yes.2
        refine ⟨i+1,by omega,(some none,r i),?_,?_⟩
        · simp only [StateT.run,scan,show F p = x from rfl,stop,↓reduceIte]; rfl
        · rw [signed _ _ bound,if_neg (not_lt_of_ge ge)]; rfl
      · have ok : r (i+1) < m := by
          rw [next]; cases e : x.getLsbD i <;> simp [e] at stop ⊢ <;> assumption
        obtain ⟨k,hk,z,hz,out⟩ := ih (i+1) (by omega) ok
        refine ⟨k,hk,z,?_,out⟩
        rw [next] at hz
        simp only [StateT.run,scan,show F p = x from rfl,if_neg stop]
        exact hz
  obtain ⟨k,hk,z,eq,h⟩ := loop w 0 (by omega) (by simp only [r,pow_zero,Nat.mod_one]; exact pos)
  rw [←List.range_eq_range',show r 0 = 0 by simp only [r,pow_zero,Nat.mod_one]] at eq
  refine ⟨k,hk,?_⟩
  unfold SET
  dsimp only
  rw [bind]
  rw [←same] at eq
  unfold source at eq
  erw [eq,←show decoded z = validAddr m (F p) from h]
  obtain ⟨a,b⟩ := z; cases a <;> rfl

theorem jump (F : File w) (r z ip : ℕ) :
    (JGEr r z ip).run ⟨F,0⟩ = (if 0 ≤ (F r).toInt then z else ip+1,⟨F,1⟩) := by
  change (if (F r).getLsbD (w-1) then ip+1 else z,_) = _
  rw [←BitVec.msb_eq_getLsbD_last,BitVec.msb_eq_toInt]; split <;> split <;> simp_all <;> omega

end PopRAM.BitPass

namespace PopRAM.BitPass
variable {w : ℕ}

theorem pureRun {α : Type} (x : α) (s : RF w) : (pure x : RM w α).run s = (x,s) := rfl

theorem correct (m : ℕ) (hw : 1 ≤ w) (pos : 1 ≤ m) (bound : m ≤ 2^(w-1))
    (I : RamInstr) (F : File w) (ip : ℕ) :
    ((reduce m ip I).run ⟨F, 0⟩).1 = (ramSpec m ip F I).map Prod.snd ∧
    (∀ F' ip', ramSpec m ip F I = some (F',ip') → ((reduce m ip I).run ⟨F, 0⟩).2.regs = F') ∧
    ((reduce m ip I).run ⟨F,0⟩).2.calls ≤ 3*w := by
  cases I with
  | load | add | sub | jge | inc | dec =>
    all_goals simp only [reduce,ramSpec,bind,pureRun,load,add,sub,jump,inc,dec] <;> simp <;> omega
  | copyInd p d | storeInd d p =>
    obtain ⟨k,hk,h⟩ := address F p m pos bound
    cases e : validAddr m (F p) <;> simp only [reduce,ramSpec,bind,pureRun,h,e,copy] <;> simp <;> omega

end PopRAM.BitPass

open PopRAM

theorem solution (w amax : ℕ) (hw : 1 ≤ w) (hamax1 : 1 ≤ amax) (hamax : amax ≤ 2 ^ (w - 1)) :
    (∀ (I : RamInstr) (F : ℕ → BitVec w) (ip : ℕ),
      ((reduce amax ip I).run ⟨F, 0⟩).1 = (ramSpec amax ip F I).map Prod.snd ∧
      (∀ F' ip', ramSpec amax ip F I = some (F', ip') → ((reduce amax ip I).run ⟨F, 0⟩).2.regs = F') ∧
      ((reduce amax ip I).run ⟨F, 0⟩).2.calls ≤ 3 * w) ∧
    ∀ (F : ℕ → BitVec w) (rp : ℕ), ((SET amax rp).run ⟨F, 0⟩).1 = validAddr amax (F rp) := by
  refine ⟨BitPass.correct amax hw hamax1 hamax,?_⟩
  intro F p; obtain ⟨k,_,eq⟩ := BitPass.address F p amax hamax1 hamax
  rw [eq]
