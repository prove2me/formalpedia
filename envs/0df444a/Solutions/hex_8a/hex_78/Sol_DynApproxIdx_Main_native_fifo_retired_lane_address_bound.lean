-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_retired_lane_address_bound
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:07:20.118471+00:00
-- url     : https://prove2.me/submissions/21fbf4d6-d3fb-459d-8369-0a6897e95f0b

import Theorems.hex_5c.hex_7b.Thm_DynApproxIdx_Main_phase_history_bounds
import Definitions.hex_5d.hex_f3.Def_DynApproxIdx_Main_NativeLaneBoundary
import Theorems.hex_9d.hex_62.Thm_DynApproxIdx_Main_replay_arena_address_capacity

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

private theorem key {w b i : ℕ} (u : BankConfig w) : i∈bankKeys u b ↔ u.cells (b,i)≠0:=by
  unfold bankKeys;simp [Finset.mem_image,Prod.exists,Finsupp.mem_support_iff]
private theorem occupancy {w : ℕ} (u : BankConfig w) (b : ℕ) (x : Config w) (data : ∀ i,u.cells (b,i)=x.mem i) :
    usedCells x=((bankKeys u b).card:ℕ∞):=by
  let keys:=bankKeys u b
  have same:{i:ℕ | x.mem i≠0}=(keys:Set ℕ):=by
    ext i;change (x.mem i≠0) ↔ i∈bankKeys u b;rw [key,data]
  unfold usedCells;rw [same,Set.encard_coe_eq_coe_finsetCard]
private theorem appendState {w : ℕ} (R : Program) (η : ℕ→BitVec w) (start : Option (Config w)) (xs ys : List (List ℕ)) :
    stateFrom R η start (xs++ys)=stateFrom R η (stateFrom R η start xs) ys :=by
  induction xs generalizing start with
  | nil=>cases start <;>rfl
  | cons x xs ih=>cases start with
    | none=>cases ys <;>rfl
    | some c=>exact ih (complete R η (feed c x))
private theorem completingRun {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s y : Config w) (done:complete R η s=some y) :
    ∃ n : ℕ,(n:ℕ∞) ≤ time R η s ∧ y=run R η s n:=by
  classical
  by_cases hit:∃ j,IsCompleted R (run R η s j)
  · refine ⟨Nat.find hit,?_,?_⟩
    · unfold time;refine le_iInf fun n=>le_iInf fun h=>?_ ;exact_mod_cast Nat.find_min' hit h
    · unfold complete at done;rw [dif_pos hit] at done;exact (Option.some.inj done).symm
  · simp [complete,hit] at done
private theorem reachedJob {w : ℕ} (R : Program) (η : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ))
    (i : ℕ) (feasible:i ≤ ops.length) (y : Config w) (rep:stateAt R η inp ops i=some y) :
    ∃ st,opStart R η inp ops i=some st ∧ ∃ n : ℕ,(n:ℕ∞) ≤ time R η st ∧ y=run R η st n:=by
  cases i with
  | zero=>
    have eq:stateAt R η inp ops 0=complete R η (initConfig w inp):=by
      unfold stateAt;rw [List.take_zero];cases complete R η (initConfig w inp) <;>rfl
    rw [eq] at rep;exact ⟨_,rfl,completingRun _ _ _ _ rep⟩
  | succ i=>
    have bound:i<ops.length:=by omega
    let o:=ops[i]
    have fetch:ops[i]?=some o:=List.getElem?_eq_getElem bound
    have after:stateAt R η inp ops (i+1)=(stateAt R η inp ops i).bind (fun x=>complete R η (feed x o)):=by
      unfold stateAt;rw [List.take_succ_eq_append_getElem bound,appendState]
      have val:= (List.getElem?_eq_some_iff.mp fetch).2;rw [val]
      cases stateFrom R η (complete R η (initConfig w inp)) (ops.take i) with
      | none=>rfl
      | some x=>simp only [Option.bind_some,stateFrom];cases complete R η (feed x o) <;>rfl
    rw [after] at rep
    cases prior:stateAt R η inp ops i with
    | none=>simp [prior] at rep
    | some x=>rw [prior,Option.bind_some] at rep;exact ⟨_,by simp [opStart,prior,fetch],completingRun _ _ _ _ rep⟩

private theorem capacity (c : ℝ) (e : ℕ) (hc:1<c) (K : ℝ) (hK:0<K) (d pad : ℕ) (R : Program) (limit:SourceLimit c e K d R) :
    ∃ cw : ℕ,∀ k s w,1 ≤ k → 2 ≤ s → ∀ (σ τ : List Op),s ≤ maxLen k σ →
      cw*widthReq k σ ≤ w → RestrictedSeq k s τ → d*Nat.clog 2 (s+maxLen k τ+maxWord τ+3) ≤ w →
      ∀ (η : ℕ→BitVec w) i,i ≤ τ.length → ∀ x,stateAt R η [k,s] (τ.map Op.words) i=some x →
      ∀ (u : BankConfig w) (b : Fin 3),(∀ j,u.cells (b.val,j)=x.mem j) →
      let m:=(bankKeys u b.val).card;(m:ℝ) ≤ K*s*scaleWork c e k s ∧ pad+(m+1)<2^(w-1) :=by
  obtain ⟨a,room⟩:=replay_arena_address_capacity c e hc K 1 hK.le (by norm_num) pad 0
  refine ⟨a+1,?_⟩
  intro k s w hk hs σ τ fit wide allowed width η i hi x state u b data m
  obtain ⟨st,start,n,within,eq⟩:=reachedJob R η [k,s] (τ.map Op.words) i (by simpa using hi) x state
  obtain ⟨v,num,real⟩:=limit k hk s τ allowed w width η i hi st start n within
  have count:=occupancy u b.val x data
  rw [←eq,count] at num
  have id:m=v:=by exact_mod_cast num
  have useful:(m:ℝ) ≤ K*s*scaleWork c e k s:=by rwa [id]
  refine ⟨useful,?_⟩
  have cap:=(room k s m hs (by norm_num;linarith)).2.2 σ w fit wide
  simpa only [Nat.zero_add,Nat.one_mul] using cap

private theorem max_test (xs : List ℕ) (a b : ℕ) :
    xs.foldl max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ xs, x ≤ b := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, and_assoc]

private theorem size_bound (k : ℕ) (σ : List Op) (i : ℕ) (hi : i ≤ σ.length) :
    prefixSize k σ i ≤ maxLen k σ := by
  have h := (max_test _ _ _).mp (show maxLen k σ ≤ maxLen k σ from le_rfl)
  exact max_le (h.2 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)) h.1


theorem solution (c : ℝ) (e : ℕ) (hc:1<c) (K : ℝ) (hK:0<K) (d pad : ℕ) (R : Program) (limit:SourceLimit c e K d R) :
    ∃ cw : ℕ,∀ k : ℕ,1 ≤ k → ∀ (σ : List Op) (w j : ℕ),j ≤ σ.length → cw*widthReq k σ ≤ w →
      ∀ (A : ReplayScript),ScriptAdmissible k σ d w j A → let s:=prefixSize k σ A.start
      ∀ (η : ℕ→BitVec w) (i : ℕ),i ≤ A.history.length → ∀ x,stateAt R η [k,s] (A.history.map Op.words) i=some x →
      ∀ (u : BankConfig w) (b : Fin 3) (seen : ℕ→ℕ→ℕ), LaneBank R b seen A.tag u x →
      let m:=(bankKeys u b.val).card;(m:ℝ) ≤ K*s*scaleWork c e k s ∧ pad+(m+1)<2^(w-1) :=by
  obtain ⟨cw,room⟩:=capacity c e hc K hK d pad R limit
  refine ⟨cw,?_⟩
  intro k hk σ w j bound wide A ok s η i hi x state u b seen lane
  obtain ⟨restricted,lower,_,_⟩:=phase_history_bounds k hk σ A.history A.start A.pivot j ok.schedule ok.activeFrom ok.activeUntil
  have two:2^1 ≤ 2^k:=Nat.pow_le_pow_right (by decide : 0<2) hk
  exact room k s w hk (le_trans two lower) σ A.history (size_bound k σ A.start (le_trans ok.activeFrom bound))
    wide restricted ok.width η i hi x state u b lane.2.1
