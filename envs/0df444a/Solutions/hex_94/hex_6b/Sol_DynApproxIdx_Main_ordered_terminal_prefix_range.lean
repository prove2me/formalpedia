-- Prove2me | solution 1 for DynApproxIdx.Main.ordered_terminal_prefix_range
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:48:23.233869+00:00
-- url     : https://prove2.me/submissions/55097fdb-fc88-4d8b-a203-bcd5eab679ba

import Definitions.hex_7e.hex_6f.Def_DynApproxIdx_Main_TerminalPrefixSearch
open DynApproxIdx.Main.GreedyPrefix DynApproxIdx.Main.TerminalPrefixSearch

private theorem cmp_spec (p s : List ℕ) :
    (keyCmp p s = .lt ↔ s.take p.length < p) ∧
    (keyCmp p s = .eq ↔ s.take p.length = p) ∧
    (keyCmp p s = .gt ↔ p < s.take p.length) := by
  induction p generalizing s with
  | nil => simp [keyCmp,strip]
  | cons x xs ih =>
    cases s with
    | nil => simp [keyCmp,strip]
    | cons y ys =>
      by_cases h : x=y
      · subst y
        simpa [keyCmp,strip,List.cons_lt_cons_iff] using ih ys
      · simp [keyCmp,strip,h,Ne.symm h,List.cons_lt_cons_iff,Nat.compare_eq_lt,Nat.compare_eq_gt]

private theorem take_order (n : ℕ) (u v : List ℕ) (h : u≤v) : u.take n ≤ v.take n := by
  rcases lt_or_eq_of_le h with lt|rfl
  · clear h
    induction n generalizing u v with
    | zero => simp
    | succ n ih =>
      cases lt with
      | nil => exact le_of_lt List.Lex.nil
      | rel h => exact le_of_lt (List.Lex.rel h)
      | @cons c us vs h =>
        rcases lt_or_eq_of_le (ih _ _ h) with l | e
        · exact le_of_lt (List.Lex.cons l)
        · simp [e]
  · rfl

private theorem seek_spec (fuel lo len target : ℕ) (probe : ℕ → Bool)
    (cap : len < 2^fuel) (low : lo ≤ target) (hi : target ≤ lo+len)
    (ordered : ∀ i, lo ≤ i → i<lo+len → (probe i = true ↔ target ≤ i)) :
    (seek fuel lo len probe).1=target ∧ (seek fuel lo len probe).2.length ≤ fuel ∧
      ∀ i : ℕ, i ∈ (seek fuel lo len probe).2 → lo ≤ i ∧ i < lo + len := by
  induction fuel generalizing lo len with
  | zero =>
    have : len=0 := by simpa using cap
    subst len
    simp [seek,show lo=target by omega]
  | succ f ih =>
    cases len with
    | zero => simp [seek,show lo=target by omega]
    | succ d =>
      let half := (d+1)/2
      let j := lo+half
      have l : lo≤j := by dsimp [j];omega
      have h : j<lo+(d+1) := by dsimp [j,half];omega
      have rest : j+1+(d-half) = lo+(d+1) := by dsimp [j,half];omega
      rw [pow_succ] at cap
      change ((if probe j then seek f lo half probe else seek f (j+1) (d-half) probe).1 = target ∧
        (j::(if probe j then seek f lo half probe else seek f (j+1) (d-half) probe).2).length ≤ f+1 ∧ _)
      by_cases b : probe j
      · have cond := (ordered j l h).mp b
        obtain ⟨eq,count,frame⟩ := ih lo half (by dsimp [half]; omega) low cond
          (fun i a b => ordered i a (by omega))
        refine ⟨by simpa [b] using eq,by simpa [b] using count,?_⟩
        intro i mem
        change i∈j::(if probe j then seek f lo half probe else seek f (j+1) (d-half) probe).2 at mem
        simp only [b,ite_true,List.mem_cons] at mem
        rcases mem with rfl|m
        · exact ⟨l,h⟩
        · exact ⟨(frame _ m).1,((frame _ m).2).trans h⟩
      · have cond : ¬target≤j := fun e => b ((ordered j l h).mpr e)
        obtain ⟨eq,count,frame⟩ := ih (j+1) (d-half) (by dsimp [half];omega) (by omega) (by omega)
          (fun i a b => ordered i (by omega) (by omega))
        refine ⟨by simpa [b] using eq,by simpa [b] using count,?_⟩
        intro i mem
        change i∈j::(if probe j then seek f lo half probe else seek f (j+1) (d-half) probe).2 at mem
        simp only [b,List.mem_cons] at mem
        rcases mem with rfl|m
        · exact ⟨l,h⟩
        · obtain ⟨a,b⟩ := frame _ m;omega

private theorem cut (strict : Bool) (p : List ℕ) (keys : List (List ℕ))
    (sorted : ∀ i j (hi : i<keys.length) (hj : j<keys.length), i ≤ j → keys[i] ≤ keys[j]) :
    let r := run strict p keys
    r.1  ≤  keys.length ∧ r.2.length  ≤  Nat.clog 2 (keys.length+1) ∧
    (∀ i : ℕ, i ∈ r.2 → i < keys.length) ∧ ∀ i (hi : i<keys.length),
      (r.1 ≤ i ↔ if strict then p < (keys[i]).take p.length else p  ≤  (keys[i]).take p.length) := by
  let probe := test strict p keys
  have cmp (i : ℕ) (hi : i<keys.length) :
      probe i = true ↔ if strict then p < (keys[i]).take p.length else p  ≤  (keys[i]).take p.length := by
    obtain ⟨neg,eq,pos⟩ := cmp_spec p keys[i]
    dsimp [probe,test]
    rw [List.getElem?_eq_getElem hi]
    simp only [Option.getD_some]
    cases c : keyCmp p keys[i] with
    | lt => have h := neg.mp c;cases strict <;> simp [h.not_gt,h.not_ge]
    | eq => have h := eq.mp c;cases strict <;> simp [h]
    | gt => have h := pos.mp c;cases strict <;> simp [h,h.le]
  have mono (i j : ℕ) (hi : i<keys.length) (hj : j<keys.length) (ij : i ≤ j) (h : probe i) : probe j := by
    rw [cmp _ hi] at h
    rw [cmp _ hj]
    have ord := take_order p.length _ _ (sorted i j hi hj ij)
    cases strict
    · exact le_trans h ord
    · exact lt_of_lt_of_le h ord
  let cond (i : ℕ) := keys.length  ≤  i ∨ probe i = true
  have ex : ∃ i, cond i := ⟨keys.length,.inl le_rfl⟩
  let t := Nat.find ex
  have ht : t  ≤  keys.length := Nat.find_min' ex (.inl le_rfl)
  have condt : cond t := Nat.find_spec ex
  have hits (i : ℕ) (hi : i<keys.length) : probe i = true ↔ t ≤ i := by
    constructor
    · exact fun h => Nat.find_min' ex (.inr h)
    · intro h
      rcases condt with g|g
      · omega
      · exact mono t i (by omega) hi h g
  have pow : keys.length+1  ≤  2^Nat.clog 2 (keys.length+1) := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mp le_rfl
  obtain ⟨eq,count,frame⟩ := seek_spec (Nat.clog 2 (keys.length+1)) 0 keys.length t probe (by omega)
    (Nat.zero_le _) (by simpa using ht) (fun i _ h => hits i (by simpa using h))
  change (seek _ _ _ probe).1  ≤  _ ∧ _
  refine ⟨eq ▸ ht,count,fun i h => by simpa using (frame i h).2,?_⟩
  intro i hi
  change (seek _ _ _ probe).1  ≤  i ↔ _
  rw [eq,←hits i hi,cmp i hi]

theorem solution (p : List ℕ) (keys : List (List ℕ))
    (sorted : ∀ i j (hi : i<keys.length) (hj : j<keys.length), i ≤ j → keys[i] ≤ keys[j]) :
    let lo := run false p keys
    let hi := run true p keys
    lo.1  ≤  hi.1 ∧ hi.1  ≤  keys.length ∧
    (∀ i (valid : i < keys.length), (lo.1  ≤  i ∧ i < hi.1) ↔ p <+: keys[i]) ∧
    lo.2.length + hi.2.length  ≤  2*Nat.clog 2 (keys.length+1) ∧
    ∀ i ∈ lo.2 ++ hi.2, i < keys.length := by
  obtain ⟨lb,lc,lf,ls⟩ := cut false p keys sorted
  obtain ⟨hb,hc,hf,hs⟩ := cut true p keys sorted
  have order : (run false p keys).1  ≤  (run true p keys).1 := by
    by_contra! h
    have inb := h.trans_le lb
    exact h.not_ge ((ls _ inb).mpr ((hs _ inb).mp le_rfl).le)
  refine ⟨order,hb,?_,by omega,?_⟩
  · intro i valid
    rw [←not_le,ls i valid,hs i valid]
    change (p ≤ (keys[i]).take p.length ∧ ¬p < (keys[i]).take p.length) ↔ _
    rw [not_lt,←le_antisymm_iff]
    constructor
    · intro e
      exact e ▸ List.take_prefix _ _
    · rintro ⟨r,e⟩
      rw [←e];simp
  · intro i h
    exact (List.mem_append.mp h).elim (lf i) (hf i)
