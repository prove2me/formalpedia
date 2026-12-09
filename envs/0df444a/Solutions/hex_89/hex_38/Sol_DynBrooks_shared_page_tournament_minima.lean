-- Prove2me | solution 1 for DynBrooks.shared_page_tournament_minima
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:56:44.066887+00:00
-- url     : https://prove2.me/submissions/8f0313ef-3560-43d6-aa69-5372f3bfaf8a

import Definitions.hex_27.hex_8d.Def_DynBrooks_SharedPageTournaments

open DynBrooks

private theorem local_repair (n : ℕ) (keys cache : ℕ → ℕ) (i : ℕ) (hi : i ≤ n)
    (other : ∀ j, 0 < j → j ≤ n → j ≠ i → cache j = bankNodeMin n keys cache j) :
    TournamentValid n keys (refreshTournament n keys cache i) := by
  induction i using Nat.strong_induction_on generalizing cache with
  | h i ih =>
    by_cases zero : i=0
    · subst i
      simpa [refreshTournament,tournamentPath,TournamentValid] using
        (fun j hj hle => other j hj hle (by omega))
    · let c' := Function.update cache i (bankNodeMin n keys cache i)
      have unwind : refreshTournament n keys cache i = refreshTournament n keys c' (i/2) := by
        unfold refreshTournament
        rw [tournamentPath,dif_neg zero]
        rfl
      rw [unwind]
      refine ih (i/2) (by omega) c' (by omega) ?_
      intro j jpos jle jne
      have left : 2*j≠i := by omega
      have right : 2*j+1≠i := by omega
      have same : bankNodeMin n keys c' j = bankNodeMin n keys cache j := by
        simp [bankNodeMin,c',Function.update_of_ne left,Function.update_of_ne right]
      rw [same]
      by_cases ji : j=i
      · subst j
        simp [c']
      · simpa [c',Function.update_of_ne ji] using other j jpos jle ji

private theorem change_key (n : ℕ) (keys cache : ℕ → ℕ) (valid : TournamentValid n keys cache)
    (i v : ℕ) (hi : i ≤ n) :
    TournamentValid n (Function.update keys i v)
      (refreshTournament n (Function.update keys i v) cache i) := by
  apply local_repair _ _ _ _ hi
  intro j hj hle jne
  simpa [bankNodeMin,Function.update_of_ne jne] using valid j hj hle

private theorem increase (n : ℕ) (keys cache : ℕ → ℕ) (valid : TournamentValid n keys cache)
    (v : ℕ) : TournamentValid (n+1) (insertedKeys n keys v) (insertedCache n keys cache v) := by
  unfold insertedCache
  apply local_repair _ _ _ _ (by omega)
  intro j hj hle jne
  have left : 2*j ≠ n+1 := by omega
  have right : 2*j+1 ≠ n+1 := by omega
  by_cases last : j=n+1
  · subst j
    simp [bankNodeMin,insertedKeys,show ¬2*(n+1) ≤ n+1 by omega,show ¬2*(n+1)+1 ≤ n+1 by omega]
  · have cl : (2*j ≤ n+1) = (2*j ≤ n) := propext (by omega)
    have cr : (2*j+1 ≤ n+1) = (2*j+1 ≤ n) := propext (by omega)
    simpa [bankNodeMin,insertedKeys,Function.update_of_ne last,Function.update_of_ne left,
      Function.update_of_ne right,cl,cr] using valid j hj (by omega)

private theorem decrease (n : ℕ) (keys cache : ℕ → ℕ) (valid : TournamentValid n keys cache)
    (hn : 0 < n) : TournamentValid (n-1) keys (refreshTournament (n-1) keys cache (n/2)) := by
  apply local_repair _ _ _ _ (by omega)
  intro j hj hle jne
  have cl : (2*j ≤ n-1) = (2*j ≤ n) := propext (by omega)
  have cr : (2*j+1 ≤ n-1) = (2*j+1 ≤ n) := propext (by omega)
  simpa [bankNodeMin,cl,cr] using valid j hj (by omega)

private theorem comes_from (n : ℕ) (keys cache : ℕ → ℕ) (i : ℕ) :
    bankNodeMin n keys cache i = keys i ∨
    (2*i ≤ n ∧ bankNodeMin n keys cache i = cache (2*i)) ∨
    (2*i+1 ≤ n ∧ bankNodeMin n keys cache i = cache (2*i+1)) := by
  unfold bankNodeMin
  split_ifs <;> omega

private theorem attained (n : ℕ) (keys cache : ℕ → ℕ) (valid : TournamentValid n keys cache)
    (i : ℕ) (hi : 0 < i) (hle : i≤n) :
    ∃ j, i ≤ j ∧ j ≤ n ∧ cache i = keys j := by
  have eq := valid i hi hle
  rcases comes_from n keys cache i with iKey|⟨hl,el⟩|⟨hr,er⟩
  · exact ⟨i,le_rfl,hle,eq.trans iKey⟩
  · obtain ⟨j,hj,hjn,hit⟩ := attained n keys cache valid (2*i) (by omega) hl
    exact ⟨j,by omega,hjn,eq.trans (el.trans hit)⟩
  · obtain ⟨j,hj,hjn,hit⟩ := attained n keys cache valid (2*i+1) (by omega) hr
    exact ⟨j,by omega,hjn,eq.trans (er.trans hit)⟩
termination_by n-i
decreasing_by all_goals omega

private theorem root_smaller (n : ℕ) (keys cache : ℕ → ℕ) (valid : TournamentValid n keys cache)
    (i : ℕ) (hi : 0 < i) (hle : i ≤ n) : cache 1 ≤ cache i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases first : i=1
    · simp [first]
    let p := i/2
    have pp : 0 < p := by dsimp [p]; omega
    have pl : p < i := by dsimp [p]; omega
    refine (ih p pl pp (by omega)).trans ?_
    rw [valid p pp (by omega),bankNodeMin]
    by_cases lc : 2*p=i
    · rw [lc,if_pos hle]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · have rc : 2*p+1=i := by dsimp [p] at *; omega
      rw [rc,if_pos hle]
      exact (min_le_right _ _).trans (min_le_right _ _)

private theorem root_minimum (n : ℕ) (keys cache : ℕ → ℕ) (valid : TournamentValid n keys cache)
    (hn : 0 < n) : cache 1 ∈ denseKeys n keys ∧ ∀ k ∈ denseKeys n keys, cache 1 ≤ k := by
  obtain ⟨i,lo,hi,atKey⟩ := attained n keys cache valid 1 (by decide) hn
  refine ⟨Finset.mem_image.mpr ⟨i,Finset.mem_Icc.mpr ⟨lo,hi⟩,atKey.symm⟩,?_⟩
  intro k hk
  obtain ⟨j,mem,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp mem
  have edge : cache j ≤ keys j := (valid j lo hi).le.trans (min_le_left _ _)
  exact (root_smaller n keys cache valid j lo hi).trans edge

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem slot_half (k : ℕ) : directorySlot k / 2 = k / 2 := by
  calc
    _ = (k ||| 1) >>> 1 := by simp [directorySlot,Nat.shiftRight_eq_div_pow]
    _ = (k >>> 1) ||| (1 >>> 1) := Nat.shiftRight_or_distrib
    _ = _ := by simp [Nat.shiftRight_eq_div_pow]

private theorem mem_keys {w} {c : BankConfig w} {b k} :
    k ∈ bankKeys c b ↔ c.cells (b,k)≠0 := by
  constructor
  · intro hm
    obtain ⟨⟨j,a⟩,h,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨h,pc⟩ := Finset.mem_filter.mp h
    change j=b at pc
    subst j
    exact Finsupp.mem_support_iff.mp h
  · intro h
    exact Finset.mem_image.mpr ⟨(b,k),Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h,rfl⟩,rfl⟩

private theorem local_smaller {w} (cells : (ℕ × ℕ) →₀ BitVec w) (b k : ℕ) (h : cells (b,k)≠0) :
    bankPageMinimum cells b (directorySlot k) ≤ k := by
  dsimp only [bankPageMinimum]
  rw [slot_half]
  by_cases first : 2*(k/2)=k
  · rw [first,if_pos h]
  · have eq : 2*(k/2)+1=k := by omega
    rw [eq,if_pos h]
    split <;> omega

private theorem full_root {w : ℕ} (c : BankConfig w) (pages : List ℕ) (live : LiveDirectoryPages c.cells pages)
    (bound : ∀ a∈c.cells.support, a.2<2^w) (b : ℕ) (cache : ℕ → ℕ)
    (hv : TournamentValid pages.length (sharedRowKeys c.cells pages b) cache) (non : (bankKeys c b).Nonempty) :
    cache 1=(bankKeys c b).min' non := by
  let K := bankKeys c b
  let key := K.min' non
  have kin : key∈K := Finset.min'_mem _ _
  have kp : directorySlot key∈pages := by
    apply List.mem_toFinset.mp
    rw [live.2]
    exact Finset.mem_image.mpr ⟨(b,key),Finsupp.mem_support_iff.mpr (mem_keys.mp kin),rfl⟩
  let i := pages.idxOf (directorySlot key)+1
  have ilt := List.idxOf_lt_length_of_mem kp
  have ilim : 1 ≤ i ∧ i≤pages.length := by dsimp [i]; omega
  have nn : 0<pages.length := by omega
  obtain ⟨atRoot,least⟩ := root_minimum _ _ _ hv nn
  have a : sharedRowKeys c.cells pages b i=bankPageMinimum c.cells b (directorySlot key) := by
    simp [sharedRowKeys,i,List.getElem?_idxOf kp]
  have upper : cache 1≤key := by
    have mem : sharedRowKeys c.cells pages b i ∈ denseKeys pages.length (sharedRowKeys c.cells pages b) :=
      Finset.mem_image.mpr ⟨i,Finset.mem_Icc.mpr ilim,rfl⟩
    exact (least _ mem).trans (a ▸ local_smaller c.cells b key (mem_keys.mp kin))
  apply le_antisymm upper
  by_cases maxed : cache 1=2^w-1
  · have h := bound (b,key) (Finsupp.mem_support_iff.mpr (mem_keys.mp kin))
    change key<2^w at h
    change key≤cache 1
    omega
  · apply Finset.min'_le
    obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp atRoot
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    have jl : j-1<pages.length := by omega
    let bucket := pages[j-1]
    have val : bankPageMinimum c.cells b bucket=cache 1 := by
      simpa [sharedRowKeys,show j≠0 by omega,List.getElem?_eq_getElem jl,bucket] using ej
    rw [← val]
    apply mem_keys.mpr
    dsimp only [bankPageMinimum] at val ⊢
    by_cases first : c.cells (b,2*(bucket/2))≠0
    · rwa [if_pos first]
    · rw [if_neg first] at val ⊢
      by_cases second : c.cells (b,2*(bucket/2)+1)≠0
      · rwa [if_pos second]
      · rw [if_neg second] at val
        exact (maxed val.symm).elim

private theorem other_cell {w} (cells : (ℕ × ℕ) →₀ BitVec w) (target k bank q : ℕ) (v : BitVec w)
    (odd : q%2=1) (other : bank≠target ∨ q≠directorySlot k) :
    bankPageMinimum (cells.update (target,k) v) bank q=bankPageMinimum cells bank q := by
  have so := slot_odd k
  have sh := slot_half k
  have neq (p : ℕ) (hp : p<2) : (bank,2*(q/2)+p) ≠ (target,k) := by
    intro eq
    have bh := congrArg Prod.fst eq
    have kh := congrArg Prod.snd eq
    change bank=target at bh
    change 2*(q/2)+p=k at kh
    rcases other with out|out
    · exact out bh
    · apply out; omega
  have a : (bank,2*(q/2)) ≠ (target,k) := by simpa using neq 0 (by decide)
  have b := neq 1 (by decide)
  simp only [bankPageMinimum,Finsupp.update_apply,if_neg a,if_neg b]

private theorem replacement {w} (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ)
    (target k r bank : ℕ) (v : BitVec w) (cache : ℕ → ℕ) (nd : pages.Nodup)
    (odd : ∀q∈pages,q%2=1) (found : pages[r]?=some (directorySlot k))
    (valid : TournamentValid pages.length (sharedRowKeys cells pages bank) cache) :
    let keys := sharedRowKeys (cells.update (target,k) v) pages bank
    TournamentValid pages.length keys (if bank=target then refreshTournament pages.length keys cache (r+1) else cache) := by
  let keys := sharedRowKeys (cells.update (target,k) v) pages bank
  let old := sharedRowKeys cells pages bank
  have hr := (List.getElem?_eq_some_iff.mp found).1
  have same (j : ℕ) (outside : bank≠target ∨ j≠r+1) : keys j=old j := by
    by_cases zero : j=0
    · simp [keys,old,sharedRowKeys,zero]
    · cases pos : pages[j-1]? with
      | none => simp [keys,old,sharedRowKeys,zero,pos]
      | some q =>
        simp only [keys,old,sharedRowKeys,if_neg zero,pos]
        apply other_cell _ _ _ _ _ _ (odd _ (List.mem_of_getElem? pos))
        rcases outside with h|h
        · exact Or.inl h
        · right
          rintro rfl
          obtain ⟨ji,eqj⟩ := List.getElem?_eq_some_iff.mp pos
          obtain ⟨ri,eqr⟩ := List.getElem?_eq_some_iff.mp found
          have idx : j-1=r := nd.getElem_inj_iff.mp (eqj.trans eqr.symm)
          omega
  change TournamentValid pages.length keys (if bank=target then refreshTournament pages.length keys cache (r+1) else cache)
  by_cases bt : bank=target
  · rw [if_pos bt]
    have eq : keys=Function.update old (r+1) (keys (r+1)) := by
      funext j
      by_cases ji : j=r+1
      · subst j; simp
      · rw [Function.update_of_ne ji]; exact same j (Or.inr ji)
    change TournamentValid pages.length keys (refreshTournament pages.length keys cache (r+1))
    rw [eq]
    exact change_key _ _ _ valid _ _ (by omega)
  · rw [if_neg bt]
    have eq : keys=old := funext fun j => same j (Or.inl bt)
    change TournamentValid pages.length keys cache
    rwa [eq]

private theorem cache_congr {n : ℕ} {a b c : ℕ → ℕ} (same : ∀j, 0<j → j≤n → a j=b j)
    (valid : TournamentValid n a c) : TournamentValid n b c := by
  intro j hj hi
  simpa only [bankNodeMin,same j hj hi] using valid j hj hi

private theorem append_row {w} (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ)
    (b bucket : ℕ) (cache : ℕ → ℕ) (valid : TournamentValid pages.length (sharedRowKeys cells pages b) cache) :
    TournamentValid (pages.length+1) (sharedRowKeys cells (pages++[bucket]) b)
      (insertedCache pages.length (sharedRowKeys cells pages b) cache (bankPageMinimum cells b bucket)) := by
  apply cache_congr _ (increase _ _ _ valid _)
  intro j hj hi
  by_cases last : j=pages.length+1
  · subst j
    simp [insertedKeys,sharedRowKeys]
  · have jr : j-1<pages.length := by omega
    simp only [insertedKeys,Function.update_of_ne last,sharedRowKeys,if_neg (by omega : j≠0),
      List.getElem?_append_left jr]

private theorem erase_any (n : ℕ) (keys cache : ℕ → ℕ) (hn : 0<n)
    (valid : TournamentValid n keys cache) (row : ℕ) :
    TournamentValid (n-1) (erasedKeys n keys row) (erasedCache n keys cache row) := by
  have smaller := decrease n keys cache valid hn
  by_cases replace : row<n
  · simpa [erasedCache,erasedKeys,replace] using change_key (n-1) keys _ smaller row (keys n) (by omega)
  · simpa [erasedCache,erasedKeys,replace] using smaller

private theorem shrink_row {w} (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ) (r moved b : ℕ)
    (cache : ℕ → ℕ) (hr : r<pages.length) (htop : pages[pages.length-1]?=some moved)
    (valid : TournamentValid pages.length (sharedRowKeys cells pages b) cache) :
    TournamentValid (pages.length-1) (sharedRowKeys cells (compactPageOrder pages r moved) b)
      (erasedCache pages.length (sharedRowKeys cells pages b) cache (r+1)) := by
  apply cache_congr _ (erase_any _ _ _ (by omega) valid _)
  intro j hj hi
  have existsOld : j-1<pages.length-1 := by omega
  have there : pages.length≠0 := by omega
  by_cases target : j=r+1
  · subst j
    have rfits : r<pages.length-1 := by omega
    have lt : r+1<pages.length := by omega
    simp [erasedKeys,lt,compactPageOrder,sharedRowKeys,rfits,there,htop]
  · have diff : r≠j-1 := by omega
    have appear : (compactPageOrder pages r moved)[j-1]?=pages[j-1]? := by
      rw [compactPageOrder,List.getElem?_set,if_neg diff,List.getElem?_dropLast,if_pos existsOld]
    unfold erasedKeys
    split <;> simp [Function.update_of_ne target,sharedRowKeys,appear]

theorem solution : SharedPageTournamentSpec := by
  exact ⟨fun _ => full_root,fun _ => replacement,fun _ => append_row,fun _ => shrink_row⟩
