-- Prove2me | solution 1 for PrefixBlackBox.exact_recovery_requires_product
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:28:50.353881+00:00
-- url     : https://prove2.me/submissions/031ea991-2e69-48c3-ae7d-cd71e03052c3

import Definitions.hex_58.hex_3b.Def_B66P0301

open PrefixBlackBox

private def mask {q : Nat} (f : Fin q → List Bool) : Option (Fin q) → Fin q → Bool
  | none => fun _ => false
  | some i => answers f (f i)

private theorem encoded {q : Nat} (f : Fin q → List Bool) (s : List Bool) :
    ∃ i, answers f s = mask f i := by
  classical
  let yes := Finset.univ.filter (fun i : Fin q => f i <+: s)
  by_cases h : yes.Nonempty
  · obtain ⟨i,hi,hm⟩ := yes.exists_max_image (fun j => (f j).length) h
    have hi' : f i <+: s := (Finset.mem_filter.mp hi).2
    refine ⟨some i,funext (fun j => ?_)⟩
    change decide (f j <+: s) = decide (f j <+: f i)
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    constructor
    · intro hj
      rcases List.prefix_or_prefix_of_prefix hj hi' with a|a
      · exact a
      · rw [a.eq_of_length_le (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))]
    · intro hj; exact hj.trans hi'
  · refine ⟨none,funext (fun j => ?_)⟩
    have hj : ¬ f j <+: s := fun hh => h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩⟩
    simp [answers,mask,hj]

private theorem cover {qs : List Nat} (t : Tree qs) :
    ∃ s : Finset (List Bool), s.card ≤ capacity qs ∧ ∀ x, run t x ∈ s := by
  classical
  induction t with
  | leaf a => exact ⟨{a}, by simp [capacity],by simp [run]⟩
  | @ask q qs f next ih =>
    choose sets size incl using fun i : Option (Fin q) => ih (mask f i)
    refine ⟨Finset.univ.biUnion sets,?_,?_⟩
    · simpa [capacity] using Finset.card_biUnion_le_card_mul Finset.univ sets (capacity qs) (fun i _ => size i)
    · intro x; obtain ⟨i,hi⟩ := encoded f x
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simpa [run,hi] using incl i x⟩

private abbrev Word (b : Nat) := Fin b → Bool
private def omitted (b : Nat) : Word b := fun _ => false
private noncomputable def enumeration (b : Nat) :
    Fin (2^b-1) ≃ {w : Word b // w ≠ omitted b} := by
  classical apply Fintype.equivOfCardEq
  simp [Fintype.card_subtype_compl,Word]

private noncomputable def recoverBlock (b : Nat) (a : Fin (2^b-1) → Bool) : Word b := by
  classical exact if h : ∃ i, a i = true then (enumeration b h.choose).val else omitted b

private noncomputable def strategy (b : Nat) : (k : Nat) → List Bool → Tree (List.replicate k (2^b-1))
  | 0, known => .leaf known
  | k+1, known => .ask (fun i => known ++ List.ofFn (enumeration b i).val)
      (fun a => strategy b k (known ++ List.ofFn (recoverBlock b a)))

private theorem matchBlock {b : Nat} (known tail : List Bool) (word : Word b) :
    recoverBlock b (answers (fun i => known ++ List.ofFn (enumeration b i).val)
      (known ++ (List.ofFn word ++ tail))) = word := by
  classical
  let a := answers (fun i => known ++ List.ofFn (enumeration b i).val) (known ++ (List.ofFn word ++ tail))
  have iffword (i : Fin (2^b-1)) : a i = true ↔ (enumeration b i).val = word := by
    change decide (_ <+: _) = true ↔ _
    rw [decide_eq_true_eq,List.prefix_append_right_inj]
    have hh := @List.prefix_append_inj_of_length_eq Bool [] tail (List.ofFn (enumeration b i).val) (List.ofFn word) (by simp)
    simpa using hh
  change recoverBlock b a = word; unfold recoverBlock
  split_ifs with h
  · exact (iffword _).mp h.choose_spec
  · by_contra hd
    let v : {w : Word b // w ≠ omitted b} := ⟨word,Ne.symm hd⟩
    apply h; refine ⟨(enumeration b).symm v,(iffword _).2 ?_⟩
    simp [v]

private theorem strategy_correct (b k : Nat) (known s : List Bool) (hlen : s.length=k*b) :
    run (strategy b k known) (known ++ s) = known ++ s := by
  induction k generalizing known s with
  | zero => have := List.length_eq_zero_iff.mp (by simpa using hlen); subst s; simp [strategy,run]
  | succ k ih =>
    have hlen' : b ≤ s.length := by rw [hlen,Nat.succ_mul]; omega
    have ex (xs : List Bool) (hh : xs.length=b) : ∃ w : Word b, List.ofFn w=xs := by
      subst b; exact ⟨xs.get, List.ofFn_get _⟩
    obtain ⟨w,hw⟩ := ex (s.take b) (List.length_take_of_le hlen')
    have hs : s = List.ofFn w ++ s.drop b := by rw [hw,List.take_append_drop]
    have ht : (s.drop b).length = k*b := by simp [hlen,Nat.succ_mul]
    have equal := ih (known ++ List.ofFn w) (s.drop b) ht
    conv_lhs => arg 2; rw [hs]
    simp only [strategy,run,matchBlock]
    simpa [List.append_assoc,← hs] using equal

theorem solution (m : Nat) (qs : List Nat) (t : PrefixBlackBox.Tree qs) (exactly : PrefixBlackBox.recovers t m) (b k : Nat) :
    2^m ≤ PrefixBlackBox.capacity qs ∧
    (∃ u : PrefixBlackBox.Tree (List.replicate k (2^b-1)), PrefixBlackBox.recovers u (k*b)) ∧
    PrefixBlackBox.capacity (List.replicate k (2^b-1)) = 2^(k*b) := by
  classical
  obtain ⟨s,hs,ha⟩ := cover t
  have bound : Fintype.card (Word m) ≤ s.card := by
    let f (v : Word m) : ↥s := ⟨List.ofFn v, by rw [← exactly (List.ofFn v) (by simp)]; apply ha⟩
    simpa using Fintype.card_le_of_injective f (fun u v eq => List.ofFn_injective (congrArg Subtype.val eq))
  refine ⟨by simpa [Word,Fintype.card_fun] using bound.trans hs,⟨strategy b k [],?_⟩,?_⟩
  · intro s hlen; simpa using strategy_correct b k [] s hlen
  · have hp : 0 < (2:Nat)^b := Nat.pow_pos (by decide)
    have e : 2^b-1+1=2^b := by omega
    simp [capacity,e,pow_mul,Nat.mul_comm k b]
