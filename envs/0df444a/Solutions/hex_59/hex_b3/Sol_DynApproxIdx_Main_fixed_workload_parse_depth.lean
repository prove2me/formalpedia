-- Prove2me | solution 1 for DynApproxIdx.Main.fixed_workload_parse_depth
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T14:54:25.430069+00:00
-- url     : https://prove2.me/submissions/db72cf37-4bea-4f40-98c6-5a9f7c971acc

import Theorems.hex_20.hex_61.Thm_DynApproxIdx_Main_shared_recompression_depth
import Definitions.hex_c6.hex_56.Def_DynApproxIdx_Main_FixedParseFamily

open DynApproxIdx.Main

private theorem update_length (o : Op) (T : List ℕ) : (o.apply T).length ≤ T.length+1 := by
  cases o with
  | ins i x => simp [Op.apply]; omega
  | del i => exact (List.length_eraseIdx_le T i).trans (by omega)
  | qry _ _ => simp [Op.apply]

private theorem text_length (σ : List Op) (i : ℕ) : (textAt σ i).length ≤ σ.length := by
  have grow (ls : List Op) (T : List ℕ) :
      (ls.foldl (fun R o => o.apply R) T).length ≤ T.length+ls.length := by
    induction ls generalizing T with
    | nil => simp
    | cons o ls ih =>
      have h := ih (o.apply T)
      have := update_length o T
      simp only [List.foldl_cons,List.length_cons]
      omega
  have h := grow (σ.take i) []
  simpa [textAt] using h.trans (by simp)

private theorem map_bound {α : Type} (ls : List α) (fn : α → ℕ) (u : ℕ)
    (bound : ∀ x ∈ ls,fn x ≤ u) : (ls.map fn).sum ≤ ls.length*u := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    have hx := bound x (by simp)
    have h := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

private theorem append_edges (a b : ParseForest) :
    forestEdges (a++b)=forestEdges a + forestEdges b := by simp [forestEdges]

private theorem flat_edges {α : Type} (ls : List α) (g : α → ParseForest) :
    forestEdges (ls.flatMap g)=(ls.map (fun x => forestEdges (g x))).sum := by
  induction ls with
  | nil => simp [forestEdges]
  | cons x xs ih => simp [append_edges,ih]

private theorem source_info (s : ℕ) (σ : List Op) (ss : 2 ≤ s) (hl : σ.length ≤ 4*s) :
    (parseSources s σ).length ≤ 9*s ∧ ∀ T ∈ parseSources s σ,T.length ≤ 5*s := by
  let pick : Op → Option (List ℕ) := fun o => match o with
    | .qry _ P => if P.length ≤ 5*s then some P else none
    | _ => none
  have count := List.length_filterMap_le pick σ
  refine ⟨?_,?_⟩
  · change (List.replicate s 0 :: ((List.range (σ.length+1)).map (textAt σ) ++ σ.filterMap pick)).length ≤ _
    simp only [List.length_cons,List.length_append,List.length_map,List.length_range]
    omega
  · intro T ht
    rcases List.mem_cons.mp ht with rfl|rest
    · simp; omega
    rcases List.mem_append.mp rest with text|pat
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp text
      have := text_length σ i
      omega
    · change T ∈ σ.filterMap pick at pat
      obtain ⟨o,_,ho⟩ := List.mem_filterMap.mp pat
      cases o with
      | ins p x | del p => simp [pick] at ho
      | qry κ P =>
        by_cases short : P.length ≤ 5*s
        · simp [pick,short] at ho
          exact ho ▸ short
        · simp [pick,short] at ho

private theorem fragment_bound (T : List ℕ) :
    forestEdges (fragmentForest T) ≤ (T.length+1)^2*T.length := by
  let base := List.range (T.length+1)
  let row (a : ℕ) := base.map (fun b => (PMEdits.Main.frag T a b).map ParseSymbol.letter)
  have size (a : ℕ) : forestEdges (row a) ≤ (T.length+1)*T.length := by
    have H := map_bound base (fun b => (PMEdits.Main.frag T a b).length-1) T.length (by
      intro b _
      simp [PMEdits.Main.frag]
      omega)
    simpa [row,forestEdges,base,List.map_map,Function.comp_def] using H
  change forestEdges (base.flatMap row) ≤ _
  rw [flat_edges]
  have H := map_bound base (fun a => forestEdges (row a)) ((T.length+1)*T.length) (fun a _ => size a)
  simpa [base,pow_two,Nat.mul_assoc] using H

private theorem family_bound (s : ℕ) (σ : List Op) (ss : 2 ≤ s) (hl : σ.length ≤ 4*s) :
    forestEdges (workloadForest s σ) ≤ s^16 := by
  obtain ⟨number,lengths⟩ := source_info s σ ss hl
  have one (T : List ℕ) (ht : T.length ≤ 5*s) : forestEdges (fragmentForest T) ≤ 180*s^3 := by
    have bound : T.length+1 ≤ 6*s := by omega
    calc
      _ ≤ _ := fragment_bound T
      _ ≤ (6*s)^2 * (5*s) := Nat.mul_le_mul (Nat.pow_le_pow_left bound _) ht
      _ = _ := by ring
  unfold workloadForest
  rw [flat_edges]
  have total := map_bound (parseSources s σ) (fun T => forestEdges (fragmentForest T ++ fragmentForest T.reverse))
    (360*s^3) (by
      intro T hT
      have h := one T (lengths T hT)
      have j := one T.reverse (by simpa using lengths T hT)
      rw [append_edges]
      omega)
  calc
    _ ≤ _ := total
    _ ≤ (9*s)*(360*s^3) := Nat.mul_le_mul_right _ number
    _ = 3240*s^4 := by ring
    _ ≤ s^12*s^4 := Nat.mul_le_mul_right _ (le_trans (by decide : 3240 ≤ 2^12) (Nat.pow_le_pow_left ss 12))
    _ = _ := by ring

private theorem in_family {s a b : ℕ} {σ : List Op} {T U : List ℕ} (ht : T ∈ parseSources s σ)
    (hor : U ∈ [T,T.reverse]) (ha : a ≤ b) (hb : b ≤ U.length) :
    (PMEdits.Main.frag U a b).map ParseSymbol.letter ∈ workloadForest s σ := by
  have inside : (PMEdits.Main.frag U a b).map ParseSymbol.letter ∈ fragmentForest U :=
    List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨b,List.mem_range.mpr (by omega),rfl⟩⟩
  apply List.mem_flatMap.mpr
  refine ⟨T,ht,List.mem_append.mpr ?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hor
  rcases hor with rfl|rfl
  · exact Or.inl inside
  · exact Or.inr inside

theorem solution (k s b : ℕ) (σ : List Op) (hk : 1 ≤ k) (hs : RestrictedSeq k s σ) :
    (∀ i ≤ σ.length, ∀ U ∈ [textAt σ i,(textAt σ i).reverse], ∀ a z, a ≤ z → z ≤ U.length →
      (PMEdits.Main.frag U a z).map ParseSymbol.letter ∈ workloadForest s σ) ∧
    (∀ i κ P, σ[i]?=some (.qry κ P) → P.length ≤ (textAt σ i).length+k →
      ∀ U ∈ [P,P.reverse], ∀ a z, a ≤ z → z ≤ U.length →
       (PMEdits.Main.frag U a z).map ParseSymbol.letter ∈ workloadForest s σ) ∧
    forestEdges (workloadForest s σ) ≤ s^16 ∧
      depthTail (3*((b+16)*Nat.clog 2 s)) (workloadForest s σ) ≤ 1/(s : ℚ)^b := by
  have lb : 2^k ≤ s := hs.2.1
  have ss : 2 ≤ s := (Nat.pow_le_pow_right (by decide : 0<2) hk).trans lb
  have hl : σ.length ≤ 4*s := hs.2.2.1
  have card := family_bound s σ ss hl
  refine ⟨?_,?_,card,?_⟩
  · intro i hi U hu a z ha hz
    exact in_family (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr
      ⟨i,List.mem_range.mpr (by omega),rfl⟩)))) hu ha hz
  · intro i κ P ho hp U hU a z ha hz
    have short : P.length ≤ 5*s := by
      have := text_length σ i
      have := Nat.lt_two_pow_self (n := k)
      omega
    have src : P ∈ parseSources s σ := by
      apply List.mem_cons_of_mem
      apply List.mem_append.mpr
      apply Or.inr
      exact List.mem_filterMap.mpr ⟨.qry κ P, List.mem_of_getElem? ho,by simp [short]⟩
    exact in_family src hU ha hz
  · let N := (b+16)*Nat.clog 2 s
    let f := workloadForest s σ
    have pos : 0<(s:ℚ) := by exact_mod_cast (show 0 < s by omega)
    have clock : (s:ℚ) ≤ (2:ℚ)^(Nat.clog 2 s) := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) s
    have clockN : (s:ℚ)^(b+16) ≤ (2:ℚ)^N := by
      rw [show N=Nat.clog 2 s*(b+16) by exact Nat.mul_comm ..,pow_mul]
      exact pow_le_pow_left₀ pos.le clock _
    have scale : (3/4:ℚ)^(3*N) ≤ (1/2:ℚ)^N := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) N
    have budget : (forestEdges f : ℚ) ≤ (s:ℚ)^16 := by exact_mod_cast card
    calc
      depthTail (3*N) f ≤ (3/4:ℚ)^(3*N)*forestEdges f := (shared_recompression_depth f (3*N)).2
      _ ≤ (1/2:ℚ)^N*(s:ℚ)^16 := mul_le_mul scale budget (by positivity) (by positivity)
      _ = (s:ℚ)^16 / (2:ℚ)^N := by rw [div_pow,one_pow]; ring
      _ ≤ 1/(s:ℚ)^b := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        rw [one_mul,←pow_add,Nat.add_comm 16 b]
        exact clockN
