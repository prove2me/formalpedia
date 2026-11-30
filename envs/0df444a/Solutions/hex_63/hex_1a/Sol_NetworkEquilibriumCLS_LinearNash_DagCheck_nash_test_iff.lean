-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.DagCheck.nash_test_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:57:13.261297+00:00
-- url     : https://prove2.me/submissions/3889e1ec-1902-405f-9a7e-a94d00a334e9

import Theorems.hex_b5.hex_8d.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_bf_spec

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.DagCheck

theorem CK_scaleN (q : ℚ) (D : ℕ) (hq : 0 ≤ q) (hd : q.den ∣ D) : (scaleN q D : ℚ) = q * D := by
  unfold scaleN
  obtain ⟨c, rfl⟩ := hd
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [Nat.mul_div_cancel_left _ q.pos]
  have hnum : (0 : ℤ) ≤ q.num := Rat.num_nonneg.2 hq
  rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
  rw [show ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) by exact_mod_cast Int.toNat_of_nonneg hnum]

theorem CK_dvd_prod (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ∣ l.prod := List.dvd_prod hx

theorem CK_dP_pos (a : AData) : 0 < dP a := by
  unfold dP
  apply List.prod_pos
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨en, -, rfl⟩ := hx
  exact en.2.pos

theorem CK_dA_pos (d : NData) : 0 < dA d := by
  unfold dA
  apply List.prod_pos
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨e, -, rfl⟩ := hx
  exact (eA d e).pos

theorem CK_den_dvd_dP (a : AData) (j : ℕ) (en : List ℕ × ℚ) (hen : en ∈ entries a j) :
    en.2.den ∣ dP a := by
  apply CK_dvd_prod
  simp only [List.mem_map, List.mem_flatten]
  refine ⟨en, ⟨entries a j, ?_, hen⟩, rfl⟩
  unfold entries at hen ⊢
  by_cases hj : j < a.length
  · rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  · rw [List.getD_eq_default _ _ (by omega)] at hen; simp at hen

theorem CK_eA_den_dvd (d : NData) (e : ℕ) : (eA d e).den ∣ dA d := by
  by_cases he : e < nE d
  · apply CK_dvd_prod; simp only [List.mem_map, List.mem_range]; exact ⟨e, he, rfl⟩
  · have : eA d e = 0 := by
      unfold eA nE at *; rw [List.getD_eq_default _ _ (by omega)]
    rw [this]; simp

theorem CK_sum_filter_ne (n : ℕ) (i : Fin n) (f : ℕ → ℚ) :
    (((List.range n).filter (· ≠ i.val)).map f).sum = ∑ j ∈ Finset.univ.erase i, f j.val := by
  have h1 : (((List.range n).filter (· ≠ i.val)).map f).sum =
      ∑ j ∈ (Finset.range n).erase i.val, f j := by
    rw [← List.sum_toFinset _ ((List.nodup_range).filter _)]
    congr 1
    ext j; simp [Finset.mem_erase, and_comm]
  rw [h1, Finset.sum_erase_eq_sub (Finset.mem_range.2 i.isLt),
    Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_eq_sum_range (fun j => f j) n]

theorem CK_entries_ofFn (G : Network) (a : SparseAnswer G) (j : Fin G.players) :
    entries (List.ofFn a) j.val = a j := by
  simp [entries, List.getD_eq_getElem?_getD]

theorem CK_useN_list (l : List (List ℕ × ℚ)) (D e : ℕ) (hl : ∀ en ∈ l, 0 ≤ en.2 ∧ en.2.den ∣ D) :
    (((l.map fun en => if e ∈ en.1 then scaleN en.2 D else 0).sum : ℕ) : ℚ) =
      D * (l.map fun en => if e ∈ en.1 then en.2 else 0).sum := by
  induction l with
  | nil => simp
  | cons en l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)), mul_add]
    congr 1
    split_ifs
    · rw [CK_scaleN _ _ (hl en (by simp)).1 (hl en (by simp)).2]; ring
    · simp

theorem CK_eA_nonneg (G : Network) (hG : NetworkValid G) (e : ℕ) : 0 ≤ eA (dataOf G) e := by
  by_cases he : e < G.edges
  · have : eA (dataOf G) e = G.alpha ⟨e, he⟩ := by
      simp only [eA]; rw [List.getD_eq_getElem _ _ (by simp [dataOf, he])]; simp [dataOf]
    rw [this]; exact hG.2.2.1 _
  · simp only [eA]; rw [List.getD_eq_default _ _ (by simp [dataOf]; omega)]

theorem CK_wN (G : Network) (hG : NetworkValid G) (a : SparseAnswer G)
    (ha : ∀ i, ∀ en ∈ a i, 0 ≤ en.2) (i : Fin G.players) (e : ℕ) :
    (wN (dataOf G) (List.ofFn a) i.val e : ℚ) = dA (dataOf G) * dP (List.ofFn a) *
      (eA (dataOf G) e * (1 + ∑ j ∈ Finset.univ.erase i,
        ((a j).map fun f => if e ∈ f.1 then f.2 else 0).sum)) := by
  unfold wN
  have hnP : nP (dataOf G) = G.players := by simp [nP, dataOf]
  rw [Nat.cast_mul, CK_scaleN _ _ (CK_eA_nonneg G hG e) (CK_eA_den_dvd _ e), Nat.cast_add,
    Nat.cast_list_sum, List.map_map, hnP]
  rw [CK_sum_filter_ne G.players i (Nat.cast ∘ fun j => useN (List.ofFn a) j e)]
  have : ∀ j : Fin G.players, ((Nat.cast ∘ fun j => useN (List.ofFn a) j e) j.val : ℚ) =
      dP (List.ofFn a) * ((a j).map fun f => if e ∈ f.1 then f.2 else 0).sum := by
    intro j
    simp only [Function.comp, useN]
    rw [CK_entries_ofFn]
    apply CK_useN_list
    intro en hen
    refine ⟨ha j en hen, CK_den_dvd_dP _ j.val en ?_⟩
    rw [CK_entries_ofFn]; exact hen
  rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.mul_sum]
  ring

theorem CK_isPath_nodup (G : Network) (i : Fin G.players) (es : List (Fin G.edges))
    (h : IsPath G i es) : es.Nodup := by
  obtain ⟨vs, hnd, hlen, hhd, -, hj⟩ := h
  have hvs : vs = G.source i :: es.map G.head := by
    apply List.ext_getElem?
    intro n
    cases n with
    | zero => rw [List.head?_eq_getElem?] at hhd; simp [hhd]
    | succ n =>
      by_cases hn : n < es.length
      · rw [(hj ⟨n, hn⟩).2]; simp [hn]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  rw [hvs] at hnd
  exact (List.nodup_cons.1 hnd).2.of_map _

theorem CK_sum_le_total (n : ℕ) (w : ℕ → ℕ) (es : List (Fin n)) (h : es.Nodup) :
    (es.map fun e => w e.val).sum ≤ ((List.range n).map w).sum := by
  rw [← List.sum_toFinset _ h, ← List.sum_toFinset _ List.nodup_range]
  rw [List.toFinset_range, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem solution (G : Network) (hG : NetworkValid G) (hD : NetworkDAG G)
    (a : SparseAnswer G)
    (ha : ∀ i, (∀ en ∈ a i, PathListValid G i en.1 ∧ 0 ≤ en.2) ∧ ((a i).map Prod.snd).sum = 1)
    (i : Fin G.players) :
    expN (dataOf G) (List.ofFn a) i.val ≤ dP (List.ofFn a) * bestN (dataOf G) (List.ofFn a) i.val ↔
      ∀ es : List (Fin G.edges), IsPath G i es →
        ((a i).map fun en => en.2 * (en.1.map fun e => eA (dataOf G) e *
            (1 + ∑ j ∈ Finset.univ.erase i, ((a j).map fun f => if e ∈ f.1 then f.2 else 0).sum)).sum).sum ≤
        (es.map fun e => eA (dataOf G) e.val *
            (1 + ∑ j ∈ Finset.univ.erase i, ((a j).map fun f => if e.val ∈ f.1 then f.2 else 0).sum)).sum := by
  set W : ℕ → ℚ := fun e => eA (dataOf G) e *
    (1 + ∑ j ∈ Finset.univ.erase i, ((a j).map fun f => if e ∈ f.1 then f.2 else 0).sum) with hW
  set A := List.ofFn a
  set d := dataOf G
  have hp : ∀ i, ∀ en ∈ a i, 0 ≤ en.2 := fun i en hen => ((ha i).1 en hen).2
  have hDA : (0 : ℚ) < dA d := by exact_mod_cast CK_dA_pos d
  have hDP : (0 : ℚ) < dP A := by exact_mod_cast CK_dP_pos A
  have hw : ∀ e, (wN d A i.val e : ℚ) = dA d * dP A * W e := fun e => CK_wN G hG a hp i e
  have hcost : ∀ l : List ℕ, (costN d A i.val l : ℚ) = dA d * dP A * (l.map W).sum := by
    intro l
    unfold costN
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro e _; exact hw e
  have hexp : (expN d A i.val : ℚ) = dP A * (dA d * dP A) *
      ((a i).map fun en => en.2 * (en.1.map W).sum).sum := by
    unfold expN
    rw [CK_entries_ofFn, Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro en hen
    simp only [Function.comp, Nat.cast_mul]
    rw [CK_scaleN _ _ (hp i en hen) (CK_den_dvd_dP A i.val en (by rw [CK_entries_ofFn]; exact hen)),
      hcost]
    ring
  -- Bellman–Ford facts
  have hpS : pS d i.val = (G.source i).val := by
    simp only [pS, d]; rw [List.getD_eq_getElem _ _ (by simp [dataOf])]; simp [dataOf]
  have hpT : pT d i.val = (G.sink i).val := by
    simp only [pT, d]; rw [List.getD_eq_getElem _ _ (by simp [dataOf])]; simp [dataOf]
  have hnE : nE d = G.edges := by simp [nE, d, dataOf]
  have hbf := bf_spec G hD (wN d A i.val) (1 + ((List.range (nE d)).map (wN d A i.val)).sum) 0 i
  have hbest : bestN d A i.val = (bf (dataOf G) (wN d A i.val) (G.source i).val
      (1 + ((List.range (nE d)).map (wN d A i.val)).sum)).getD (G.sink i).val 0 := by
    unfold bestN; rw [hpS, hpT]
  rw [← hbest] at hbf
  have hpathcost : ∀ es : List (Fin G.edges), ((es.map fun e => wN d A i.val e.val).sum : ℚ) =
      dA d * dP A * (es.map fun e => W e.val).sum := by
    intro es
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro e _; exact hw e.val
  obtain ⟨es0, hes0⟩ := hG.2.2.2 i
  have hlt : bestN d A i.val < 1 + ((List.range (nE d)).map (wN d A i.val)).sum := by
    have h1 := hbf.1 es0 hes0
    have h2 := CK_sum_le_total G.edges (wN d A i.val) es0 (CK_isPath_nodup G i es0 hes0)
    rw [hnE]; omega
  obtain ⟨esS, hesS, hsS⟩ := hbf.2 hlt
  have hkey : (0 : ℚ) < dP A * (dA d * dP A) := mul_pos hDP (mul_pos hDA hDP)
  constructor
  · intro h es hes
    have h1 : (expN d A i.val : ℚ) ≤ dP A * bestN d A i.val := by exact_mod_cast h
    have h2 : (bestN d A i.val : ℚ) ≤ (es.map fun e => wN d A i.val e.val).sum := by
      exact_mod_cast hbf.1 es hes
    rw [hpathcost] at h2
    rw [hexp] at h1
    have h3 : dP A * (dA d * dP A) * ((a i).map fun en => en.2 * (en.1.map W).sum).sum ≤
        dP A * (dA d * dP A) * (es.map fun e => W e.val).sum := by
      calc _ ≤ dP A * (bestN d A i.val : ℚ) := h1
        _ ≤ dP A * (dA d * dP A * (es.map fun e => W e.val).sum) :=
          mul_le_mul_of_nonneg_left h2 hDP.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 hkey
  · intro h
    have h1 := h esS hesS
    have h2 : ((esS.map fun e => wN d A i.val e.val).sum : ℚ) ≤ bestN d A i.val := by
      exact_mod_cast hsS
    rw [hpathcost] at h2
    have h3 : (expN d A i.val : ℚ) ≤ dP A * bestN d A i.val := by
      rw [hexp]
      calc _ ≤ dP A * (dA d * dP A) * (esS.map fun e => W e.val).sum :=
            mul_le_mul_of_nonneg_left h1 hkey.le
        _ = dP A * (dA d * dP A * (esS.map fun e => W e.val).sum) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hDP.le
    exact_mod_cast h3
