-- Prove2me | solution 2 for SetColoringErdosGyarfasSharp.f4_hypergraph_family_a_packing_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:41:01.854829+00:00
-- url     : https://prove2.me/submissions/73a4aef1-d83e-4022-a381-f76036923d06

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR
import Theorems.hex_0a.hex_d5.Thm_SetColoringErdosGyarfasSharp_countFin_le
import Theorems.hex_9c.hex_25.Thm_SetColoringErdosGyarfasSharp_disjoint_4sets_length_bound
import Theorems.hex_18.hex_c0.Thm_SetColoringErdosGyarfasSharp_sumNat_le
import Theorems.hex_a7.hex_53.Thm_SetColoringErdosGyarfasSharp_unionCardFin_append_le
import Theorems.hex_68.hex_f4.Thm_SetColoringErdosGyarfasSharp_unionCardFin_pair_overlap_le
import Theorems.hex_e7.hex_b7.Thm_SetColoringErdosGyarfasSharp_unionCardFin_take_le

open SetColoringErdosGyarfasSharp

theorem solution {n d : Nat} (hd : 1 ≤ d) (hn : 4 * d + 3 ≤ n)
    (H : List (Fin n → Bool))
    (h4 : ∀ e, e ∈ H → countFin n e = 4)
    (hforb : ∀ (idxs : List Nat), idxs.length = d + 1 →
      (∀ x, x ∈ idxs → x < H.length) →
      (∀ a b (ha : a < idxs.length) (hb : b < idxs.length), a < b → idxs[a] ≠ idxs[b]) →
      4 * d + 3 < unionCardFin (idxs.map (fun k => H.getD k (fun _ => false)))) :
    H.length ≤ n / 4 := by
  by_cases hsmall : H.length ≤ d
  · omega
  · have hge : d + 1 ≤ H.length := by omega
    have hdisj : ∀ i j (hi : i < H.length) (hj : j < H.length), i < j →
        ∀ v : Fin n, ¬ (H[i] v = true ∧ H[j] v = true) := by
      intro i j hi hj hij v ⟨hvi, hvj⟩
      -- Build d + 1 distinct indices: [i, j] ++ first (d - 1) indices of List.range H.length excluding i, j
      let others := ((List.range H.length).filter (fun k => k != i && k != j)).take (d - 1)
      have hfilt_len : d - 1 ≤ ((List.range H.length).filter (fun k => k != i && k != j)).length := by
        -- Count of elements in [0, H.length) equal to i or j is at most 2, so filter has >= H.length - 2 >= d - 1
        have hcount_all : ∀ L : List Nat,
            L.length = (L.filter (fun k => k != i && k != j)).length +
                       (L.filter (fun k => !(k != i && k != j))).length := by
          intro L
          induction L with
          | nil => rfl
          | cons x t iht =>
            simp only [List.length_cons, List.filter_cons]
            rcases Bool.eq_false_or_eq_true (x != i && x != j) with hb | hb <;>
              simp [hb, iht] <;> omega
        have hbad_le2 : ((List.range H.length).filter (fun k => !(k != i && k != j))).length ≤ 2 := by
          have hsub : ∀ m, ((List.range m).filter (fun k => !(k != i && k != j))).length =
              sumNat m (fun k => if k = i ∨ k = j then 1 else 0) := by
            intro m
            induction m with
            | zero => rfl
            | succ r ihr =>
              rw [List.range_succ, List.filter_append, List.length_append, ihr, sumNat]
              simp only [List.filter_cons, List.filter_nil]
              by_cases h : r = i ∨ r = j
              · have hb : (!(r != i && r != j)) = true := by
                  rcases h with rfl | rfl <;> simp
                simp [hb, h]
              · have hb : (!(r != i && r != j)) = false := by
                  have h1 : (r != i) = true := bne_iff_ne.mpr (fun hri => h (Or.inl hri))
                  have h2 : (r != j) = true := bne_iff_ne.mpr (fun hrj => h (Or.inr hrj))
                  simp [h1, h2]
                simp [hb, h]
          rw [hsub]
          have hle_sum : sumNat H.length (fun k => if k = i ∨ k = j then 1 else 0) ≤
              sumNat H.length (fun k => if k = i then 1 else 0) + sumNat H.length (fun k => if k = j then 1 else 0) := by
            rw [← sumNat_add]
            apply sumNat_le; intro k _
            by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj]
          rw [sumNat_indicator_eq H.length i 1 hi, sumNat_indicator_eq H.length j 1 hj] at hle_sum
          exact hle_sum
        have htot := hcount_all (List.range H.length)
        rw [List.length_range] at htot
        omega
      have hothers_len : others.length = d - 1 := by
        simp only [others, List.length_take]
        omega
      let idxs : List Nat := i :: j :: others
      have hidxs_len : idxs.length = d + 1 := by
        simp only [idxs, List.length_cons, hothers_len]; omega
      have hothers_mem : ∀ x, x ∈ others → x < H.length ∧ x ≠ i ∧ x ≠ j := by
        intro x hx
        have h1 := List.mem_of_mem_take hx
        rw [List.mem_filter, List.mem_range] at h1
        have hb := Bool.and_eq_true_iff.mp h1.2
        exact ⟨h1.1, bne_iff_ne.mp hb.1, bne_iff_ne.mp hb.2⟩
      have hidxs_lt : ∀ x, x ∈ idxs → x < H.length := by
        intro x hx
        simp only [idxs, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact hi
        · exact hj
        · exact (hothers_mem x hx).1
      -- Strict monotonicity of List.range implies pairwise distinctness of filtered/taken list
      have hrange_mono : ∀ (L : List Nat),
          (∀ a b (ha : a < L.length) (hb : b < L.length), a < b → L[a] < L[b]) →
          ∀ (p : Nat → Bool), ∀ a b (ha : a < (L.filter p).length) (hb : b < (L.filter p).length),
            a < b → (L.filter p)[a] < (L.filter p)[b] := by
        intro L
        induction L with
        | nil => intro _ _ _ _ ha; simp at ha
        | cons x t iht =>
          intro hmono p a b ha hb hab
          have ht_mono : ∀ a' b' (ha' : a' < t.length) (hb' : b' < t.length), a' < b' → t[a'] < t[b'] :=
            fun a' b' ha' hb' h => hmono (a' + 1) (b' + 1) (Nat.succ_lt_succ ha') (Nat.succ_lt_succ hb') (Nat.succ_lt_succ h)
          have hx_lt_t : ∀ y, y ∈ t → x < y := by
            intro y hy
            rcases List.getElem_of_mem hy with ⟨idx, hidx, rfl⟩
            exact hmono 0 (idx + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hidx) (Nat.zero_lt_succ _)
          simp only [List.filter_cons] at ha hb ⊢
          by_cases hpx : p x = true
          · simp only [hpx, ↓reduceIte] at ha hb ⊢
            cases a with
            | zero =>
              cases b with
              | zero => omega
              | succ b' =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                have hb' : b' < (t.filter p).length := Nat.lt_of_succ_lt_succ hb
                have hmem : (t.filter p)[b']'hb' ∈ t.filter p := List.getElem_mem hb'
                exact hx_lt_t _ (List.mem_filter.mp hmem).1
            | succ a' =>
              cases b with
              | zero => omega
              | succ b' =>
                simp only [List.getElem_cons_succ]
                exact iht ht_mono p a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) (Nat.lt_of_succ_lt_succ hab)
          · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
            simp only [hpxf, Bool.false_eq_true, ↓reduceIte] at ha hb ⊢
            exact iht ht_mono p a b ha hb hab
      have hrange_strict : ∀ m a b (ha : a < (List.range m).length) (hb : b < (List.range m).length),
          a < b → (List.range m)[a] < (List.range m)[b] := by
        intro m a b ha hb hab
        simp only [List.getElem_range]; exact hab
      have hothers_strict : ∀ a b (ha : a < others.length) (hb : b < others.length),
          a < b → others[a] < others[b] := by
        intro a b ha hb hab
        have h1 : others[a] = ((List.range H.length).filter (fun k => k != i && k != j))[a]'(by
          simp only [others, List.length_take] at ha; omega) := List.getElem_take
        have h2 : others[b] = ((List.range H.length).filter (fun k => k != i && k != j))[b]'(by
          simp only [others, List.length_take] at hb; omega) := List.getElem_take
        rw [h1, h2]
        exact hrange_mono (List.range H.length) (hrange_strict H.length) _ a b _ _ hab
      have hidxs_dist : ∀ a b (ha : a < idxs.length) (hb : b < idxs.length), a < b → idxs[a] ≠ idxs[b] := by
        intro a b ha hb hab
        cases a with
        | zero =>
          cases b with
          | zero => omega
          | succ b' =>
            cases b' with
            | zero => simp only [idxs, List.getElem_cons_zero, List.getElem_cons_succ]; omega
            | succ b'' =>
              simp only [idxs, List.getElem_cons_zero, List.getElem_cons_succ]
              have hmem : others[b'']'(by simp only [idxs, List.length_cons] at hb; omega) ∈ others := List.getElem_mem _
              exact (hothers_mem _ hmem).2.1.symm
        | succ a' =>
          cases a' with
          | zero =>
            cases b with
            | zero => omega
            | succ b' =>
              cases b' with
              | zero => omega
              | succ b'' =>
                simp only [idxs, List.getElem_cons_zero, List.getElem_cons_succ]
                have hmem : others[b'']'(by simp only [idxs, List.length_cons] at hb; omega) ∈ others := List.getElem_mem _
                exact (hothers_mem _ hmem).2.2.symm
          | succ a'' =>
            cases b with
            | zero => omega
            | succ b' =>
              cases b' with
              | zero => omega
              | succ b'' =>
                simp only [idxs, List.getElem_cons_succ]
                have hlt := hothers_strict a'' b'' (by simp only [idxs, List.length_cons] at ha; omega)
                  (by simp only [idxs, List.length_cons] at hb; omega) (by omega)
                omega
      have hgt := hforb idxs hidxs_len hidxs_lt hidxs_dist
      -- Bound unionCardFin (idxs.map ...) <= 7 + 4*(d - 1) = 4*d + 3!
      have hmap : idxs.map (fun k => H.getD k (fun _ => false)) =
          [H[i], H[j]] ++ others.map (fun k => H.getD k (fun _ => false)) := by
        simp only [idxs, List.map_cons, List.cons_append, List.nil_append]
        have hi_get : H.getD i (fun _ => false) = H[i] := by
          simp [List.getD, List.getElem?_eq_getElem hi]
        have hj_get : H.getD j (fun _ => false) = H[j] := by
          simp [List.getD, List.getElem?_eq_getElem hj]
        rw [hi_get, hj_get]
      rw [hmap] at hgt
      have hbound1 := unionCardFin_append_le [H[i], H[j]] (others.map (fun k => H.getD k (fun _ => false)))
      have hpair := unionCardFin_pair_overlap_le H[i] H[j] v
        (h4 H[i] (List.getElem_mem hi)) (h4 H[j] (List.getElem_mem hj)) hvi hvj
      have hrest_4 : ∀ e, e ∈ others.map (fun k => H.getD k (fun _ => false)) → countFin n e = 4 := by
        intro e he
        rw [List.mem_map] at he
        rcases he with ⟨k, hkm, rfl⟩
        have hklt := (hothers_mem k hkm).1
        have hget : H.getD k (fun _ => false) = H[k] := by
          simp [List.getD, List.getElem?_eq_getElem hklt]
        rw [hget]
        exact h4 H[k] (List.getElem_mem hklt)
      have hrest_bd := unionCardFin_take_le (others.map (fun k => H.getD k (fun _ => false))) hrest_4
      rw [List.length_map, hothers_len] at hrest_bd
      omega
    have hpack := disjoint_4sets_length_bound H h4 hdisj
    have hle_n := countFin_le n (unionMemFin H)
    omega
