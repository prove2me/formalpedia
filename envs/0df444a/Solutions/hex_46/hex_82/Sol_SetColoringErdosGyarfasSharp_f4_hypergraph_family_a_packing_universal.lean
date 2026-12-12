-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.f4_hypergraph_family_a_packing_universal
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:02:01.803719+00:00
-- url     : https://prove2.me/submissions/79f39d54-ca04-47c0-b0f6-f796556f690e

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp
theorem solution {n d : Nat} (hd : 1 ≤ d) (hn : 4 * d + 3 ≤ n)
    (H : List (Fin n → Bool))
    (h4 : ∀ e, e ∈ H → countFin n e = 4)
    (hforb : ∀ (idxs : List Nat), idxs.length = d + 1 →
      (∀ x, x ∈ idxs → x < H.length) →
      (∀ a b (ha : a < idxs.length) (hb : b < idxs.length), a < b → idxs[a] ≠ idxs[b]) →
      4 * d + 3 < unionCardFin (idxs.map (fun k => H.getD k (fun _ => false)))) :
    H.length ≤ n / 4 := by
  have hmono : ∀ (m : Nat) (f g : Nat → Nat), (∀ i, i < m → f i ≤ g i) → sumNat m f ≤ sumNat m g := by
    intro m f g h
    induction m with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      simp only [sumNat]
      have := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have := h k (Nat.lt_succ_self k)
      omega
  have hor : ∀ (p q : Fin n → Bool), countFin n (fun v => p v || q v) ≤ countFin n p + countFin n q := by
    intro p q
    unfold countFin sumFin
    rw [← sumNat_add]
    apply hmono
    intro i hi
    simp only [hi, ↓reduceDIte]
    by_cases h1 : p ⟨i, hi⟩ = true <;> by_cases h2 : q ⟨i, hi⟩ = true <;> simp_all
  have z : ∀ m, sumNat m (fun _ => 0) = 0 := fun m => by rw [sumNat_const]; simp
  have happ : ∀ A B : List (Fin n → Bool), unionCardFin (A ++ B) ≤ unionCardFin A + unionCardFin B := by
    intro A B
    have e : unionMemFin (A ++ B) = fun v => unionMemFin A v || unionMemFin B v := by
      funext v; simp [unionMemFin, List.any_append]
    unfold unionCardFin; rw [e]; exact hor _ _
  have htake : ∀ S : List (Fin n → Bool), (∀ e, e ∈ S → countFin n e = 4) → unionCardFin S ≤ 4 * S.length := by
    intro S h4
    induction S with
    | nil => simp [unionCardFin, unionMemFin, countFin, sumFin, z]
    | cons e S ih =>
      have h' : ∀ x, x ∈ S → countFin n x = 4 := fun x hx => h4 x (by simp [hx])
      have he : countFin n e = 4 := h4 e (by simp)
      have e1 : unionMemFin (e :: S) = fun v => e v || unionMemFin S v := by funext v; simp [unionMemFin]
      have := hor e (unionMemFin S)
      specialize ih h'
      unfold unionCardFin at *; rw [e1]; simp only [List.length_cons]; omega
  have hpair : ∀ (e1 e2 : Fin n → Bool) (v0 : Fin n), countFin n e1 = 4 → countFin n e2 = 4 → e1 v0 = true → e2 v0 = true → unionCardFin [e1, e2] ≤ 7 := by
    intro e1 e2 v0 he1 he2 hv1 hv2
    have hind : sumNat n (fun i => if i = v0.val then 1 else 0) = 1 := sumNat_indicator_eq n v0.val 1 v0.isLt
    have key : countFin n (fun v => e1 v || e2 v) + sumNat n (fun i => if i = v0.val then 1 else 0) ≤ countFin n e1 + countFin n e2 := by
      unfold countFin sumFin
      rw [← sumNat_add, ← sumNat_add]
      apply hmono
      intro i hi
      simp only [hi, ↓reduceDIte]
      by_cases hv : i = v0.val
      · have hf : (⟨i, hi⟩ : Fin n) = v0 := Fin.ext hv
        have p1 : e1 ⟨i, hi⟩ = true := hf ▸ hv1
        have p2 : e2 ⟨i, hi⟩ = true := hf ▸ hv2
        simp [p1, p2, hv, hv1, hv2]
      · simp only [hv, ↓reduceIte]
        by_cases h1 : e1 ⟨i, hi⟩ = true <;> by_cases h2 : e2 ⟨i, hi⟩ = true <;> simp_all
    rw [hind] at key
    have e : unionMemFin [e1, e2] = fun v => e1 v || e2 v := by funext v; simp [unionMemFin]
    unfold unionCardFin; rw [e]; omega
  have hdisj : ∀ (H : List (Fin n → Bool)), (∀ e, e ∈ H → countFin n e = 4) → (∀ i j (hi : i < H.length) (hj : j < H.length), i < j → ∀ v : Fin n, ¬ (H[i] v = true ∧ H[j] v = true)) → 4 * H.length ≤ countFin n (unionMemFin H) := by
    intro H
    induction H with
    | nil => intro _ _; exact Nat.zero_le _
    | cons e S ih =>
      intro h4 hdis
      have h4' : ∀ x, x ∈ S → countFin n x = 4 := fun x hx => h4 x (by simp [hx])
      have hdis' : ∀ i j (hi : i < S.length) (hj : j < S.length), i < j → ∀ v : Fin n, ¬ (S[i] v = true ∧ S[j] v = true) := by
        intro i j hi hj hij v
        have := hdis (i+1) (j+1) (by simp; omega) (by simp; omega) (by omega) v
        simpa using this
      have he : countFin n e = 4 := h4 e (by simp)
      have hdj : ∀ v, ¬ (e v = true ∧ unionMemFin S v = true) := by
        intro v ⟨h1, h2⟩
        simp only [unionMemFin, List.any_eq_true] at h2
        obtain ⟨x, hx, hxv⟩ := h2
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have := hdis 0 (j+1) (by simp) (by simp; omega) (by omega) v
        simp at this
        have := this h1
        simp_all
      have hadd : countFin n (unionMemFin (e :: S)) = countFin n e + countFin n (unionMemFin S) := by
        unfold countFin sumFin
        rw [← sumNat_add]
        apply sumNat_congr
        intro i hi
        simp only [hi, ↓reduceDIte, unionMemFin, List.any_cons]
        have := hdj ⟨i, hi⟩
        simp only [unionMemFin] at this
        by_cases h1 : e ⟨i, hi⟩ = true <;> by_cases h2 : S.any (fun e => e ⟨i, hi⟩) = true <;> simp_all
      have := ih h4' hdis'
      rw [hadd]; simp only [List.length_cons]; omega
  have hcnt : ∀ p : Fin n → Bool, countFin n p ≤ n := by
    intro p
    have := hmono n (fun i => if h : i < n then (if p ⟨i, h⟩ then 1 else 0) else 0) (fun _ => 1) (fun i hi => by simp only [hi, ↓reduceDIte]; split <;> omega)
    rw [sumNat_const, Nat.mul_one] at this; unfold countFin sumFin; exact this
  by_cases hlen : H.length ≤ d
  · omega
  · apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have hall : ∀ i j (hi : i < H.length) (hj : j < H.length), i < j → ∀ v : Fin n, ¬ (H[i] v = true ∧ H[j] v = true) := by
      intro i j hi hj hij v ⟨hvi, hvj⟩
      have hcount : ∀ m, m ≤ ((List.range m).filter (fun k => k != i && k != j)).length + (if i < m then 1 else 0) + (if j < m then 1 else 0) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.filter_append, List.length_append]
          have e1 : (if i < m + 1 then 1 else 0) = (if i < m then 1 else 0) + (if m = i then 1 else 0) := by
            split <;> split <;> split <;> omega
          have e2 : (if j < m + 1 then 1 else 0) = (if j < m then 1 else 0) + (if m = j then 1 else 0) := by
            split <;> split <;> split <;> omega
          have e3 : ([m].filter (fun k => k != i && k != j)).length + (if m = i then 1 else 0) + (if m = j then 1 else 0) ≥ 1 := by
            by_cases c : m = i <;> by_cases c2 : m = j <;> simp [c, c2] <;> omega
          omega
      have hc := hcount H.length
      simp only [hi, hj, ↓reduceIte] at hc
      let L := ((List.range H.length).filter (fun k => k != i && k != j)).take (d - 1)
      have hLlen : L.length = d - 1 := by simp only [L, List.length_take]; omega
      have hLmem : ∀ k, k ∈ L → k < H.length ∧ k ≠ i ∧ k ≠ j := by
        intro k hk
        have := List.mem_of_mem_take hk
        simp [List.mem_filter, List.mem_range] at this
        omega
      have hLnd : L.Nodup := List.Nodup.sublist ((List.take_sublist _ _).trans (List.filter_sublist ..)) List.nodup_range
      have hnd : (i :: j :: L).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, not_or]
        refine ⟨⟨by omega, fun h => (hLmem i h).2.1 rfl⟩, fun h => (hLmem j h).2.2 rfl, hLnd⟩
      have hf := hforb (i :: j :: L) (by simp [hLlen]; omega)
        (by
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact hi
          · exact hj
          · exact (hLmem x hx).1)
        (by
          intro a b ha hb hab
          exact List.pairwise_iff_getElem.mp hnd a b ha hb hab)
      have gi : H.getD i (fun _ => false) = H[i] := by simp [hi]
      have gj : H.getD j (fun _ => false) = H[j] := by simp [hj]
      have hsplit : (i :: j :: L).map (fun k => H.getD k (fun _ => false)) = [H[i], H[j]] ++ L.map (fun k => H.getD k (fun _ => false)) := by
        rw [List.map_cons, List.map_cons, gi, gj]; rfl
      rw [hsplit] at hf
      have h1 := happ [H[i], H[j]] (L.map (fun k => H.getD k (fun _ => false)))
      have h2 := hpair H[i] H[j] v (h4 _ (List.getElem_mem hi)) (h4 _ (List.getElem_mem hj)) hvi hvj
      have h3 := htake (L.map (fun k => H.getD k (fun _ => false))) (by
        intro e he
        simp only [List.mem_map] at he
        obtain ⟨k, hk, rfl⟩ := he
        have hk2 := (hLmem k hk).1
        have : H.getD k (fun _ => false) = H[k] := by simp [hk2]
        rw [this]; exact h4 _ (List.getElem_mem hk2))
      simp only [List.length_map, hLlen] at h3
      omega
    have := hdisj H h4 hall
    have := hcnt (unionMemFin H)
    omega
