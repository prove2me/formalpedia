-- Prove2me | solution 1 for RecoveryStorage3SUM.Variant.sampleR_law
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:18:41.797096+00:00
-- url     : https://prove2.me/submissions/e64159f6-fd1e-41ce-ae85-67365c7977c3

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

set_option autoImplicit false

namespace RS3_F1

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Variant

lemma draw_lt' (u : unitInterval) (m : ℕ) : MatroidSensOracle.draw u m < max m 1 := by
  unfold MatroidSensOracle.draw; omega

def AllS {α : Type} (P : α → Prop) : Sampler α → Prop
  | .ret a => P a
  | .draw m k => ∀ v, v < max m 1 → AllS P (k v)

lemma AllS.run {α : Type} {P : α → Prop} {s : Sampler α} (h : AllS P s) (ω : Coins) (c : ℕ) :
    P (s.run ω c).1 := by
  induction s generalizing c with
  | ret a => exact h
  | draw m k ih => exact ih _ (h _ (draw_lt' _ _)) _

lemma AllS.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {s : Sampler α} {f : α → Sampler β}
    (h : AllS P s) (hf : ∀ a, P a → AllS Q (f a)) : AllS Q (s.bind f) := by
  induction s with
  | ret a => exact hf a h
  | draw m k ih => intro v hv; exact ih v (h v hv)

lemma AllS.map {α β : Type} {P : α → Prop} {Q : β → Prop} {s : Sampler α} {f : α → β}
    (h : AllS P s) (hf : ∀ a, P a → Q (f a)) : AllS Q (s.map f) :=
  h.bind fun a ha => hf a ha

lemma AllS.mono {α : Type} {P Q : α → Prop} {s : Sampler α} (h : AllS P s) (hPQ : ∀ a, P a → Q a) :
    AllS Q s := by
  induction s with
  | ret a => exact hPQ a h
  | draw m k ih => intro v hv; exact ih v (h v hv)

lemma AllS.expect_congr {α : Type} {P : α → Prop} {s : Sampler α} (h : AllS P s) {g g' : α → ℝ}
    (hg : ∀ a, P a → g a = g' a) : s.expect g = s.expect g' := by
  induction s with
  | ret a => exact hg a h
  | draw m k ih =>
    simp only [Sampler.expect]
    split_ifs with hm
    · exact ih 0 (h 0 (by omega))
    · congr 1
      refine Finset.sum_congr rfl fun v hv => ih v (h v ?_)
      simp only [Finset.mem_range] at hv; omega

lemma expect_map' {α β : Type} (s : Sampler α) (f : α → β) (g : β → ℝ) :
    (s.map f).expect g = s.expect (fun a => g (f a)) :=
  Sampler.expect_bind _ _ _

lemma swapL_length (l : List ℤ) (i j : ℕ) : (swapL l i j).length = l.length := by
  simp [swapL]

lemma swapL_getElem (l : List ℤ) (i j : ℕ) (hi : i < l.length) (hj : j < l.length) (k : ℕ)
    (hk : k < (swapL l i j).length) :
    (swapL l i j)[k] = if k = j then l[i] else if k = i then l[j] else l[k]'(by
      rw [swapL_length] at hk; exact hk) := by
  simp only [swapL, List.getElem_set, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  split_ifs <;> (try subst_vars) <;> simp_all

lemma swapL_perm (l : List ℤ) (i j : ℕ) (hi : i < l.length) (hj : j < l.length) :
    (swapL l i j).Perm l := by
  have key : swapL l i j = List.ofFn ((fun k : Fin l.length => l[(k : ℕ)]) ∘
      Equiv.swap (⟨i, hi⟩ : Fin l.length) ⟨j, hj⟩) := by
    apply List.ext_getElem
    · simp [swapL_length]
    · intro k hk1 hk2
      rw [swapL_getElem l i j hi hj k hk1, List.getElem_ofFn]
      simp only [Function.comp, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> (try subst_vars) <;> simp_all
  rw [key]
  refine (Equiv.Perm.ofFn_comp_perm _ _).trans ?_
  rw [List.ofFn_getElem]

lemma swapL_take (l : List ℤ) (i j : ℕ) (hij : i ≤ j) (hj : j < l.length) :
    (swapL l i j).take i = l.take i := by
  apply List.ext_getElem
  · simp [swapL_length]
  · intro k hk1 hk2
    simp only [List.length_take] at hk1
    rw [List.getElem_take, List.getElem_take, swapL_getElem l i j (by omega) hj k
      (by rw [swapL_length]; omega), if_neg (by omega), if_neg (by omega)]

lemma fy_all (k : ℕ) : ∀ (l : List ℤ) (t : ℕ), t + k ≤ l.length →
    AllS (fun l' => l'.Perm l ∧ l'.take t = l.take t) (fySteps k l t) := by
  induction k with
  | zero => intro l t _; exact ⟨List.Perm.refl _, rfl⟩
  | succ k ih =>
    intro l t hk v hv
    have hv' : v < l.length - t := by omega
    have hsl := swapL_length l t (t + v)
    refine (ih (swapL l t (t + v)) (t + 1) (by omega)).mono ?_
    rintro l' ⟨h1, h2⟩
    refine ⟨h1.trans (swapL_perm l t (t + v) (by omega) (by omega)), ?_⟩
    have := congrArg (List.take t) h2
    rw [List.take_take, List.take_take, min_eq_left (by omega)] at this
    rw [this, swapL_take l t (t + v) (by omega) (by omega)]

lemma drop_toFinset (L : List ℤ) (h : L.Nodup) (i : ℕ) :
    (L.drop i).toFinset = L.toFinset \ (L.take i).toFinset := by
  have h' := h
  rw [← List.take_append_drop i L] at h'
  have hd : Disjoint (L.take i).toFinset (L.drop i).toFinset := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [List.mem_toFinset] at ha hb
    exact (List.nodup_append.1 h').2.2 a ha a hb rfl
  have e : L.toFinset = (L.take i).toFinset ∪ (L.drop i).toFinset := by
    rw [← List.toFinset_append, List.take_append_drop]
  rw [e, Finset.union_sdiff_cancel_left hd]

lemma double_count (U : Finset ℤ) (k : ℕ) (G : Finset ℤ → ℝ) :
    ∑ a ∈ U, ∑ S ∈ (U.erase a).powersetCard k, G (insert a S) =
      (k + 1) * ∑ T ∈ U.powersetCard (k + 1), G T := by
  have h1 : ∀ a ∈ U, ∑ S ∈ (U.erase a).powersetCard k, G (insert a S) =
      ∑ T ∈ U.powersetCard (k + 1), if a ∈ T then G T else 0 := by
    intro a ha
    rw [← Finset.sum_filter]
    apply Finset.sum_nbij' (insert a) (fun T => T.erase a)
    · intro S hS
      simp only [Finset.mem_powersetCard, Finset.mem_filter] at hS ⊢
      obtain ⟨h1, h2⟩ := hS
      have : a ∉ S := fun h => by simpa using h1 h
      exact ⟨⟨Finset.insert_subset ha (h1.trans (Finset.erase_subset _ _)),
        by rw [Finset.card_insert_of_notMem this, h2]⟩, Finset.mem_insert_self _ _⟩
    · intro T hT
      simp only [Finset.mem_powersetCard, Finset.mem_filter] at hT ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hT
      exact ⟨Finset.erase_subset_erase a h1, by rw [Finset.card_erase_of_mem h3, h2]; rfl⟩
    · intro S hS
      simp only [Finset.mem_powersetCard] at hS
      exact Finset.erase_insert fun h => by simpa using hS.1 h
    · intro T hT
      simp only [Finset.mem_filter] at hT
      exact Finset.insert_erase hT.2
    · intro S _; rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.mem_powersetCard] at hT
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : U.filter (· ∈ T) = T := by
    ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hT.1 h
  rw [this, hT.2]; push_cast; ring

lemma avg_step (U : Finset ℤ) (k : ℕ) (hk : k + 1 ≤ U.card) (G : Finset ℤ → ℝ) :
    (∑ a ∈ U, unifAvg ((U.erase a).powersetCard k) (fun S => G (insert a S))) / (U.card : ℝ) =
      unifAvg (U.powersetCard (k + 1)) G := by
  obtain ⟨m, hm⟩ : ∃ m, U.card = m + 1 := ⟨U.card - 1, by omega⟩
  have hs : ∀ a ∈ U, unifAvg ((U.erase a).powersetCard k) (fun S => G (insert a S)) =
      (∑ S ∈ (U.erase a).powersetCard k, G (insert a S)) / (m.choose k : ℝ) := by
    intro a ha
    unfold unifAvg
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem ha, hm]; rfl
  rw [Finset.sum_congr rfl hs, ← Finset.sum_div, double_count]
  unfold unifAvg
  rw [Finset.card_powersetCard, hm]
  have hid : ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) = ((m + 1).choose (k + 1) : ℝ) * (k + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m k
  have h1 : (m.choose k : ℝ) ≠ 0 := by
    have := Nat.choose_pos (show k ≤ m by omega); positivity
  have h2 : ((m + 1).choose (k + 1) : ℝ) ≠ 0 := by
    have := Nat.choose_pos (show k + 1 ≤ m + 1 by omega); positivity
  have h3 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_div, div_eq_div_iff (by positivity) h2]
  push_cast at hid ⊢
  linear_combination (-(∑ T ∈ U.powersetCard (k + 1), G T)) * hid

lemma sum_range_getD (D : List ℤ) (hD : D.Nodup) (F : ℤ → ℝ) :
    ∑ v ∈ Finset.range D.length, F (D.getD v 0) = ∑ a ∈ D.toFinset, F a := by
  rw [List.sum_toFinset _ hD]
  clear hD
  induction D with
  | nil => simp
  | cons x D ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
    rw [ih]; ring

lemma fy_law (k : ℕ) : ∀ (l : List ℤ) (t : ℕ) (G : Finset ℤ → ℝ), l.Nodup → t + k ≤ l.length →
    (fySteps k l t).expect (fun l' => G ((l'.drop t).take k).toFinset) =
      unifAvg ((l.drop t).toFinset.powersetCard k) G := by
  induction k with
  | zero =>
    intro l t G _ _
    simp [fySteps, Sampler.expect, unifAvg]
  | succ k ih =>
    intro l t G hl hk
    simp only [fySteps, Sampler.expect]
    rw [if_neg (by omega)]
    have hU : ((l.drop t).toFinset).card = l.length - t := by
      rw [List.toFinset_card_of_nodup (hl.sublist (List.drop_sublist _ _)), List.length_drop]
    have hterm : ∀ v ∈ Finset.range (l.length - t),
        (fySteps k (swapL l t (t + v)) (t + 1)).expect
          (fun l' => G ((l'.drop t).take (k + 1)).toFinset) =
        unifAvg (((l.drop t).toFinset.erase ((l.drop t).getD v 0)).powersetCard k)
          (fun S => G (insert ((l.drop t).getD v 0) S)) := by
      intro v hv
      rw [Finset.mem_range] at hv
      have hlen : (swapL l t (t + v)).length = l.length := swapL_length _ _ _
      have hperm := swapL_perm l t (t + v) (by omega) (by omega)
      have hav : (swapL l t (t + v))[t]'(by omega) = (l.drop t).getD v 0 := by
        rw [swapL_getElem l t (t + v) (by omega) (by omega),
          List.getD_eq_getElem _ _ (by simp; omega), List.getElem_drop]
        split_ifs with h1 h2
        · have : v = 0 := by omega
          subst this; rfl
        · rfl
        · exact absurd rfl h2
      rw [(fy_all k (swapL l t (t + v)) (t + 1) (by omega)).expect_congr
        (g' := fun l' => G (insert ((l.drop t).getD v 0) ((l'.drop (t + 1)).take k).toFinset))]
      · refine (ih (swapL l t (t + v)) (t + 1) (fun S => G (insert ((l.drop t).getD v 0) S))
          (hperm.nodup_iff.2 hl) (by omega)).trans ?_
        congr 2
        have hnd := hperm.nodup_iff.2 hl
        rw [drop_toFinset _ hnd, drop_toFinset l hl, List.toFinset_eq_of_perm _ _ hperm,
          List.take_add_one, List.getElem?_eq_getElem (by omega), hav,
          swapL_take l t (t + v) (by omega) (by omega)]
        ext x
        simp only [Option.toList_some, List.toFinset_append, Finset.mem_sdiff, Finset.mem_union,
          List.mem_toFinset, Finset.mem_erase, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
        tauto
      · rintro l' ⟨h1, h2⟩
        have hl' : l'.length = l.length := h1.length_eq.trans hlen
        rw [List.drop_eq_getElem_cons (show t < l'.length by omega), List.take_succ_cons,
          List.toFinset_cons]
        congr 2
        rw [← hav]
        calc l'[t] = (l'.take (t + 1))[t]'(by simp; omega) := (List.getElem_take).symm
          _ = ((swapL l t (t + v)).take (t + 1))[t]'(by simp; omega) := List.getElem_of_eq h2 _
          _ = _ := List.getElem_take
    rw [Finset.sum_congr rfl hterm]
    have := sum_range_getD (l.drop t) (hl.sublist (List.drop_sublist _ _))
      (fun a => unifAvg (((l.drop t).toFinset.erase a).powersetCard k) (fun S => G (insert a S)))
    rw [List.length_drop] at this
    rw [this, ← hU]
    exact avg_step _ _ (by omega) G

end RS3_F1

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Variant in
theorem solution (as : List ℤ) (has : as.Nodup) (s : ℕ) (hs : s ≤ as.length)
    (g : Finset ℤ → ℝ) :
    (sampleR s as).expect (fun l => g l.toFinset) = unifAvg (sampleSpaceP as.toFinset s) g := by
  unfold sampleR
  rw [RS3_F1.expect_map']
  have := RS3_F1.fy_law s as 0 g has (by omega)
  simpa only [List.drop_zero, sampleSpaceP] using this
