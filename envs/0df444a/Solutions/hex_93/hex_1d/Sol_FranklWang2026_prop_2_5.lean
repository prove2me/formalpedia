-- Prove2me | solution 1 for FranklWang2026.prop_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T23:19:30.163297+00:00
-- url     : https://prove2.me/submissions/4e9ba3e9-d9e3-44ac-9e76-0c82768fb9fb

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib


namespace FranklWang2026
open Finset

theorem fw_minDeg_le {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (x : α) : minDeg F ≤ deg F x :=
  ciInf_le (OrderBot.bddBelow _) x

theorem fw_union_ne_of {α : Type*} [DecidableEq α] [Fintype α] {r : ℕ} {F : Finset (Finset α)} (h : IsRUnion r F) (hr : 1 ≤ r)
    (A : Fin r → Finset α) (hA : ∀ i, A i ∈ F) : ∃ x, ∀ i, x ∉ A i := by
  have hs := h (univ.image A) (by intro B hB; obtain ⟨i, -, rfl⟩ := mem_image.1 hB; exact hA i)
    (by exact ⟨A ⟨0, hr⟩, mem_image_of_mem _ (mem_univ _)⟩)
    (by simpa using (card_image_le (s := (univ : Finset (Fin r))) (f := A)))
  by_contra hc
  push Not at hc
  apply hs
  ext x
  simp only [mem_univ, iff_true]
  obtain ⟨i, hi⟩ := hc x
  exact (mem_sup).2 ⟨A i, mem_image_of_mem _ (mem_univ _), hi⟩

theorem fw_two_pow_sub (n : ℕ) (k : ℕ) :
    (2 : ℝ) ^ ((n : ℤ) - k) = 2 ^ n / 2 ^ k := by
  rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]

theorem fw_cross_union_bound {α : Type*} [DecidableEq α] (X : Finset α) (G H : Finset (Finset α)) (hG : ∀ A ∈ G, A ⊆ X)
    (hH : ∀ B ∈ H, B ⊆ X) (hc : IsCrossUnionOn X G H) :
    G.card + H.card ≤ 2 ^ X.card ∧
      (G.Nonempty → H.Nonempty → G.card + H.card = 2 ^ X.card →
        ∃ A ∈ G, ∃ B ∈ H, (A ∪ B).card + 1 = X.card) := by
  set Hc := H.image (fun B => X \ B)
  have hinj : Set.InjOn (fun B => X \ B) (H : Set (Finset α)) := by
    intro B hB B' hB' h
    simp only at h
    rw [← Finset.sdiff_sdiff_eq_self (hH B hB), h, Finset.sdiff_sdiff_eq_self (hH B' hB')]
  have hHc : Hc.card = H.card := card_image_of_injOn hinj
  have hdisj : Disjoint G Hc := by
    rw [disjoint_left]
    intro A hA hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hA'
    exact hc _ hA B hB (by rw [sdiff_union_self_eq_union, union_eq_left.2 (hH B hB)])
  have hsub : G ∪ Hc ⊆ X.powerset := by
    intro A hA
    rcases mem_union.1 hA with h | h
    · exact mem_powerset.2 (hG A h)
    · obtain ⟨B, -, rfl⟩ := mem_image.1 h; exact mem_powerset.2 sdiff_subset
  have hle : G.card + H.card ≤ 2 ^ X.card := by
    rw [← hHc, ← card_union_of_disjoint hdisj, ← card_powerset]; exact card_le_card hsub
  refine ⟨hle, fun hGne hHne heq => ?_⟩
  have hall : G ∪ Hc = X.powerset :=
    eq_of_subset_of_card_le hsub (by rw [card_powerset, card_union_of_disjoint hdisj, hHc, heq])
  obtain ⟨A, hA, hmax⟩ := exists_max_image G card hGne
  have hAX := hG A hA
  have hAne : A ≠ X := by
    rintro rfl
    obtain ⟨B, hB⟩ := hHne
    exact hc _ hA B hB (union_eq_left.2 (hH B hB))
  obtain ⟨y, hyX, hyA⟩ : ∃ y ∈ X, y ∉ A := by
    by_contra h; push Not at h; exact hAne (Subset.antisymm hAX h)
  have hmem : insert y A ∈ G ∪ Hc := by
    rw [hall]; exact mem_powerset.2 (insert_subset hyX hAX)
  have hnotG : insert y A ∉ G := by
    intro h
    have := hmax _ h
    rw [card_insert_of_notMem hyA] at this; omega
  obtain ⟨B, hB, hBe⟩ := mem_image.1 ((mem_union.1 hmem).resolve_left hnotG)
  refine ⟨A, hA, B, hB, ?_⟩
  have hBX := hH B hB
  have : A ∪ B = X.erase y := by
    ext x
    simp only [mem_union, mem_erase]
    constructor
    · rintro (hx | hx)
      · exact ⟨fun h => hyA (h ▸ hx), hAX hx⟩
      · refine ⟨fun h => ?_, hBX hx⟩
        have : y ∈ X \ B := by rw [hBe]; exact mem_insert_self _ _
        exact (mem_sdiff.1 this).2 (h ▸ hx)
    · rintro ⟨hxy, hxX⟩
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · right
        by_contra hxB
        have : x ∈ X \ B := mem_sdiff.2 ⟨hxX, hxB⟩
        rw [hBe, mem_insert] at this
        rcases this with h | h
        · exact hxy h
        · exact hxA h
  rw [this, card_erase_of_mem hyX]
  have : 0 < X.card := card_pos.2 ⟨y, hyX⟩
  omega

theorem fw_cross_union_prod {α : Type*} [DecidableEq α] (X : Finset α) (G H : Finset (Finset α)) (hG : ∀ A ∈ G, A ⊆ X)
    (hH : ∀ B ∈ H, B ⊆ X) (hc : IsCrossUnionOn X G H) :
    (G.card : ℝ) * H.card ≤ (2 : ℝ) ^ (2 * X.card) / 4 := by
  have h := (fw_cross_union_bound X G H hG hH hc).1
  have h' : (G.card : ℝ) + H.card ≤ 2 ^ X.card := by exact_mod_cast h
  have hx : (0 : ℝ) ≤ G.card + H.card := by positivity
  rw [pow_mul', le_div_iff₀ (by norm_num)]
  nlinarith [sq_nonneg ((G.card : ℝ) - H.card), mul_le_mul h' h' hx (by positivity)]

theorem fw_trace_product {α : Type*} [DecidableEq α] {ℓ : ℕ} (Y : Fin ℓ → Finset α) (F : Finset (Finset α))
    (hF : ∀ A ∈ F, A ⊆ univ.sup Y) :
    F.card ≤ ∏ i, (trace F (Y i)).card := by
  rw [← Fintype.card_piFinset]
  apply card_le_card_of_injOn (fun A i => A ∩ Y i)
  · intro A hA
    rw [mem_coe, Fintype.mem_piFinset]
    intro i; exact mem_image_of_mem _ hA
  · intro A hA B hB h
    have key : ∀ C ∈ F, C = univ.sup (fun i => C ∩ Y i) := by
      intro C hC
      ext x
      simp only [mem_sup, mem_univ, true_and, mem_inter]
      constructor
      · intro hx
        obtain ⟨i, -, hi⟩ := mem_sup.1 (hF C hC hx)
        exact ⟨i, hx, hi⟩
      · rintro ⟨i, hx, -⟩; exact hx
    rw [key A hA, key B hB]
    simp only at h
    rw [h]

theorem fw_card_link {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (x : α) : (link F x).card = deg F x := by
  apply card_image_of_injOn
  intro A hA B hB h
  simp only at h
  rw [← insert_erase (mem_filter.1 hA).2, ← insert_erase (mem_filter.1 hB).2, h]

theorem fw_mem_link {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {x : α} {E : Finset α} (hE : E ∈ link F x) :
    insert x E ∈ F ∧ x ∉ E := by
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hE
  rw [insert_erase (mem_filter.1 hA).2]
  exact ⟨(mem_filter.1 hA).1, notMem_erase _ _⟩

theorem fw_card_compl_le {α : Type*} [DecidableEq α] [Fintype α] (X : Finset α) :
    (univ \ X).card = Fintype.card α - X.card := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ]

theorem fw_trace_cross {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)} (h4 : IsRUnion 4 F) (p q : α)
    (Yj O1 O2 : Finset α) (h1 : O1 ∈ F) (h2 : O2 ∈ F)
    (hall : ∀ x, x ∈ Yj ∨ x ∈ O1 ∨ x ∈ O2 ∨ x = p ∨ x = q) :
    IsCrossUnionOn Yj (trace (link F p) Yj) (trace (link F q) Yj) := by
  intro T hT T' hT' heq
  obtain ⟨E, hE, rfl⟩ := mem_image.1 hT
  obtain ⟨E', hE', rfl⟩ := mem_image.1 hT'
  obtain ⟨x, hx⟩ := fw_union_ne_of h4 (by norm_num) ![insert p E, insert q E', O1, O2] (by
    intro i; fin_cases i
    · exact (fw_mem_link hE).1
    · exact (fw_mem_link hE').1
    · exact h1
    · exact h2)
  have hx0 := hx 0
  have hx1 := hx 1
  have hx2 := hx 2
  have hx3 := hx 3
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mem_insert, not_or] at hx0 hx1 hx2 hx3
  rcases hall x with h | h | h | h | h
  · have : x ∈ E ∩ Yj ∪ E' ∩ Yj := by rw [heq]; exact h
    rcases mem_union.1 this with h' | h'
    · exact hx0.2 (mem_inter.1 h').1
    · exact hx1.2 (mem_inter.1 h').1
  · exact hx2 h
  · exact hx3 h
  · exact hx0.1 h
  · exact hx1.1 h

theorem fw_prop_2_5_le {α : Type*} [DecidableEq α] [Fintype α] (F : Finset (Finset α))
    (h4 : IsRUnion 4 F) (A B C : Finset α) (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F)
    (h2 : (A ∪ B ∪ C).card + 2 = Fintype.card α) :
    (minDeg F : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card α : ℤ) - 5) := by
  set U := A ∪ B ∪ C with hUdef
  obtain ⟨p, q, hpq, hPQ⟩ := card_eq_two.1 (show (univ \ U).card = 2 by
    rw [fw_card_compl_le]; omega)
  have hall : ∀ x, x ∈ U ∨ x = p ∨ x = q := by
    intro x
    by_cases hx : x ∈ U
    · exact Or.inl hx
    · have : x ∈ univ \ U := mem_sdiff.2 ⟨mem_univ _, hx⟩
      rw [hPQ] at this; simp only [mem_insert, mem_singleton] at this; exact Or.inr this
  have hpU : p ∉ U := by
    have : p ∈ univ \ U := by rw [hPQ]; simp
    exact (mem_sdiff.1 this).2
  have hqU : q ∉ U := by
    have : q ∈ univ \ U := by rw [hPQ]; simp
    exact (mem_sdiff.1 this).2
  have hnot : ∀ D ∈ F, p ∈ D → q ∉ D := by
    intro D hD hp hq
    obtain ⟨x, hx⟩ := fw_union_ne_of h4 (by norm_num) ![A, B, C, D] (by
      intro i; fin_cases i
      · exact hA
      · exact hB
      · exact hC
      · exact hD)
    have hx0 := hx 0
    have hx1 := hx 1
    have hx2 := hx 2
    have hx3 := hx 3
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hx0 hx1 hx2 hx3
    rcases hall x with h | rfl | rfl
    · simp only [hUdef, mem_union] at h; tauto
    · exact hx3 hp
    · exact hx3 hq
  have hLsub : ∀ r, (r = p ∨ r = q) → ∀ E ∈ link F r, E ⊆ U := by
    intro r hr E hE y hy
    obtain ⟨hE1, hE2⟩ := fw_mem_link hE
    have hyr : y ≠ r := fun h => hE2 (h ▸ hy)
    rcases hall y with h | h | h
    · exact h
    · have hpE : p ∈ E := by rw [← h]; exact hy
      rcases hr with hr | hr
      · exact absurd (h.trans hr.symm) hyr
      · exact absurd (by rw [hr]; exact mem_insert_self q E)
          (hnot _ hE1 (mem_insert_of_mem hpE))
    · have hqE : q ∈ E := by rw [← h]; exact hy
      rcases hr with hr | hr
      · exact absurd (mem_insert_of_mem hqE)
          (hnot _ hE1 (by rw [hr]; exact mem_insert_self p E))
      · exact absurd (h.trans hr.symm) hyr
  set Y : Fin 3 → Finset α := ![A, B \ A, C \ (A ∪ B)] with hYdef
  have hUY : ∀ x ∈ U, x ∈ univ.sup Y := by
    intro x hx
    rw [mem_sup]
    rw [hUdef, mem_union, mem_union] at hx
    by_cases ha : x ∈ A
    · exact ⟨0, mem_univ _, ha⟩
    by_cases hb : x ∈ B
    · exact ⟨1, mem_univ _, mem_sdiff.2 ⟨hb, ha⟩⟩
    · have hc : x ∈ C := by tauto
      exact ⟨2, mem_univ _, mem_sdiff.2 ⟨hc, by rw [mem_union]; tauto⟩⟩
  have hc0 : IsCrossUnionOn A (trace (link F p) A) (trace (link F q) A) :=
    fw_trace_cross h4 p q A B C hB hC (fun x => by
      rcases hall x with h | h | h
      · rw [hUdef, mem_union, mem_union] at h; tauto
      · tauto
      · tauto)
  have hc1 : IsCrossUnionOn (B \ A) (trace (link F p) (B \ A)) (trace (link F q) (B \ A)) :=
    fw_trace_cross h4 p q (B \ A) A C hA hC (fun x => by
      rcases hall x with h | h | h
      · rw [hUdef, mem_union, mem_union] at h; rw [mem_sdiff]; tauto
      · tauto
      · tauto)
  have hc2 : IsCrossUnionOn (C \ (A ∪ B)) (trace (link F p) (C \ (A ∪ B)))
      (trace (link F q) (C \ (A ∪ B))) :=
    fw_trace_cross h4 p q (C \ (A ∪ B)) A B hA hB (fun x => by
      rcases hall x with h | h | h
      · rw [hUdef, mem_union, mem_union] at h; rw [mem_sdiff, mem_union]; tauto
      · tauto
      · tauto)
  have hcross : ∀ j, IsCrossUnionOn (Y j) (trace (link F p) (Y j)) (trace (link F q) (Y j)) := by
    intro j
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
  have hTp := fw_trace_product Y (link F p) (fun E hE => fun x hx =>
    hUY x (hLsub p (Or.inl rfl) E hE hx))
  have hTq := fw_trace_product Y (link F q) (fun E hE => fun x hx =>
    hUY x (hLsub q (Or.inr rfl) E hE hx))
  rw [fw_card_link] at hTp hTq
  have hj : ∀ j, ((trace (link F p) (Y j)).card : ℝ) * (trace (link F q) (Y j)).card ≤
      (2 : ℝ) ^ (2 * (Y j).card) / 4 := fun j =>
    fw_cross_union_prod (Y j) _ _ (fun T hT => by obtain ⟨E, -, rfl⟩ := mem_image.1 hT; exact inter_subset_right)
      (fun T hT => by obtain ⟨E, -, rfl⟩ := mem_image.1 hT; exact inter_subset_right) (hcross j)
  have hsizes : A.card + (B \ A).card + (C \ (A ∪ B)).card = U.card := by
    have e1 := card_sdiff_add_card (s := B) (t := A)
    have e2 := card_sdiff_add_card (s := C) (t := A ∪ B)
    rw [union_comm B A] at e1
    rw [hUdef, union_comm (A ∪ B) C]
    omega
  have hdd : (deg F p : ℝ) * deg F q ≤ (2 : ℝ) ^ (2 * U.card) / 64 := by
    have hp' : (deg F p : ℝ) ≤ ∏ j, ((trace (link F p) (Y j)).card : ℝ) :=
      (Nat.cast_le.2 hTp).trans_eq (Nat.cast_prod _ _)
    have hq' : (deg F q : ℝ) ≤ ∏ j, ((trace (link F q) (Y j)).card : ℝ) :=
      (Nat.cast_le.2 hTq).trans_eq (Nat.cast_prod _ _)
    calc (deg F p : ℝ) * deg F q
        ≤ (∏ j, ((trace (link F p) (Y j)).card : ℝ)) * ∏ j, ((trace (link F q) (Y j)).card : ℝ) :=
          mul_le_mul hp' hq' (Nat.cast_nonneg _) (prod_nonneg fun j _ => Nat.cast_nonneg _)
      _ = ∏ j, (((trace (link F p) (Y j)).card : ℝ) * (trace (link F q) (Y j)).card) :=
          (prod_mul_distrib).symm
      _ ≤ ∏ j : Fin 3, (2 : ℝ) ^ (2 * (Y j).card) / 4 :=
          prod_le_prod (fun j _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun j _ => hj j)
      _ = (2 : ℝ) ^ (2 * U.card) / 64 := by
          rw [Fin.prod_univ_three, ← hsizes]
          show (2 : ℝ) ^ (2 * A.card) / 4 * ((2 : ℝ) ^ (2 * (B \ A).card) / 4) *
            ((2 : ℝ) ^ (2 * (C \ (A ∪ B)).card) / 4) = _
          rw [mul_add, mul_add, pow_add, pow_add]; ring
  have hm : ∀ i, (minDeg F : ℝ) ≤ deg F i := fun i => Nat.cast_le.2 (fw_minDeg_le F i)
  have hsq : (minDeg F : ℝ) ^ 2 ≤ ((2 : ℝ) ^ ((Fintype.card α : ℤ) - 5)) ^ 2 := by
    have hU : U.card + 2 = Fintype.card α := h2
    rw [show ((Fintype.card α : ℤ) - 5) = (Fintype.card α : ℤ) - ((5 : ℕ) : ℤ) by norm_num,
      fw_two_pow_sub, ← hU]
    calc (minDeg F : ℝ) ^ 2 = (minDeg F : ℝ) * minDeg F := by ring
      _ ≤ (deg F p : ℝ) * deg F q := mul_le_mul (hm p) (hm q) (by positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ (2 * U.card) / 64 := hdd
      _ = ((2 : ℝ) ^ (U.card + 2) / 2 ^ 5) ^ 2 := by
          rw [div_pow, ← pow_mul, ← pow_mul]; ring_nf
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num)).1 hsq


theorem fw_tight3 (a0 a1 a2 b0 b1 b2 : ℝ) (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hb0 : 0 < b0) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (h : b0 * b1 * b2 ≤ a0 * a1 * a2) : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  have p12 : a1 * a2 ≤ b1 * b2 := mul_le_mul h1 h2 ha2 hb1.le
  have p02 : a0 * a2 ≤ b0 * b2 := mul_le_mul h0 h2 ha2 hb0.le
  have p01 : a0 * a1 ≤ b0 * b1 := mul_le_mul h0 h1 ha1 hb0.le
  refine ⟨?_, ?_, ?_⟩
  · by_contra hne
    have hlt : a0 < b0 := lt_of_le_of_ne h0 hne
    nlinarith [mul_le_mul_of_nonneg_left p12 ha0, mul_lt_mul_of_pos_right hlt (mul_pos hb1 hb2)]
  · by_contra hne
    have hlt : a1 < b1 := lt_of_le_of_ne h1 hne
    nlinarith [mul_le_mul_of_nonneg_left p02 ha1, mul_lt_mul_of_pos_right hlt (mul_pos hb0 hb2)]
  · by_contra hne
    have hlt : a2 < b2 := lt_of_le_of_ne h2 hne
    nlinarith [mul_le_mul_of_nonneg_left p01 ha2, mul_lt_mul_of_pos_right hlt (mul_pos hb0 hb1)]

theorem fw_tight (x0 x1 x2 y0 y1 y2 b0 b1 b2 dp dq B : ℝ) (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1)
    (hx2 : 0 ≤ x2) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hb0 : 0 < b0) (hb1 : 0 < b1)
    (hb2 : 0 < b2) (hj0 : x0 * y0 ≤ b0) (hj1 : x1 * y1 ≤ b1) (hj2 : x2 * y2 ≤ b2)
    (hbprod : b0 * b1 * b2 = B ^ 2) (hp : dp ≤ x0 * x1 * x2) (hq : dq ≤ y0 * y1 * y2)
    (hB : 0 < B) (hdp : B ≤ dp) (hdq : B ≤ dq) :
    dp = x0 * x1 * x2 ∧ dq = y0 * y1 * y2 ∧ x0 * y0 = b0 ∧ x1 * y1 = b1 ∧ x2 * y2 = b2 := by
  have hP : (x0 * y0) * (x1 * y1) * (x2 * y2) ≤ b0 * b1 * b2 :=
    mul_le_mul (mul_le_mul hj0 hj1 (mul_nonneg hx1 hy1) hb0.le) hj2 (mul_nonneg hx2 hy2)
      (mul_nonneg hb0.le hb1.le)
  have hXY : (x0 * x1 * x2) * (y0 * y1 * y2) = (x0 * y0) * (x1 * y1) * (x2 * y2) := by ring
  have hX0 : 0 ≤ x0 * x1 * x2 := by positivity
  have hY0 : 0 ≤ y0 * y1 * y2 := by positivity
  have hlow : B ^ 2 ≤ dp * dq := by nlinarith
  have hmid : dp * dq ≤ (x0 * x1 * x2) * (y0 * y1 * y2) := mul_le_mul hp hq (by linarith) hX0
  refine ⟨?_, ?_, ?_⟩
  · by_contra hne
    have hlt : dp < x0 * x1 * x2 := lt_of_le_of_ne hp hne
    have : dp * dq < (x0 * x1 * x2) * (y0 * y1 * y2) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt (by linarith)) (mul_le_mul_of_nonneg_left hq hX0)
    linarith
  · by_contra hne
    have hlt : dq < y0 * y1 * y2 := lt_of_le_of_ne hq hne
    have : dp * dq < (x0 * x1 * x2) * (y0 * y1 * y2) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt (by linarith)) (mul_le_mul_of_nonneg_right hp hY0)
    linarith
  · exact fw_tight3 _ _ _ _ _ _ hj0 hj1 hj2 (mul_nonneg hx0 hy0) (mul_nonneg hx1 hy1)
      (mul_nonneg hx2 hy2) hb0 hb1 hb2 (by linarith)

theorem fw_prop_2_5_strict {α : Type*} [DecidableEq α] [Fintype α] (F : Finset (Finset α))
    (h4 : IsRUnion 4 F) (A B C : Finset α) (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F)
    (h2 : (A ∪ B ∪ C).card + 2 = Fintype.card α)
    (ht2 : ∀ A ∈ F, ∀ B ∈ F, (A ∪ B).card + 4 ≤ Fintype.card α) :
    (minDeg F : ℝ) < (2 : ℝ) ^ ((Fintype.card α : ℤ) - 5) := by
  set U := A ∪ B ∪ C with hUdef
  obtain ⟨p, q, hpq, hPQ⟩ := card_eq_two.1 (show (univ \ U).card = 2 by
    rw [fw_card_compl_le]; omega)
  have hall : ∀ x, x ∈ U ∨ x = p ∨ x = q := by
    intro x
    by_cases hx : x ∈ U
    · exact Or.inl hx
    · have : x ∈ univ \ U := mem_sdiff.2 ⟨mem_univ _, hx⟩
      rw [hPQ] at this; simp only [mem_insert, mem_singleton] at this; exact Or.inr this
  have hpU : p ∉ U := by
    have : p ∈ univ \ U := by rw [hPQ]; simp
    exact (mem_sdiff.1 this).2
  have hqU : q ∉ U := by
    have : q ∈ univ \ U := by rw [hPQ]; simp
    exact (mem_sdiff.1 this).2
  have hnot : ∀ D ∈ F, p ∈ D → q ∉ D := by
    intro D hD hp hq
    obtain ⟨x, hx⟩ := fw_union_ne_of h4 (by norm_num) ![A, B, C, D] (by
      intro i; fin_cases i
      · exact hA
      · exact hB
      · exact hC
      · exact hD)
    have hx0 := hx 0
    have hx1 := hx 1
    have hx2 := hx 2
    have hx3 := hx 3
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hx0 hx1 hx2 hx3
    rcases hall x with h | rfl | rfl
    · simp only [hUdef, mem_union] at h; tauto
    · exact hx3 hp
    · exact hx3 hq
  have hLsub : ∀ r, (r = p ∨ r = q) → ∀ E ∈ link F r, E ⊆ U := by
    intro r hr E hE y hy
    obtain ⟨hE1, hE2⟩ := fw_mem_link hE
    have hyr : y ≠ r := fun h => hE2 (h ▸ hy)
    rcases hall y with h | h | h
    · exact h
    · have hpE : p ∈ E := by rw [← h]; exact hy
      rcases hr with hr | hr
      · exact absurd (h.trans hr.symm) hyr
      · exact absurd (by rw [hr]; exact mem_insert_self q E)
          (hnot _ hE1 (mem_insert_of_mem hpE))
    · have hqE : q ∈ E := by rw [← h]; exact hy
      rcases hr with hr | hr
      · exact absurd (mem_insert_of_mem hqE)
          (hnot _ hE1 (by rw [hr]; exact mem_insert_self p E))
      · exact absurd (h.trans hr.symm) hyr
  set Y : Fin 3 → Finset α := ![A, B \ A, C \ (A ∪ B)] with hYdef
  have hUY : ∀ x ∈ U, x ∈ univ.sup Y := by
    intro x hx
    rw [mem_sup]
    rw [hUdef, mem_union, mem_union] at hx
    by_cases ha : x ∈ A
    · exact ⟨0, mem_univ _, ha⟩
    by_cases hb : x ∈ B
    · exact ⟨1, mem_univ _, mem_sdiff.2 ⟨hb, ha⟩⟩
    · have hc : x ∈ C := by tauto
      exact ⟨2, mem_univ _, mem_sdiff.2 ⟨hc, by rw [mem_union]; tauto⟩⟩
  have hc0 : IsCrossUnionOn A (trace (link F p) A) (trace (link F q) A) :=
    fw_trace_cross h4 p q A B C hB hC (fun x => by
      rcases hall x with h | h | h
      · rw [hUdef, mem_union, mem_union] at h; tauto
      · tauto
      · tauto)
  have hc1 : IsCrossUnionOn (B \ A) (trace (link F p) (B \ A)) (trace (link F q) (B \ A)) :=
    fw_trace_cross h4 p q (B \ A) A C hA hC (fun x => by
      rcases hall x with h | h | h
      · rw [hUdef, mem_union, mem_union] at h; rw [mem_sdiff]; tauto
      · tauto
      · tauto)
  have hc2 : IsCrossUnionOn (C \ (A ∪ B)) (trace (link F p) (C \ (A ∪ B)))
      (trace (link F q) (C \ (A ∪ B))) :=
    fw_trace_cross h4 p q (C \ (A ∪ B)) A B hA hB (fun x => by
      rcases hall x with h | h | h
      · rw [hUdef, mem_union, mem_union] at h; rw [mem_sdiff, mem_union]; tauto
      · tauto
      · tauto)
  have hcross : ∀ j, IsCrossUnionOn (Y j) (trace (link F p) (Y j)) (trace (link F q) (Y j)) := by
    intro j
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
  have hTp := fw_trace_product Y (link F p) (fun E hE => fun x hx =>
    hUY x (hLsub p (Or.inl rfl) E hE hx))
  have hTq := fw_trace_product Y (link F q) (fun E hE => fun x hx =>
    hUY x (hLsub q (Or.inr rfl) E hE hx))
  rw [fw_card_link] at hTp hTq
  have hj : ∀ j, ((trace (link F p) (Y j)).card : ℝ) * (trace (link F q) (Y j)).card ≤
      (2 : ℝ) ^ (2 * (Y j).card) / 4 := fun j =>
    fw_cross_union_prod (Y j) _ _ (fun T hT => by obtain ⟨E, -, rfl⟩ := mem_image.1 hT; exact inter_subset_right)
      (fun T hT => by obtain ⟨E, -, rfl⟩ := mem_image.1 hT; exact inter_subset_right) (hcross j)
  have hsizes : A.card + (B \ A).card + (C \ (A ∪ B)).card = U.card := by
    have e1 := card_sdiff_add_card (s := B) (t := A)
    have e2 := card_sdiff_add_card (s := C) (t := A ∪ B)
    rw [union_comm B A] at e1
    rw [hUdef, union_comm (A ∪ B) C]
    omega
  -- the chain of inequalities, now assumed tight
  by_contra hlt
  replace hlt := not_lt.mp hlt
  have hU : U.card + 2 = Fintype.card α := h2
  have hB0 : (2 : ℝ) ^ ((Fintype.card α : ℤ) - 5) = (2 : ℝ) ^ (U.card + 2) / 2 ^ 5 := by
    rw [show ((Fintype.card α : ℤ) - 5) = (Fintype.card α : ℤ) - ((5 : ℕ) : ℤ) by norm_num,
      fw_two_pow_sub, ← hU]
  generalize hB0g : (2 : ℝ) ^ ((Fintype.card α : ℤ) - 5) = B0 at hlt hB0
  have hB0pos : 0 < B0 := by rw [hB0]; positivity
  have hbprod : (2 : ℝ) ^ (2 * (Y 0).card) / 4 * ((2 : ℝ) ^ (2 * (Y 1).card) / 4) *
      ((2 : ℝ) ^ (2 * (Y 2).card) / 4) = B0 ^ 2 := by
    rw [hB0]
    show (2 : ℝ) ^ (2 * A.card) / 4 * ((2 : ℝ) ^ (2 * (B \ A).card) / 4) *
      ((2 : ℝ) ^ (2 * (C \ (A ∪ B)).card) / 4) = _
    rw [← hsizes]
    ring
  have hm : ∀ i, (minDeg F : ℝ) ≤ deg F i := fun i => Nat.cast_le.2 (fw_minDeg_le F i)
  have hp' : (deg F p : ℝ) ≤ ((trace (link F p) (Y 0)).card : ℝ) * (trace (link F p) (Y 1)).card *
      (trace (link F p) (Y 2)).card := by
    have := (Nat.cast_le (α := ℝ)).2 hTp
    rwa [Nat.cast_prod, Fin.prod_univ_three] at this
  have hq' : (deg F q : ℝ) ≤ ((trace (link F q) (Y 0)).card : ℝ) * (trace (link F q) (Y 1)).card *
      (trace (link F q) (Y 2)).card := by
    have := (Nat.cast_le (α := ℝ)).2 hTq
    rwa [Nat.cast_prod, Fin.prod_univ_three] at this
  have hdp := hlt.trans (hm p)
  have hdq := hlt.trans (hm q)
  obtain ⟨edp, edq, e0, e1, e2⟩ := fw_tight _ _ _ _ _ _ _ _ _ _ _ _ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by positivity) (by positivity) (by positivity) (hj 0) (hj 1) (hj 2)
    hbprod hp' hq' hB0pos hdp hdq
  have htight : ∀ j, ((trace (link F p) (Y j)).card : ℝ) * (trace (link F q) (Y j)).card =
      (2 : ℝ) ^ (2 * (Y j).card) / 4 := by
    intro j; fin_cases j
    · exact e0
    · exact e1
    · exact e2
  have hdpP : (deg F p : ℝ) = ∏ j, ((trace (link F p) (Y j)).card : ℝ) := by
    rw [Fin.prod_univ_three]; exact edp
  have hdqP : (deg F q : ℝ) = ∏ j, ((trace (link F q) (Y j)).card : ℝ) := by
    rw [Fin.prod_univ_three]; exact edq
  -- in each block some pair of traces misses exactly one point
  have hpair : ∀ j, ∃ G ∈ trace (link F p) (Y j), ∃ H ∈ trace (link F q) (Y j),
      (G ∪ H).card + 1 = (Y j).card := by
    intro j
    have hsubp : ∀ T ∈ trace (link F p) (Y j), T ⊆ Y j := fun T hT => by
      obtain ⟨E, -, rfl⟩ := mem_image.1 hT; exact inter_subset_right
    have hsubq : ∀ T ∈ trace (link F q) (Y j), T ⊆ Y j := fun T hT => by
      obtain ⟨E, -, rfl⟩ := mem_image.1 hT; exact inter_subset_right
    have hcb := fw_cross_union_bound (Y j) _ _ hsubp hsubq (hcross j)
    have hta := htight j
    have hgpos : 0 < (trace (link F p) (Y j)).card := by
      by_contra h0; push Not at h0
      have : (trace (link F p) (Y j)).card = 0 := by omega
      rw [this, Nat.cast_zero, zero_mul] at hta
      have : (0 : ℝ) < 2 ^ (2 * (Y j).card) / 4 := by positivity
      linarith
    have hhpos : 0 < (trace (link F q) (Y j)).card := by
      by_contra h0; push Not at h0
      have : (trace (link F q) (Y j)).card = 0 := by omega
      rw [this, Nat.cast_zero, mul_zero] at hta
      have : (0 : ℝ) < 2 ^ (2 * (Y j).card) / 4 := by positivity
      linarith
    refine hcb.2 (card_pos.1 hgpos) (card_pos.1 hhpos) ?_
    by_contra hne
    have hlt' : (trace (link F p) (Y j)).card + (trace (link F q) (Y j)).card + 1 ≤ 2 ^ (Y j).card := by
      have := hcb.1; omega
    have hlt'' : ((trace (link F p) (Y j)).card : ℝ) + (trace (link F q) (Y j)).card + 1 ≤
        (2 : ℝ) ^ (Y j).card := by exact_mod_cast hlt'
    rw [pow_mul'] at hta
    nlinarith [sq_nonneg (((trace (link F p) (Y j)).card : ℝ) - (trace (link F q) (Y j)).card),
      mul_self_le_mul_self (by positivity) hlt'']
  choose G hG H hH hGH using hpair
  -- realise the chosen traces by members of the links
  have hinj : ∀ r, (r = p ∨ r = q) → Set.InjOn (fun E : Finset α => fun j => E ∩ Y j)
      (link F r : Set (Finset α)) := by
    intro r hr E hE E' hE' h
    have key : ∀ D ∈ link F r, D = univ.sup (fun j => D ∩ Y j) := by
      intro D hD
      ext x
      simp only [mem_sup, mem_univ, true_and, mem_inter]
      constructor
      · intro hx
        obtain ⟨i, -, hi⟩ := mem_sup.1 (hUY x (hLsub r hr D hD hx))
        exact ⟨i, hx, hi⟩
      · rintro ⟨i, hx, -⟩; exact hx
    rw [key E hE, key E' hE']
    simp only at h
    rw [h]
  have hreal : ∀ r, (r = p ∨ r = q) → (deg F r : ℝ) = ∏ j, ((trace (link F r) (Y j)).card : ℝ) →
      ∀ T : Fin 3 → Finset α, (∀ j, T j ∈ trace (link F r) (Y j)) →
        ∃ E ∈ link F r, ∀ j, E ∩ Y j = T j := by
    intro r hr hdeg T hT
    have hcardN : (Fintype.piFinset fun j => trace (link F r) (Y j)).card ≤ (link F r).card := by
      rw [Fintype.card_piFinset, fw_card_link]
      have : (deg F r : ℝ) = ((∏ j, (trace (link F r) (Y j)).card : ℕ) : ℝ) := by
        rw [hdeg, Nat.cast_prod]
      exact_mod_cast this.symm.le
    obtain ⟨E, hE, hET⟩ := surj_on_of_inj_on_of_card_le (s := link F r)
      (t := Fintype.piFinset fun j => trace (link F r) (Y j))
      (fun E _ => fun j => E ∩ Y j)
      (fun E hE => by rw [Fintype.mem_piFinset]; intro j; exact mem_image_of_mem _ hE)
      (fun E E' hE hE' h => hinj r hr hE hE' h) hcardN T (by rw [Fintype.mem_piFinset]; exact hT)
    exact ⟨E, hE, fun j => (congrFun hET j).symm⟩
  obtain ⟨E, hE, hEG⟩ := hreal p (Or.inl rfl) hdpP G hG
  obtain ⟨E', hE', hEH⟩ := hreal q (Or.inr rfl) hdqP H hH
  -- the two members `insert p E`, `insert q E'` leave only three points uncovered
  have hpE := (fw_mem_link hE).1
  have hqE := (fw_mem_link hE').1
  have hbad := ht2 _ hpE _ hqE
  have hsubY : ∀ j, G j ∪ H j ⊆ Y j := fun j => union_subset
    (by rw [← hEG j]; exact inter_subset_right) (by rw [← hEH j]; exact inter_subset_right)
  have hsubEE : ∀ j, G j ∪ H j ⊆ E ∪ E' := fun j => union_subset_union
    (by rw [← hEG j]; exact inter_subset_left) (by rw [← hEH j]; exact inter_subset_left)
  set S := (G 0 ∪ H 0) ∪ (G 1 ∪ H 1) ∪ (G 2 ∪ H 2) with hSdef
  have hY0 : Y 0 = A := rfl
  have hY1 : Y 1 = B \ A := rfl
  have hY2 : Y 2 = C \ (A ∪ B) := rfl
  have hd01 : Disjoint (G 0 ∪ H 0) (G 1 ∪ H 1) :=
    disjoint_of_subset_left (hY0 ▸ hsubY 0) (disjoint_of_subset_right (hY1 ▸ hsubY 1) disjoint_sdiff)
  have hd2 : Disjoint ((G 0 ∪ H 0) ∪ (G 1 ∪ H 1)) (G 2 ∪ H 2) := by
    refine disjoint_of_subset_right (hY2 ▸ hsubY 2) ?_
    refine disjoint_of_subset_left (union_subset_union (hY0 ▸ hsubY 0) (hY1 ▸ hsubY 1)) ?_
    refine disjoint_of_subset_left (union_subset_union le_rfl sdiff_subset) disjoint_sdiff
  have hScard : S.card = (Y 0).card + (Y 1).card + (Y 2).card - 3 := by
    rw [hSdef, card_union_of_disjoint hd2, card_union_of_disjoint hd01]
    have := hGH 0; have := hGH 1; have := hGH 2; omega
  have hYU : ∀ j, Y j ⊆ U := by
    intro j x hx
    fin_cases j
    · exact mem_union_left _ (mem_union_left _ hx)
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.1 hx).1)
    · exact mem_union_right _ (mem_sdiff.1 hx).1
  have hSU : S ⊆ U := by
    intro x hx
    simp only [hSdef, mem_union] at hx
    rcases hx with (hx | hx) | hx
    · exact hYU 0 (hsubY 0 (mem_union.2 hx))
    · exact hYU 1 (hsubY 1 (mem_union.2 hx))
    · exact hYU 2 (hsubY 2 (mem_union.2 hx))
  have hsub : insert p (insert q S) ⊆ insert p E ∪ insert q E' := by
    intro x hx
    simp only [mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact mem_union_left _ (mem_insert_self _ _)
    · exact mem_union_right _ (mem_insert_self _ _)
    · simp only [hSdef, mem_union] at hx
      have : x ∈ E ∪ E' := by
        rcases hx with (hx | hx) | hx
        · exact hsubEE 0 (mem_union.2 hx)
        · exact hsubEE 1 (mem_union.2 hx)
        · exact hsubEE 2 (mem_union.2 hx)
      rcases mem_union.1 this with h | h
      · exact mem_union_left _ (mem_insert_of_mem h)
      · exact mem_union_right _ (mem_insert_of_mem h)
  have hcI : (insert p (insert q S)).card = S.card + 2 := by
    rw [card_insert_of_notMem, card_insert_of_notMem (fun h => hqU (hSU h))]
    simp only [mem_insert, not_or]
    exact ⟨hpq, fun h => hpU (hSU h)⟩
  have hle := card_le_card hsub
  have hY3 : (Y 0).card + (Y 1).card + (Y 2).card = U.card := hsizes
  have hYpos : ∀ j, 1 ≤ (Y j).card := fun j => by have := hGH j; omega
  have := hYpos 0; have := hYpos 1; have := hYpos 2
  omega

end FranklWang2026

theorem solution {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α))
    (_hcov : FranklWang2026.IsCovering F) (h4 : FranklWang2026.IsRUnion 4 F)
    (_hd : FranklWang2026.IsDownset F)
    (ht3 : ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, (A ∪ B ∪ C).card + 2 = Fintype.card α)
    (ht2 : ∀ A ∈ F, ∀ B ∈ F, (A ∪ B).card + 4 ≤ Fintype.card α) :
    (FranklWang2026.minDeg F : ℝ) < (2 : ℝ) ^ ((Fintype.card α : ℤ) - 5) := by
  obtain ⟨A, hA, B, hB, C, hC, h2⟩ := ht3
  exact FranklWang2026.fw_prop_2_5_strict F h4 A B C hA hB hC h2 ht2
