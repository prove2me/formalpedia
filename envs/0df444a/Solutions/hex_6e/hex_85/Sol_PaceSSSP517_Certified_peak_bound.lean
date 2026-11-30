-- Prove2me | solution 1 for PaceSSSP517.Certified.peak_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:34:41.72006+00:00
-- url     : https://prove2.me/submissions/75c3116c-3e48-42c1-a11c-cc06447a276f

import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources
set_option autoImplicit false
open scoped ENNReal NNReal
open Classical
namespace PaceSSSP517.Certified
theorem pkb_foldl_max_le (l : List ℕ) (a : ℕ) (M : ℝ) (ha : (a : ℝ) ≤ M)
    (hl : ∀ x ∈ l, (x : ℝ) ≤ M) : ((l.foldl max a : ℕ) : ℝ) ≤ M := by
  induction l generalizing a with
  | nil => simpa using ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    · rw [Nat.cast_max]; exact max_le ha (hl x (by simp))
    · intro y hy; exact hl y (by simp [hy])
theorem pkb_buf {n : ℕ} (G : WeightedGraph n) (s : ℝ) (d : Fin n → ℝ) (σ : List (Edge n)) :
    ∀ buf : Option (Finset (Edge n)), (∀ B, buf = some B → (B.card : ℝ) ≤ s / 2) →
      ∀ B, σ.foldl (bufferStep G s d) buf = some B → (B.card : ℝ) ≤ s / 2 := by
  induction σ with
  | nil => intro buf h B hB; exact h B hB
  | cons e es ih =>
    intro buf h
    simp only [List.foldl_cons]
    apply ih
    intro B hB
    cases buf with
    | none => simp [bufferStep] at hB
    | some B0 =>
      have hB0 := h B0 rfl
      simp only [bufferStep] at hB
      by_cases h1 : fails G d e
      · rw [if_pos h1] at hB
        by_cases h2 : ((insert e B0).card : ℝ) ≤ s / 2
        · rw [if_pos h2] at hB; cases hB; exact h2
        · rw [if_neg h2] at hB; cases hB
      · rw [if_neg h1] at hB; cases hB; exact hB0
theorem pkb_bufferPeak {n : ℕ} (G : WeightedGraph n) (s : ℝ) (hs : 0 ≤ s) (d : Fin n → ℝ)
    (σ : List (Edge n)) : (bufferPeak G s d σ : ℝ) ≤ s / 2 + 1 := by
  unfold bufferPeak
  push_cast
  have := pkb_foldl_max_le ((List.range (σ.length + 1)).map (fun i =>
    ((σ.take i).foldl (bufferStep G s d) (some ∅)).elim 0 Finset.card)) 0 (s / 2)
    (by simp; linarith) ?_
  · linarith
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    cases hc : (List.foldl (bufferStep G s d) (some ∅) (List.take i σ)) with
    | none => simp; linarith
    | some B =>
      simp only [Option.elim]
      exact pkb_buf G s d _ (some ∅) (by intro B hB; cases hB; simp; linarith) B hc
theorem pkb_tc {n : ℕ} (l : List (Round n)) (h : ∀ t ∈ l, t.tree.card + 1 ≤ n) :
    treeCount l ≤ l.length * n := by
  unfold treeCount
  have := List.sum_le_card_nsmul (l.map (fun t => t.tree.card)) n (by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨t, ht, rfl⟩ := hx
    have := h t ht; omega)
  simpa using this
theorem pkb_V {n : ℕ} (G : WeightedGraph n) (ts : List (Round n)) (i : ℕ) :
    Vcount G (ts.take i) ≤ Vcount G ts := by
  unfold Vcount
  conv_rhs => rw [← List.take_append_drop i ts]
  rw [List.map_append, List.sum_append]; omega
theorem pkb_arithA (CH s Rn V h tc v S ni i n : ℝ) (hCH : 0 < CH) (hs : 1 ≤ s)
    (hRn : 0 ≤ Rn) (hV : 0 ≤ V) (hh : h ≤ CH * s) (htc : tc ≤ Rn) (hv : v ≤ V)
    (hS : S ≤ 2 * s) (hni : ni ≤ Rn) (hi : i ≤ Rn) (hn : n ≤ Rn) :
    3 * h + 3 * tc + 3 * v + ni + 4 * i + 3 * S + 6 * (h + tc + v + S) + 8 * n + 16 ≤
      (9 * CH + 40) * (s + Rn + V) := by
  nlinarith [mul_nonneg hCH.le hRn, mul_nonneg hCH.le hV]
theorem pkb_arithB (CH s Rn V h tc T v ni i b n : ℝ) (hCH : 0 < CH) (hs : 1 ≤ s)
    (hRn : 0 ≤ Rn) (hV : 0 ≤ V) (hh : h ≤ CH * s) (htc : tc ≤ Rn) (hT : T ≤ Rn) (hv : v ≤ V)
    (hni : ni ≤ Rn) (hi : i + 1 ≤ Rn) (hb : b ≤ s / 2 + 1) (hn : 0 ≤ n) :
    3 * h + 3 * (tc + T) + 3 * v + ni + 4 * i + 3 * b + 2 * (i + 1) + 16 ≤
      (9 * CH + 40) * (s + Rn + V) := by
  nlinarith [mul_nonneg hCH.le hRn, mul_nonneg hCH.le hV]
theorem pkb_arithC (e k N n R s V : ℝ) (he : 1 ≤ e) (hk : 2 ≤ k) (hnN : n ≤ N) (hn : 0 ≤ n)
    (hR : R ≤ 12 * k ^ 2 * e) (hR0 : 0 ≤ R) (hsd : s = 20 * e * k * N) (hV : V ≤ R * s / 2) :
    s + R * n + V ≤ 152 * (e ^ 2 * k ^ 3 * N) := by
  have hN : 0 ≤ N := le_trans hn hnN
  have he2 : e ≤ e ^ 2 := by nlinarith
  have hk3 : k ≤ k ^ 3 := by nlinarith
  have hk23 : k ^ 2 ≤ k ^ 3 := by nlinarith
  have h1 : e * k * N ≤ e ^ 2 * k ^ 3 * N := by
    apply mul_le_mul_of_nonneg_right _ hN
    exact mul_le_mul he2 hk3 (by linarith) (by positivity)
  have h2 : k ^ 2 * e * N ≤ e ^ 2 * k ^ 3 * N := by
    apply mul_le_mul_of_nonneg_right _ hN
    rw [mul_comm (e ^ 2)]
    exact mul_le_mul hk23 he2 (by linarith) (by positivity)
  have hs0 : 0 ≤ s := by rw [hsd]; have : 0 ≤ e * k * N := by positivity
                         linarith
  have h3 : R * n ≤ 12 * k ^ 2 * e * N :=
    mul_le_mul hR hnN hn (by positivity)
  have h4 : R * s ≤ 12 * k ^ 2 * e * s := mul_le_mul_of_nonneg_right hR hs0
  have h5 : 12 * k ^ 2 * e * s = 240 * (k ^ 2 * e * N) * (e * k) := by rw [hsd]; ring
  have h6 : (k ^ 2 * e * N) * (e * k) = e ^ 2 * k ^ 3 * N := by ring
  rw [hsd] at h4 ⊢
  have : 12 * k ^ 2 * e * (20 * e * k * N) = 240 * (e ^ 2 * k ^ 3 * N) := by ring
  nlinarith
theorem pkb_cap (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (roundCap k ε : ℝ) < 11 * (k : ℝ) ^ 2 / ε + 1 := by
  unfold roundCap
  exact Nat.ceil_lt_add_one (by positivity)
end PaceSSSP517.Certified
set_option maxHeartbeats 1000000 in
open PaceSSSP517.Certified in
theorem solution (C_H : ℝ) (hC : 0 < C_H) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (n k : ℕ) (ε : ℝ) (G : WeightedGraph n) (H : Finset (Edge n)) (P0 : ℕ)
        (ts : List (Round n)),
        Parameters n k ε →
        (H.card : ℝ) ≤ C_H * (ε⁻¹ * (n : ℝ)^(1 + 1/(k : ℝ)) * Real.log n) →
        (P0 : ℝ) ≤ C_H * (ε⁻¹ * (n : ℝ)^(1 + 1/(k : ℝ)) * Real.log n) →
        1 ≤ ts.length → ts.length ≤ roundCap k ε →
        (Vcount G ts : ℝ) ≤ ts.length * budget n k ε / 2 →
        (∀ t ∈ ts, (t.sample.card : ℝ) ≤ 2 * budget n k ε ∧ t.tree.card + 1 ≤ n) →
        ∀ orders : ℕ → List (Edge n),
          (peakWords G H k ε P0 orders ts : ℝ) ≤
              C₁ * (budget n k ε + ts.length * n + Vcount G ts) ∧
          (peakWords G H k ε P0 orders ts : ℝ) ≤
              C₂ * (ε⁻¹^2 * (k : ℝ)^3 * (n : ℝ)^(1 + 1/(k : ℝ)) * Real.log n) := by
  refine ⟨9 * C_H + 40, 152 * (9 * C_H + 40), by positivity, by positivity, ?_⟩
  intro n k ε G H P0 ts hp hH hP0 hR1 hRc hVb hts orders
  obtain ⟨hk, hε0, hε1, hklog, h12⟩ := hp
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : (2 : ℝ) ≤ Real.log n := by linarith
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hlog; linarith
    · exact h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  set P : ℝ := (n : ℝ) ^ (1 + 1 / (k : ℝ)) with hPdef
  set L : ℝ := Real.log n with hLdef
  have hP : (n : ℝ) ≤ P := by
    have := Real.rpow_le_rpow_of_exponent_le hn1 (show (1 : ℝ) ≤ 1 + 1 / (k : ℝ) by
      have : 0 ≤ 1 / (k : ℝ) := by positivity
      linarith)
    rw [hPdef]; simpa only [Real.rpow_one] using this
  have he1 : (1 : ℝ) ≤ ε⁻¹ := by rw [one_le_inv₀ hε0]; exact hε1.le
  set e : ℝ := ε⁻¹ with hedef
  set X : ℝ := e * P * L with hXdef
  set s : ℝ := budget n k ε with hsdef
  have hsX : s = 20 * k * X := by
    rw [hsdef, hXdef, hedef]; unfold budget; rw [div_eq_mul_inv]; ring
  have hX1 : 1 ≤ X := by
    have : 1 ≤ e * P := one_le_mul_of_one_le_of_one_le he1 (le_trans hn1 hP)
    exact one_le_mul_of_one_le_of_one_le this (by linarith)
  have hXs : X ≤ s := by rw [hsX]; nlinarith
  have hs1 : 1 ≤ s := le_trans hX1 hXs
  set R : ℕ := ts.length with hRdef
  set V : ℕ := Vcount G ts with hVdef
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hRn0 : (0 : ℝ) ≤ (R : ℝ) * n := by positivity
  have hV0 : (0 : ℝ) ≤ V := by positivity
  have hHs : (H.card : ℝ) ≤ C_H * s := le_trans hH (mul_le_mul_of_nonneg_left hXs hC.le)
  have hP0s : (P0 : ℝ) ≤ C_H * s := le_trans hP0 (mul_le_mul_of_nonneg_left hXs hC.le)
  have hmain : (peakWords G H k ε P0 orders ts : ℝ) ≤ (9 * C_H + 40) * (s + R * n + V) := by
    unfold peakWords
    apply pkb_foldl_max_le
    · have : C_H * s ≤ (9 * C_H + 40) * (s + R * n + V) := by
        nlinarith [mul_nonneg hC.le hRn0, mul_nonneg hC.le hV0]
      linarith
    · intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      have hi' : i < ts.length := hi
      rw [List.getElem?_eq_getElem hi']
      dsimp only
      have ht : ts[i] ∈ ts := List.getElem_mem hi'
      obtain ⟨hS, hT⟩ := hts _ ht
      have hlen : (ts.take i).length = i := by simp [List.length_take]; omega
      have htc : ((treeCount (ts.take i) : ℕ) : ℝ) ≤ R * n := by
        have h1 := pkb_tc (ts.take i) (fun t htk => (hts t (List.mem_of_mem_take htk)).2)
        rw [hlen] at h1
        have h2 : i * n ≤ R * n := Nat.mul_le_mul_right _ hi'.le
        exact_mod_cast le_trans h1 h2
      have hVi : ((Vcount G (ts.take i) : ℕ) : ℝ) ≤ V := by exact_mod_cast pkb_V G ts i
      have hiR : (i : ℝ) + 1 ≤ R := by exact_mod_cast hi'
      have hni : (n : ℝ) * i ≤ R * n := by nlinarith
      have hni1 : (n : ℝ) * (i + 1) ≤ R * n := by nlinarith
      have hiRn : (i : ℝ) + 1 ≤ R * n := by nlinarith
      have hnRn : (n : ℝ) ≤ R * n := by nlinarith
      have hTn : (ts[i].tree.card : ℝ) ≤ R * n := by
        have : (ts[i].tree.card : ℝ) + 1 ≤ n := by exact_mod_cast hT
        linarith
      have hb := pkb_bufferPeak G s (by linarith) ts[i].d (orders (i + 1))
      rw [Nat.cast_max]
      apply max_le
      · simp only [passABanks, List.sum_cons, List.sum_nil, add_zero]
        push_cast
        rw [hlen]
        have hiRn' : (i : ℝ) ≤ R * n := by linarith
        have := pkb_arithA C_H s (R * n) V _ _ _ _ _ _ _ hC hs1 hRn0 hV0 hHs htc hVi hS hni
          hiRn' hnRn
        linarith only [this]
      · simp only [passBBanks, List.sum_cons, List.sum_nil, add_zero]
        push_cast
        rw [hlen, ← hsdef]
        have := pkb_arithB C_H s (R * n) V _ _ _ _ _ _ _ (n : ℝ) hC hs1 hRn0 hV0 hHs htc hTn hVi
          hni1 hiRn hb (by positivity)
        linarith only [this]
  refine ⟨hmain, ?_⟩
  have hRcap : (R : ℝ) ≤ 12 * (k : ℝ) ^ 2 * e := by
    have h1 : (R : ℝ) ≤ (roundCap k ε : ℝ) := Nat.cast_le.mpr hRc
    have h2 : (roundCap k ε : ℝ) < 11 * (k : ℝ) ^ 2 / ε + 1 := by
      exact pkb_cap k ε hε0
    have h3 : 11 * (k : ℝ) ^ 2 / ε = 11 * (k : ℝ) ^ 2 * e := by rw [hedef, div_eq_mul_inv]
    have h4 : 1 ≤ (k : ℝ) ^ 2 * e := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hk2] : (1:ℝ) ≤ k)) he1
    rw [h3] at h2
    have h5 : (R : ℝ) < 11 * (k : ℝ) ^ 2 * e + 1 := lt_of_le_of_lt h1 h2
    linarith only [h5, h4]
  have hnN : (n : ℝ) ≤ P * L := le_trans hP (le_mul_of_one_le_right (by linarith only [hP, hn1]) (by linarith only [hlog]))
  have hsd : s = 20 * e * k * (P * L) := by rw [hsX, hXdef]; ring
  have hC3 := pkb_arithC e k (P * L) n R s V he1 hk2 hnN (by positivity) hRcap (by positivity)
    hsd hVb
  have hC1pos : 0 ≤ 9 * C_H + 40 := by positivity
  calc (peakWords G H k ε P0 orders ts : ℝ) ≤ (9 * C_H + 40) * (s + R * n + V) := hmain
    _ ≤ (9 * C_H + 40) * (152 * (e ^ 2 * k ^ 3 * (P * L))) :=
        mul_le_mul_of_nonneg_left hC3 hC1pos
    _ = 152 * (9 * C_H + 40) * (e ^ 2 * (k : ℝ) ^ 3 * P * L) := by ring
