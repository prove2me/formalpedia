-- Prove2me | solution 1 for Prove2MeBollobasErdosTuzaTransversals.induced_biclique_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T09:21:02.725992+00:00
-- url     : https://prove2.me/submissions/5bd7037c-1c63-41de-a318-9946c3b98810

import Definitions.hex_6c.hex_62.Def_Prove2MeBollobasErdosTuzaTransversals

open Prove2MeBollobasErdosTuzaTransversals

open scoped BigOperators

namespace BETAux

open Finset Classical

/-- Number of neighbours of `v` inside `A`. -/
noncomputable def degIn {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (v : Fin n) : ℕ :=
  (A.filter (fun x => G.Adj v x)).card

/-! ### Parameters of the degree bands -/

noncomputable def bandA (s n j : ℕ) : ℝ :=
  Real.exp (-2 * Real.log (Real.log n) * (2 * (s : ℝ)) ^ j)

noncomputable def numBands (s n : ℕ) : ℕ :=
  ⌊Real.log (Real.log n) / (2 * Real.log (2 * (s : ℝ)))⌋₊

noncomputable def qT (s n j : ℕ) : ℕ := ⌈bandA s n j * n⌉₊

noncomputable def LT (s t n j : ℕ) : ℕ := ⌊((t : ℝ) - 1) * (2 / bandA s n j) ^ s⌋₊

noncomputable def rT (s t n j : ℕ) (δ : ℝ) : ℕ :=
  ⌈(2 / δ) * ((LT s t n j : ℝ) + 1) * Real.log ((n : ℝ) + 1)⌉₊

/-! ### Piece 1: induced bicliques and double counting -/

theorem biclique_of {n : ℕ} (G : SimpleGraph (Fin n)) (s t : ℕ) (X B : Finset (Fin n))
    (hX : X.card = s) (hB : B.card = t) (hXB : Disjoint X B)
    (hXi : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) (hBi : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hcross : ∀ x ∈ X, ∀ b ∈ B, G.Adj x b) : HasInducedBiclique G s t := by
  let g : Fin (s + t) → Fin n := fun i =>
    if h : i.val < s then X.orderEmbOfFin hX ⟨i.val, h⟩
    else B.orderEmbOfFin hB ⟨i.val - s, by omega⟩
  have gX : ∀ i : Fin (s + t), i.val < s → g i ∈ X := by
    intro i h
    simp only [g, dif_pos h]
    exact Finset.orderEmbOfFin_mem _ _ _
  have gB : ∀ i : Fin (s + t), ¬ i.val < s → g i ∈ B := by
    intro i h
    simp only [g, dif_neg h]
    exact Finset.orderEmbOfFin_mem _ _ _
  have hne : ∀ x ∈ X, ∀ b ∈ B, x ≠ b := by
    intro x hx b hb e
    subst e
    exact Finset.disjoint_left.mp hXB hx hb
  have ginj : Function.Injective g := by
    intro i j hij
    by_cases hi : i.val < s <;> by_cases hj : j.val < s
    · simp only [g, dif_pos hi, dif_pos hj] at hij
      have := (X.orderEmbOfFin hX).injective hij
      ext; simpa using this
    · exact absurd hij (hne _ (gX i hi) _ (gB j hj))
    · exact absurd hij.symm (hne _ (gX j hj) _ (gB i hi))
    · simp only [g, dif_neg hi, dif_neg hj] at hij
      have := (B.orderEmbOfFin hB).injective hij
      ext; simp at this; omega
  refine ⟨⟨g, ginj⟩, ?_⟩
  intro i j
  show G.Adj (g i) (g j) ↔ _
  by_cases hi : i.val < s <;> by_cases hj : j.val < s
  · simp only [hXi _ (gX i hi) _ (gX j hj), false_iff]; omega
  · simp only [hcross _ (gX i hi) _ (gB j hj), true_iff]; omega
  · simp only [G.adj_symm (hcross _ (gX j hj) _ (gB i hi)), true_iff]; omega
  · simp only [hBi _ (gB i hi) _ (gB j hj), false_iff]; omega

theorem high_count {n : ℕ} (G : SimpleGraph (Fin n)) (s t : ℕ) (_hs : 1 ≤ s)
    (hG : ¬ HasInducedBiclique G s t)
    (A : Finset (Fin n)) (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (I : Finset (Fin n)) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) (q : ℕ) :
    (I.filter (fun v => q ≤ degIn G A v)).card * q.choose s ≤ (t - 1) * A.card.choose s := by
  set F := I.filter (fun v => q ≤ degIn G A v) with hF
  let r : Fin n → Finset (Fin n) → Prop := fun v X => X ⊆ A.filter (fun x => G.Adj v x)
  have h1 : F.card * q.choose s ≤ ∑ v ∈ F, (degIn G A v).choose s := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro v hv
    exact Nat.choose_le_choose _ (Finset.mem_filter.mp hv).2
  have h2 : ∀ v, (degIn G A v).choose s = ((powersetCard s A).bipartiteAbove r v).card := by
    intro v
    rw [degIn, ← Finset.card_powersetCard]
    congr 1
    ext X
    simp only [Finset.bipartiteAbove, Finset.mem_filter, Finset.mem_powersetCard, r]
    constructor
    · rintro ⟨h, hc⟩
      exact ⟨⟨h.trans (Finset.filter_subset _ _), hc⟩, h⟩
    · rintro ⟨⟨_, hc⟩, h⟩
      exact ⟨h, hc⟩
  have h3 : ∀ X ∈ powersetCard s A, (F.bipartiteBelow r X).card ≤ t - 1 := by
    intro X hX
    rw [Finset.mem_powersetCard] at hX
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨B, hBsub, hBc⟩ :=
      Finset.exists_subset_card_eq (show t ≤ (F.bipartiteBelow r X).card by omega)
    apply hG
    have hBmem : ∀ b ∈ B, b ∈ I ∧ X ⊆ A.filter (fun x => G.Adj b x) := by
      intro b hb
      have := hBsub hb
      simp only [Finset.bipartiteBelow, Finset.mem_filter, hF, r] at this
      exact ⟨this.1.1, this.2⟩
    refine biclique_of G s t X B hX.2 hBc ?_ ?_ ?_ ?_
    · rw [Finset.disjoint_left]
      intro x hx hxB
      have := (hBmem x hxB).2 hx
      exact G.irrefl (Finset.mem_filter.mp this).2
    · intro u hu v hv
      exact hA u (hX.1 hu) v (hX.1 hv)
    · intro u hu v hv
      exact hI u (hBmem u hu).1 v (hBmem v hv).1
    · intro x hx b hb
      exact G.adj_symm (Finset.mem_filter.mp ((hBmem b hb).2 hx)).2
  calc F.card * q.choose s ≤ ∑ v ∈ F, (degIn G A v).choose s := h1
    _ = ∑ v ∈ F, ((powersetCard s A).bipartiteAbove r v).card := by simp_rw [h2]
    _ = ∑ X ∈ powersetCard s A, (F.bipartiteBelow r X).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ ∑ X ∈ powersetCard s A, (t - 1) := Finset.sum_le_sum h3
    _ = (t - 1) * A.card.choose s := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_comm]

/-! ### Piece 2: hitting sets and small counting facts -/

theorem exists_hitting {α : Type*} [DecidableEq α] (U : Finset α) (β : ℝ) (_hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    ∀ (r : ℕ) (F : Finset (Finset α)),
      (∀ X ∈ F, X ⊆ U ∧ X.Nonempty ∧ β * U.card ≤ X.card) →
      (1 - β) ^ r * F.card < 1 →
      ∃ H ⊆ U, H.card ≤ r ∧ ∀ X ∈ F, ∃ x ∈ H, x ∈ X := by
  intro r
  induction r with
  | zero =>
    intro F _ hF
    have hF0 : F = ∅ := by
      rw [pow_zero, one_mul] at hF
      have : F.card < 1 := by exact_mod_cast hF
      exact card_eq_zero.mp (by omega)
    refine ⟨∅, empty_subset _, by simp, ?_⟩
    intro X hX
    simp [hF0] at hX
  | succ r ih =>
    intro F hFp hF
    rcases F.eq_empty_or_nonempty with hFe | hFne
    · exact ⟨∅, empty_subset _, by simp, by simp [hFe]⟩
    obtain ⟨X0, hX0⟩ := hFne
    have hUne : U.Nonempty := by
      obtain ⟨h1, h2, _⟩ := hFp X0 hX0
      exact h2.mono h1
    have hdc : ∑ X ∈ F, (X.card : ℝ) = ∑ u ∈ U, ((F.filter (fun X => u ∈ X)).card : ℝ) := by
      have h1 : ∀ X ∈ F, (X.card : ℝ) = ∑ u ∈ U, (if u ∈ X then (1 : ℝ) else 0) := by
        intro X hX
        rw [sum_boole]
        congr 2
        ext u
        simp only [mem_filter]
        constructor
        · intro h; exact ⟨(hFp X hX).1 h, h⟩
        · intro h; exact h.2
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl ?_
      intro u _
      rw [sum_boole]
    have hsum : ∑ u ∈ U, (β * F.card) ≤ ∑ u ∈ U, ((F.filter (fun X => u ∈ X)).card : ℝ) := by
      rw [← hdc, sum_const, nsmul_eq_mul]
      calc (U.card : ℝ) * (β * F.card) = ∑ X ∈ F, β * U.card := by
            rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ X ∈ F, (X.card : ℝ) := sum_le_sum (fun X hX => (hFp X hX).2.2)
    obtain ⟨u, huU, hu⟩ := exists_le_of_sum_le hUne hsum
    set F' := F.filter (fun X => u ∉ X)
    have hcard : (F'.card : ℝ) + (F.filter (fun X => u ∈ X)).card = F.card := by
      have := card_filter_add_card_filter_not (s := F) (p := fun X => u ∈ X)
      rw [add_comm] at this
      exact_mod_cast this
    have hF'le : (F'.card : ℝ) ≤ (1 - β) * F.card := by linarith
    have hpow : 0 ≤ (1 - β) ^ r := pow_nonneg (by linarith) r
    have hF'1 : (1 - β) ^ r * F'.card < 1 := by
      calc (1 - β) ^ r * F'.card ≤ (1 - β) ^ r * ((1 - β) * F.card) :=
            mul_le_mul_of_nonneg_left hF'le hpow
        _ = (1 - β) ^ (r + 1) * F.card := by ring
        _ < 1 := hF
    obtain ⟨H, hHU, hHc, hH⟩ := ih F' (fun X hX => hFp X (mem_filter.mp hX).1) hF'1
    refine ⟨insert u H, insert_subset huU hHU, ?_, ?_⟩
    · calc (insert u H).card ≤ H.card + 1 := card_insert_le _ _
        _ ≤ r + 1 := by omega
    · intro X hX
      by_cases huX : u ∈ X
      · exact ⟨u, mem_insert_self _ _, huX⟩
      · obtain ⟨x, hx, hxX⟩ := hH X (mem_filter.mpr ⟨hX, huX⟩)
        exact ⟨x, mem_insert_of_mem hx, hxX⟩

theorem card_small_subsets {α : Type*} [DecidableEq α] (K : Finset α) (L : ℕ) :
    ((K.powerset.filter (fun W => W.card ≤ L)).card : ℝ) ≤ ((K.card : ℝ) + 1) ^ L := by
  have hsub : K.powerset.filter (fun W => W.card ≤ L) ⊆
      (range (L + 1)).biUnion (fun i => K.powersetCard i) := by
    intro W hW
    simp only [mem_filter, mem_powerset] at hW
    simp only [mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨W.card, by omega, hW.1, rfl⟩
  have h1 : (K.powerset.filter (fun W => W.card ≤ L)).card ≤
      ∑ i ∈ range (L + 1), K.card ^ i := by
    calc _ ≤ ((range (L + 1)).biUnion (fun i => K.powersetCard i)).card := card_le_card hsub
      _ ≤ ∑ i ∈ range (L + 1), (K.powersetCard i).card := card_biUnion_le
      _ ≤ ∑ i ∈ range (L + 1), K.card ^ i := by
        refine sum_le_sum (fun i _ => ?_)
        rw [card_powersetCard]
        exact Nat.choose_le_pow _ _
  have h2 : ∀ m L : ℕ, ∑ i ∈ range (L + 1), m ^ i ≤ (m + 1) ^ L := by
    intro m L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [sum_range_succ]
      have : m ^ (L + 1) ≤ m * (m + 1) ^ L := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      calc _ ≤ (m + 1) ^ L + m * (m + 1) ^ L := by omega
        _ = (m + 1) ^ (L + 1) := by ring
  have := h1.trans (h2 K.card L)
  exact_mod_cast this

theorem choose_ratio (α n q s : ℕ) (a : ℝ) (ha : 0 < a) (hα : α ≤ n) (hq : 2 * s ≤ q)
    (haq : a * n ≤ q) :
    (α.choose s : ℝ) ≤ (2 / a) ^ s * q.choose s := by
  have hf : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  have h1 : (α.choose s : ℝ) ≤ (n : ℝ) ^ s / s.factorial := by
    refine (Nat.choose_le_pow_div s α).trans ?_
    apply div_le_div_of_nonneg_right _ hf.le
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hα) s
  have h2 := Nat.pow_le_choose (α := ℝ) s q
  have hqs : (a * n / 2 : ℝ) ≤ ((q + 1 - s : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    have : (2 * s : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h3 : (a * n / 2 : ℝ) ^ s / s.factorial ≤ q.choose s := by
    refine le_trans ?_ h2
    apply div_le_div_of_nonneg_right _ hf.le
    exact pow_le_pow_left₀ (by positivity) hqs s
  have h4 : (n : ℝ) ^ s / s.factorial = (2 / a) ^ s * ((a * n / 2 : ℝ) ^ s / s.factorial) := by
    rw [← mul_div_assoc, ← mul_pow]
    congr 2
    field_simp
  rw [h4] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

theorem r_cond (n L r : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hr : (2 / δ) * ((L : ℝ) + 1) * Real.log ((n : ℝ) + 1) ≤ r) :
    (1 - δ / 2) ^ r * ((n : ℝ) + 1) ^ L < 1 := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hP : (1 - δ / 2) ^ r ≤ Real.exp (-(δ / 2) * r) := by
    rw [mul_comm, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by linarith)
    have := Real.add_one_le_exp (-(δ / 2))
    linarith
  have hr' : ((L : ℝ) + 1) * Real.log ((n : ℝ) + 1) ≤ δ / 2 * r := by
    have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ δ / 2 by linarith)
    rw [← mul_assoc, ← mul_assoc] at h
    have : δ / 2 * (2 / δ) = 1 := by field_simp
    rw [this, one_mul] at h
    exact h
  have hpowL : ((n : ℝ) + 1) ^ (L + 1) = Real.exp (((L + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1)) := by
    rw [Real.exp_nat_mul, Real.exp_log hn1]
  have hkey : Real.exp (-(δ / 2) * r) * ((n : ℝ) + 1) ^ (L + 1) ≤ 1 := by
    rw [hpowL, ← Real.exp_add]
    rw [Real.exp_le_one_iff]
    push_cast
    linarith
  have hA : (1 - δ / 2) ^ r * ((n : ℝ) + 1) ^ (L + 1) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right hP (by positivity)) hkey
  rw [pow_succ, ← mul_assoc] at hA
  have hB : 0 ≤ (1 - δ / 2) ^ r * ((n : ℝ) + 1) ^ L := by
    have : 0 ≤ 1 - δ / 2 := by linarith only [hδ1]
    positivity
  have hmul2 : (1 - δ / 2) ^ r * ((n : ℝ) + 1) ^ L * 2 ≤
      (1 - δ / 2) ^ r * ((n : ℝ) + 1) ^ L * ((n : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hn2 hB
  linarith only [hA, hB, hmul2]

/-! ### Piece 3: asymptotics -/

private lemma sq_le_four_exp (u : ℝ) (hu : 0 ≤ u) : u ^ 2 ≤ 4 * Real.exp u := by
  have h1 : u / 2 + 1 ≤ Real.exp (u / 2) := Real.add_one_le_exp (u / 2)
  have h2 : (u / 2 + 1) * (u / 2 + 1) ≤ Real.exp (u / 2) * Real.exp (u / 2) :=
    mul_le_mul h1 h1 (by linarith only [hu]) (Real.exp_nonneg _)
  rw [← Real.exp_add, add_halves] at h2
  have h3 : (u / 2 + 1) * (u / 2 + 1) = u ^ 2 / 4 + u + 1 := by ring
  linarith only [hu, h2, h3]

theorem asym (s t : ℕ) (hs : 1 ≤ s) (δ : ℝ) (hδ : 0 < δ) (_hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      1 ≤ numBands s n ∧
      (n : ℝ) / numBands s n ≤ C * n / Real.log (Real.log n) ∧
      (∀ j, qT s n (j + 1) ≤ qT s n j) ∧
      ∀ j < numBands s n, 2 * s ≤ qT s n j ∧
        (rT s t n j δ : ℝ) + rT s t n j δ * (2 * (qT s n (j + 1) : ℝ) / δ ^ 2)
          ≤ C * n / Real.log (Real.log n) := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  set B : ℝ := 2 * (s : ℝ) with hBdef
  have hB2 : 2 ≤ B := by linarith
  have hBpos : 0 < B := by linarith
  have hlogB : 0 < Real.log B := Real.log_pos (by linarith)
  set K₁ : ℝ := (4 / δ) * ((t : ℝ) + 1) * 2 ^ s + 1
  have hK₁ : 0 < K₁ := by positivity
  set C_band : ℝ := 4 * Real.log B
  set C_cost : ℝ := K₁ * (1 + 2 / δ ^ 2) * 16 + K₁ * (2 / δ ^ 2)
  set C : ℝ := max C_band C_cost
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < C_band) (le_max_left _ _)
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = max 1 (max (4 * Real.log B) (64 * (s : ℝ))) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hMdef ▸ le_max_left _ _
  have hMlogB : 4 * Real.log B ≤ M := hMdef ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hMs : 64 * (s : ℝ) ≤ M := hMdef ▸ (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = max 3 ⌈Real.exp (Real.exp M)⌉₊ := ⟨_, rfl⟩
  have hN3 : 3 ≤ N := hNdef ▸ le_max_left _ _
  have hNceil_le : ⌈Real.exp (Real.exp M)⌉₊ ≤ N := hNdef ▸ le_max_right _ _
  refine ⟨C, hC, N, hN3, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := hN3.trans hn
  have hn_real3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < n := by linarith only [hn_real3]
  have hn_exp : Real.exp (Real.exp M) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hNceil_le.trans hn)
  set ℓ : ℝ := Real.log n
  have hℓ_ge : Real.exp M ≤ ℓ := (Real.le_log_iff_exp_le hn_pos).mpr hn_exp
  have hM_le_exp : M + 1 ≤ Real.exp M := Real.add_one_le_exp M
  have hℓ_pos : 0 < ℓ := by linarith only [hM1, hM_le_exp, hℓ_ge]
  have hℓ1 : 1 ≤ ℓ := by linarith only [hM1, hM_le_exp, hℓ_ge]
  set lam : ℝ := Real.log ℓ
  have hlam_ge : M ≤ lam := (Real.le_log_iff_exp_le hℓ_pos).mpr hℓ_ge
  have hlam1 : 1 ≤ lam := hM1.trans hlam_ge
  have hlam_pos : 0 < lam := by linarith only [hlam1]
  have hlam_le_ℓ : lam ≤ ℓ := by
    have h := Real.add_one_le_exp lam
    rw [Real.exp_log hℓ_pos] at h
    linarith only [h]
  have hquot2 : 2 ≤ lam / (2 * Real.log B) := by
    rw [le_div_iff₀ (mul_pos two_pos hlogB)]
    linarith only [hMlogB, hlam_ge]
  have hJ2 : 2 ≤ numBands s n := Nat.le_floor hquot2
  have hJ1 : 1 ≤ numBands s n := by omega
  have hnJ : (n : ℝ) / numBands s n ≤ C * n / lam := by
    have hlt : lam / (2 * Real.log B) < (numBands s n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hJ1r : (1 : ℝ) ≤ numBands s n := by exact_mod_cast hJ1
    have hJlow : lam / (4 * Real.log B) ≤ numBands s n := by
      have he : lam / (4 * Real.log B) = (lam / (2 * Real.log B)) / 2 := by ring
      linarith only [hlt, hJ1r, he]
    have hdiv : (n : ℝ) / numBands s n ≤ (n : ℝ) / (lam / (4 * Real.log B)) :=
      div_le_div_of_nonneg_left hn_pos.le (div_pos hlam_pos (mul_pos (by norm_num) hlogB)) hJlow
    have heq : (n : ℝ) / (lam / (4 * Real.log B)) = C_band * n / lam := by
      rw [div_div_eq_mul_div]; dsimp [C_band]; ring
    have hleC : C_band * n / lam ≤ C * n / lam := by
      apply div_le_div_of_nonneg_right _ hlam_pos.le
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hn_pos.le
    exact (hdiv.trans_eq heq).trans hleC
  have hmono : ∀ j, qT s n (j + 1) ≤ qT s n j := by
    intro j
    apply Nat.ceil_mono
    apply mul_le_mul_of_nonneg_right _ hn_pos.le
    unfold bandA
    rw [Real.exp_le_exp]
    have hpow : B ^ j ≤ B ^ (j + 1) :=
      pow_le_pow_right₀ (by linarith only [hB2] : (1 : ℝ) ≤ B) (Nat.le_succ j)
    exact mul_le_mul_of_nonpos_left hpow (by linarith only [hlam_pos])
  refine ⟨hJ1, hnJ, hmono, fun j hj => ?_⟩
  set a : ℝ := bandA s n j
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_up : a ≤ Real.exp (-2 * lam) := by
    have ha_eq : a = Real.exp (-2 * lam * B ^ j) := rfl
    rw [ha_eq, Real.exp_le_exp]
    have hBj1 : (1 : ℝ) ≤ B ^ j := one_le_pow₀ (by linarith only [hB2])
    have hmul := mul_le_mul_of_nonneg_left hBj1 (mul_nonneg zero_le_two hlam_pos.le)
    linarith only [hmul]
  have ha_le1 : a ≤ 1 := by
    refine ha_up.trans ?_
    rw [Real.exp_le_one_iff]
    linarith only [hlam_pos]
  have has_up : a ^ s ≤ Real.exp (-2 * lam) :=
    (pow_le_of_le_one ha_pos.le ha_le1 (by omega)).trans ha_up
  have htermB : a ^ s * ℓ * n ≤ n / lam := by
    have hexpℓ : Real.exp (-2 * lam) * ℓ ^ 2 = 1 := by
      have hℓexp : ℓ = Real.exp lam := (Real.exp_log hℓ_pos).symm
      calc Real.exp (-2 * lam) * ℓ ^ 2
          = Real.exp (-2 * lam) * (Real.exp lam * Real.exp lam) := by rw [hℓexp]; ring
        _ = Real.exp (-2 * lam + (lam + lam)) := by rw [← Real.exp_add, ← Real.exp_add]
        _ = Real.exp 0 := by congr 1; ring
        _ = 1 := Real.exp_zero
    have h1 : a ^ s * ℓ * lam ≤ 1 := by
      calc a ^ s * ℓ * lam ≤ a ^ s * ℓ * ℓ :=
            mul_le_mul_of_nonneg_left hlam_le_ℓ (mul_nonneg (pow_nonneg ha_pos.le s) hℓ_pos.le)
        _ = a ^ s * ℓ ^ 2 := by ring
        _ ≤ Real.exp (-2 * lam) * ℓ ^ 2 :=
            mul_le_mul_of_nonneg_right has_up (sq_nonneg ℓ)
        _ = 1 := hexpℓ
    rw [le_div_iff₀ hlam_pos]
    calc a ^ s * ℓ * n * lam = (a ^ s * ℓ * lam) * n := by ring
      _ ≤ 1 * n := mul_le_mul_of_nonneg_right h1 hn_pos.le
      _ = n := one_mul _
  have hBj_le : B ^ j ≤ Real.exp (lam / 2) := by
    have hj1 : (j : ℝ) ≤ numBands s n := by exact_mod_cast le_of_lt hj
    have hj2 : (numBands s n : ℝ) ≤ lam / (2 * Real.log B) :=
      Nat.floor_le (div_nonneg hlam_pos.le (mul_nonneg zero_le_two hlogB.le))
    have hjlog : (j : ℝ) * Real.log B ≤ lam / 2 := by
      have := mul_le_mul_of_nonneg_right (hj1.trans hj2) hlogB.le
      have hne : Real.log B ≠ 0 := hlogB.ne'
      calc (j : ℝ) * Real.log B ≤ (lam / (2 * Real.log B)) * Real.log B := this
        _ = lam / 2 := by field_simp
    calc B ^ j = (Real.exp (Real.log B)) ^ j := by rw [Real.exp_log hBpos]
      _ = Real.exp ((j : ℝ) * Real.log B) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (lam / 2) := Real.exp_le_exp.mpr hjlog
  have hexp_bound : (s : ℝ) * (2 * lam * B ^ j) ≤ ℓ / 2 := by
    have hsq := sq_le_four_exp (lam / 2) (half_pos hlam_pos).le
    have h64 : 64 * (s : ℝ) ≤ lam := hMs.trans hlam_ge
    have h4s : 4 * (s : ℝ) * lam ≤ Real.exp (lam / 2) := by
      have h1 : 64 * (s : ℝ) * lam ≤ lam * lam := mul_le_mul_of_nonneg_right h64 hlam_pos.le
      have h2 : (lam / 2) ^ 2 = lam * lam / 4 := by ring
      linarith only [hsq, h1, h2]
    have hprod : (2 * (s : ℝ) * lam) * Real.exp (lam / 2) ≤ ℓ / 2 := by
      have hmul := mul_le_mul_of_nonneg_right h4s (Real.exp_nonneg (lam / 2))
      rw [← Real.exp_add, add_halves, Real.exp_log hℓ_pos] at hmul
      linarith only [hmul]
    calc (s : ℝ) * (2 * lam * B ^ j)
        = (2 * (s : ℝ) * lam) * B ^ j := by ring
      _ ≤ (2 * (s : ℝ) * lam) * Real.exp (lam / 2) :=
          mul_le_mul_of_nonneg_left hBj_le (mul_nonneg (mul_nonneg zero_le_two (by linarith only [hs1])) hlam_pos.le)
      _ ≤ ℓ / 2 := hprod
  have hq2s : 2 * s ≤ qT s n j := by
    have h2lam : 2 * lam * B ^ j ≤ ℓ / 2 := by
      have h1 : 1 * (2 * lam * B ^ j) ≤ (s : ℝ) * (2 * lam * B ^ j) :=
        mul_le_mul_of_nonneg_right hs1 (mul_nonneg (mul_nonneg zero_le_two hlam_pos.le) (pow_nonneg hBpos.le j))
      linarith only [h1, hexp_bound]
    have han : Real.exp (ℓ / 2) ≤ a * n := by
      have hn_eq : (n : ℝ) = Real.exp ℓ := (Real.exp_log hn_pos).symm
      have ha_eq : a = Real.exp (-2 * lam * B ^ j) := rfl
      rw [ha_eq, hn_eq, ← Real.exp_add, Real.exp_le_exp]
      linarith only [h2lam]
    have hℓ64 : 64 * (s : ℝ) ≤ ℓ := (hMs.trans hlam_ge).trans hlam_le_ℓ
    have hexpℓ2 : ℓ / 2 + 1 ≤ Real.exp (ℓ / 2) := Real.add_one_le_exp (ℓ / 2)
    have h2sr : (2 * (s : ℝ)) ≤ (qT s n j : ℝ) := by
      have hceil : a * n ≤ (qT s n j : ℝ) := Nat.le_ceil _
      linarith only [hs1, hℓ64, hexpℓ2, han, hceil]
    exact_mod_cast h2sr
  have hinv_a : (1 / a) ^ s ≤ Real.exp (ℓ / 2) := by
    have h1a : 1 / a = Real.exp (2 * lam * B ^ j) := by
      have ha_eq : a = Real.exp (-2 * lam * B ^ j) := rfl
      rw [ha_eq, one_div, ← Real.exp_neg]
      congr 1; ring
    rw [h1a, ← Real.exp_nat_mul, Real.exp_le_exp]
    exact hexp_bound
  have htermA : (1 / a) ^ s * ℓ ≤ 16 * n / lam := by
    have hsq := sq_le_four_exp (ℓ / 2) (half_pos hℓ_pos).le
    have hℓ2 : ℓ ^ 2 ≤ 16 * Real.exp (ℓ / 2) := by
      have he : (ℓ / 2) ^ 2 = ℓ ^ 2 / 4 := by ring
      linarith only [hsq, he]
    rw [le_div_iff₀ hlam_pos]
    have hinv_nn : 0 ≤ (1 / a) ^ s := pow_nonneg (one_div_nonneg.mpr ha_pos.le) s
    calc (1 / a) ^ s * ℓ * lam
        ≤ (1 / a) ^ s * ℓ * ℓ := mul_le_mul_of_nonneg_left hlam_le_ℓ (mul_nonneg hinv_nn hℓ_pos.le)
      _ ≤ Real.exp (ℓ / 2) * ℓ * ℓ := by
          have hm : (1 / a) ^ s * (ℓ * ℓ) ≤ Real.exp (ℓ / 2) * (ℓ * ℓ) :=
            mul_le_mul_of_nonneg_right hinv_a (mul_nonneg hℓ_pos.le hℓ_pos.le)
          linarith only [hm]
      _ = Real.exp (ℓ / 2) * ℓ ^ 2 := by ring
      _ ≤ Real.exp (ℓ / 2) * (16 * Real.exp (ℓ / 2)) :=
          mul_le_mul_of_nonneg_left hℓ2 (Real.exp_nonneg _)
      _ = 16 * (Real.exp (ℓ / 2) * Real.exp (ℓ / 2)) := by ring
      _ = 16 * n := by rw [← Real.exp_add, add_halves, Real.exp_log hn_pos]
  have hlogn1 : Real.log ((n : ℝ) + 1) ≤ 2 * ℓ := by
    have hle : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
      have hnn : 3 * (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hn_real3 hn_pos.le
      have hsqn : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := (sq _).symm
      linarith only [hn_real3, hnn, hsqn]
    calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) :=
          Real.log_le_log (by linarith only [hn_pos]) hle
      _ = 2 * ℓ := by rw [Real.log_pow]; ring
  have hLT : (LT s t n j : ℝ) + 1 ≤ ((t : ℝ) + 1) * 2 ^ s * (1 / a) ^ s := by
    have h2a_nn : 0 ≤ (2 / a) ^ s := pow_nonneg (div_nonneg zero_le_two ha_pos.le) s
    have hfl : (LT s t n j : ℝ) ≤ (t : ℝ) * (2 / a) ^ s := by
      unfold LT
      by_cases hx : 0 ≤ ((t : ℝ) - 1) * (2 / bandA s n j) ^ s
      · exact (Nat.floor_le hx).trans (mul_le_mul_of_nonneg_right (by norm_num) h2a_nn)
      · rw [Nat.floor_eq_zero.mpr ((lt_of_not_ge hx).trans zero_lt_one), Nat.cast_zero]
        exact mul_nonneg (Nat.cast_nonneg t) h2a_nn
    have h1le : 1 ≤ (1 / a) ^ s := one_le_pow₀ ((one_le_div ha_pos).mpr ha_le1)
    have h2s1 : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
    have hprod1 : 1 ≤ 2 ^ s * (1 / a) ^ s := one_le_mul_of_one_le_of_one_le h2s1 h1le
    have h2div : (2 / a) ^ s = 2 ^ s * (1 / a) ^ s := by
      rw [← mul_pow]; congr 1; ring
    rw [h2div] at hfl
    calc (LT s t n j : ℝ) + 1
        ≤ (t : ℝ) * (2 ^ s * (1 / a) ^ s) + 2 ^ s * (1 / a) ^ s := add_le_add hfl hprod1
      _ = ((t : ℝ) + 1) * 2 ^ s * (1 / a) ^ s := by ring
  have hlogn1_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith only [hn_pos])
  have hr_le : (rT s t n j δ : ℝ) ≤ K₁ * (1 / a) ^ s * ℓ := by
    have h2δ_nn : 0 ≤ 2 / δ := div_nonneg zero_le_two hδ.le
    have hLT1_nn : 0 ≤ (LT s t n j : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
    have hceil : (rT s t n j δ : ℝ) ≤
        (2 / δ) * ((LT s t n j : ℝ) + 1) * Real.log ((n : ℝ) + 1) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg h2δ_nn hLT1_nn) hlogn1_nn))
    have h1 : (2 / δ) * ((LT s t n j : ℝ) + 1) * Real.log ((n : ℝ) + 1) ≤
        (2 / δ) * (((t : ℝ) + 1) * 2 ^ s * (1 / a) ^ s) * (2 * ℓ) := by
      apply mul_le_mul _ hlogn1 hlogn1_nn
      · exact mul_nonneg h2δ_nn (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg t) zero_le_one)
          (pow_nonneg zero_le_two s)) (pow_nonneg (one_div_nonneg.mpr ha_pos.le) s))
      · exact mul_le_mul_of_nonneg_left hLT h2δ_nn
    have h1a1 : 1 ≤ (1 / a) ^ s * ℓ :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ ((one_le_div ha_pos).mpr ha_le1)) hℓ1
    calc (rT s t n j δ : ℝ)
        ≤ (2 / δ) * (((t : ℝ) + 1) * 2 ^ s * (1 / a) ^ s) * (2 * ℓ) + 1 := by linarith only [hceil, h1]
      _ = ((4 / δ) * ((t : ℝ) + 1) * 2 ^ s) * ((1 / a) ^ s * ℓ) + 1 := by ring
      _ ≤ ((4 / δ) * ((t : ℝ) + 1) * 2 ^ s) * ((1 / a) ^ s * ℓ) + (1 / a) ^ s * ℓ := by linarith only [h1a1]
      _ = K₁ * (1 / a) ^ s * ℓ := by dsimp [K₁]; ring
  have hp_le : (qT s n (j + 1) : ℝ) ≤ a ^ (2 * s) * n + 1 := by
    have hband_next_pos : 0 < bandA s n (j + 1) := Real.exp_pos _
    have hband_next : bandA s n (j + 1) = a ^ (2 * s) := by
      dsimp [a, bandA]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      rw [pow_succ]
      ring
    have hceil : (qT s n (j + 1) : ℝ) ≤ bandA s n (j + 1) * n + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (mul_nonneg hband_next_pos.le hn_pos.le))
    rwa [hband_next] at hceil
  have hcost : (rT s t n j δ : ℝ) + rT s t n j δ * (2 * (qT s n (j + 1) : ℝ) / δ ^ 2) ≤
      C * n / lam := by
    have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have hp2 : 1 + 2 * (qT s n (j + 1) : ℝ) / δ ^ 2 ≤
        (1 + 2 / δ ^ 2) + (2 / δ ^ 2) * (a ^ (2 * s) * n) := by
      have hd : 2 * (qT s n (j + 1) : ℝ) / δ ^ 2 ≤ 2 * (a ^ (2 * s) * n + 1) / δ ^ 2 := by
        apply div_le_div_of_nonneg_right _ hδ2_pos.le
        linarith only [hp_le]
      calc 1 + 2 * (qT s n (j + 1) : ℝ) / δ ^ 2
          ≤ 1 + 2 * (a ^ (2 * s) * n + 1) / δ ^ 2 := by linarith only [hd]
        _ = (1 + 2 / δ ^ 2) + (2 / δ ^ 2) * (a ^ (2 * s) * n) := by ring
    have ha_cancel : (1 / a) ^ s * a ^ (2 * s) = a ^ s := by
      rw [two_mul, pow_add, ← mul_assoc, ← mul_pow, one_div_mul_cancel ha_pos.ne', one_pow, one_mul]
    have hmul : (rT s t n j δ : ℝ) * (1 + 2 * (qT s n (j + 1) : ℝ) / δ ^ 2) ≤
        (K₁ * (1 / a) ^ s * ℓ) * ((1 + 2 / δ ^ 2) + (2 / δ ^ 2) * (a ^ (2 * s) * n)) :=
      mul_le_mul hr_le hp2
        (add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hδ2_pos.le))
        (mul_nonneg (mul_nonneg hK₁.le (pow_nonneg (one_div_nonneg.mpr ha_pos.le) s)) hℓ_pos.le)
    have hexpand : (K₁ * (1 / a) ^ s * ℓ) * ((1 + 2 / δ ^ 2) + (2 / δ ^ 2) * (a ^ (2 * s) * n)) =
        K₁ * (1 + 2 / δ ^ 2) * ((1 / a) ^ s * ℓ) + K₁ * (2 / δ ^ 2) * (a ^ s * ℓ * n) := by
      calc (K₁ * (1 / a) ^ s * ℓ) * ((1 + 2 / δ ^ 2) + (2 / δ ^ 2) * (a ^ (2 * s) * n))
          = K₁ * (1 + 2 / δ ^ 2) * ((1 / a) ^ s * ℓ) +
            K₁ * (2 / δ ^ 2) * (((1 / a) ^ s * a ^ (2 * s)) * ℓ * n) := by ring
        _ = K₁ * (1 + 2 / δ ^ 2) * ((1 / a) ^ s * ℓ) + K₁ * (2 / δ ^ 2) * (a ^ s * ℓ * n) := by
            rw [ha_cancel]
    have hle_cost : K₁ * (1 + 2 / δ ^ 2) * ((1 / a) ^ s * ℓ) + K₁ * (2 / δ ^ 2) * (a ^ s * ℓ * n) ≤
        C_cost * n / lam := by
      have hA := mul_le_mul_of_nonneg_left htermA
        (mul_nonneg hK₁.le (add_nonneg zero_le_one (div_nonneg zero_le_two hδ2_pos.le)))
      have hB := mul_le_mul_of_nonneg_left htermB
        (mul_nonneg hK₁.le (div_nonneg zero_le_two hδ2_pos.le))
      calc K₁ * (1 + 2 / δ ^ 2) * ((1 / a) ^ s * ℓ) + K₁ * (2 / δ ^ 2) * (a ^ s * ℓ * n)
          ≤ K₁ * (1 + 2 / δ ^ 2) * (16 * n / lam) + K₁ * (2 / δ ^ 2) * (n / lam) := add_le_add hA hB
        _ = C_cost * n / lam := by dsimp [C_cost]; ring
    have hleC : C_cost * n / lam ≤ C * n / lam := by
      apply div_le_div_of_nonneg_right _ hlam_pos.le
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hn_pos.le
    calc (rT s t n j δ : ℝ) + rT s t n j δ * (2 * (qT s n (j + 1) : ℝ) / δ ^ 2)
        = (rT s t n j δ : ℝ) * (1 + 2 * (qT s n (j + 1) : ℝ) / δ ^ 2) := by ring
      _ ≤ C_cost * n / lam := (hmul.trans_eq hexpand).trans hle_cost
      _ ≤ C * n / lam := hleC
  exact ⟨hq2s, hcost⟩

/-! ### Block lemma -/

theorem block {n : ℕ} (G : SimpleGraph (Fin n)) (s t : ℕ) (hs : 1 ≤ s)
    (hG : ¬ HasInducedBiclique G s t)
    (A : Finset (Fin n)) (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (hApos : 0 < A.card)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (p q L r : ℕ)
    (hL : (t - 1) * A.card.choose s < (L + 1) * q.choose s)
    (hr : (1 - δ / 2) ^ r * ((n : ℝ) + 1) ^ L < 1) :
    ∃ T : Finset (Fin n),
      (T.card : ℝ) ≤ r + r * (2 * n * p / (δ * A.card)) +
        (univ.filter (fun v => p ≤ degIn G A v ∧ degIn G A v < q)).card ∧
      ∀ I, MaximalIndependent G I → Disjoint I T → ((I ∩ A).card : ℝ) < δ * A.card := by
  have hαpos : (0 : ℝ) < A.card := by exact_mod_cast hApos
  have hAn : A.card ≤ n := (Finset.card_le_univ A).trans (by simp)
  have hn0 : (0 : ℝ) < n := by
    have : (A.card : ℝ) ≤ n := by exact_mod_cast hAn
    linarith
  set Low := univ.filter (fun v => degIn G A v < p) with hLow
  set D := univ.filter (fun v => p ≤ degIn G A v ∧ degIn G A v < q)
  set K := univ.filter (fun v => q ≤ degIn G A v)
  set g : ℝ := 2 * n * p / (δ * A.card) with hg
  have hg0 : 0 ≤ g := by positivity
  set nbLow : Fin n → ℕ := fun x => (Low.filter (fun v => G.Adj x v)).card with hnbLow
  set Good := A.filter (fun x => (nbLow x : ℝ) ≤ g)
  set Bad := A.filter (fun x => ¬ (nbLow x : ℝ) ≤ g)
  have hsum : ∑ x ∈ A, nbLow x = ∑ v ∈ Low, degIn G A v := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := Low)
      (r := fun x v => G.Adj x v)
    refine h.trans (Finset.sum_congr rfl fun v _ => ?_)
    unfold Finset.bipartiteBelow degIn
    congr 1
    exact Finset.filter_congr fun x _ => G.adj_comm x v
  have hsumle : (∑ x ∈ A, (nbLow x : ℝ)) ≤ n * p := by
    have h1 : ∑ v ∈ Low, degIn G A v ≤ Low.card * p := by
      have := Finset.sum_le_card_nsmul Low (fun v => degIn G A v) p
        (fun v hv => le_of_lt (Finset.mem_filter.mp hv).2)
      simpa using this
    have h2 : Low.card ≤ n := (Finset.card_le_univ Low).trans (by simp)
    have : ∑ x ∈ A, nbLow x ≤ n * p := by
      rw [hsum]; exact h1.trans (Nat.mul_le_mul_right _ h2)
    exact_mod_cast this
  have hbad : (Bad.card : ℝ) ≤ δ * A.card / 2 := by
    by_cases hp : p = 0
    · have hB : Bad = ∅ := by
        apply Finset.filter_false_of_mem
        intro x _
        have h0 : nbLow x = 0 := by
          simp only [hnbLow]
          rw [Finset.card_eq_zero]
          apply Finset.filter_false_of_mem
          intro v hv
          simp [hLow, hp] at hv
        simp [h0, hg0]
      rw [hB]; simp; positivity
    · have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
      have hgpos : 0 < g := by rw [hg]; positivity
      have h1 : (Bad.card : ℝ) * g ≤ ∑ x ∈ Bad, (nbLow x : ℝ) := by
        have := Finset.card_nsmul_le_sum Bad (fun x => (nbLow x : ℝ)) g
          (fun x hx => le_of_lt (not_le.mp (Finset.mem_filter.mp hx).2))
        simpa using this
      have h2 : ∑ x ∈ Bad, (nbLow x : ℝ) ≤ ∑ x ∈ A, (nbLow x : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
      have h3 : δ * A.card / 2 * g = n * p := by
        rw [hg]; field_simp
      have h4 : (Bad.card : ℝ) * g ≤ δ * A.card / 2 * g := by linarith only [h1, h2, hsumle, h3]
      exact le_of_mul_le_mul_right h4 hgpos
  set avoid : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) :=
    fun S W => S.filter (fun x => ∀ w ∈ W, ¬ G.Adj x w)
  set Ws := (K.powerset.filter (fun W => W.card ≤ L)).filter
    (fun W => δ * A.card ≤ ((avoid A W).card : ℝ))
  set F := Ws.image (fun W => avoid Good W)
  have hGoodle : (Good.card : ℝ) ≤ A.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hFprop : ∀ X ∈ F, X ⊆ Good ∧ X.Nonempty ∧ δ / 2 * Good.card ≤ X.card := by
    intro X hX
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hX
    have hWbig := (Finset.mem_filter.mp hW).2
    have hsub : avoid A W ⊆ avoid Good W ∪ Bad := by
      intro x hx
      obtain ⟨hxA, hxW⟩ := Finset.mem_filter.mp hx
      by_cases hgx : (nbLow x : ℝ) ≤ g
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxA, hgx⟩, hxW⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxA, hgx⟩)
    have hc : ((avoid A W).card : ℝ) ≤ (avoid Good W).card + Bad.card := by
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      exact_mod_cast this
    have hbig : δ * A.card / 2 ≤ ((avoid Good W).card : ℝ) := by linarith only [hWbig, hc, hbad]
    refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
    · rw [← Finset.card_pos]
      have : (0 : ℝ) < (avoid Good W).card := lt_of_lt_of_le (by positivity) hbig
      exact_mod_cast this
    · calc δ / 2 * (Good.card : ℝ) ≤ δ / 2 * A.card := by gcongr
        _ = δ * A.card / 2 := by ring
        _ ≤ _ := hbig
  have hFcard : (F.card : ℝ) ≤ ((n : ℝ) + 1) ^ L := by
    have h1 : F.card ≤ (K.powerset.filter (fun W => W.card ≤ L)).card :=
      Finset.card_image_le.trans (Finset.card_filter_le _ _)
    have h2 := card_small_subsets K L
    have h3 : (K.card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ K).trans (by simp)
    calc (F.card : ℝ) ≤ _ := by exact_mod_cast h1
      _ ≤ _ := h2
      _ ≤ _ := by gcongr
  have hβ : 0 ≤ 1 - δ / 2 := by linarith
  obtain ⟨H, hHsub, hHcard, hHhit⟩ := exists_hitting Good (δ / 2) (by positivity) (by linarith)
    r F hFprop (by
      calc (1 - δ / 2) ^ r * (F.card : ℝ) ≤ (1 - δ / 2) ^ r * ((n : ℝ) + 1) ^ L := by gcongr
        _ < 1 := hr)
  set NL := Low.filter (fun v => ∃ h ∈ H, G.Adj h v)
  refine ⟨H ∪ D ∪ NL, ?_, ?_⟩
  · have hNL : (NL.card : ℝ) ≤ r * g := by
      have h1 : NL ⊆ H.biUnion (fun h => Low.filter (fun v => G.Adj h v)) := by
        intro v hv
        obtain ⟨hvL, h, hh, hadj⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_filter.mpr ⟨hvL, hadj⟩⟩
      have h2 : (NL.card : ℝ) ≤ ∑ h ∈ H, (nbLow h : ℝ) := by
        have := (Finset.card_le_card h1).trans Finset.card_biUnion_le
        exact_mod_cast this
      have h3 : ∑ h ∈ H, (nbLow h : ℝ) ≤ H.card * g := by
        have := Finset.sum_le_card_nsmul H (fun h => (nbLow h : ℝ)) g
          (fun h hh => (Finset.mem_filter.mp (hHsub hh)).2)
        simpa using this
      have h4 : (H.card : ℝ) * g ≤ r * g := by gcongr
      linarith only [h2, h3, h4]
    have hc1 : ((H ∪ D ∪ NL).card : ℝ) ≤ H.card + D.card + NL.card := by
      have := (Finset.card_union_le (H ∪ D) NL).trans
        (Nat.add_le_add_right (Finset.card_union_le H D) _)
      exact_mod_cast this
    have hHcr : (H.card : ℝ) ≤ r := by exact_mod_cast hHcard
    linarith only [hc1, hHcr, hNL]
  · intro I hI hdisj
    have hIind := hI.1
    set W := I.filter (fun v => q ≤ degIn G A v)
    have hWcard : W.card ≤ L := by
      have h1 := high_count G s t hs hG A hA I hIind q
      have h2 : W.card * q.choose s < (L + 1) * q.choose s := lt_of_le_of_lt h1 hL
      have := Nat.lt_of_mul_lt_mul_right h2
      omega
    by_contra hcon
    have hcon' : δ * A.card ≤ ((I ∩ A).card : ℝ) := not_lt.mp hcon
    have hsubIA : I ∩ A ⊆ avoid A W := by
      intro x hx
      obtain ⟨hxI, hxA⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_filter.mpr ⟨hxA, fun w hw => hIind x hxI w (Finset.mem_filter.mp hw).1⟩
    have hWs' : W ∈ Ws := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hWcard⟩, ?_⟩
      · intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
      · calc δ * (A.card : ℝ) ≤ _ := hcon'
          _ ≤ _ := by exact_mod_cast Finset.card_le_card hsubIA
    obtain ⟨h, hhH, hhX⟩ := hHhit (avoid Good W) (Finset.mem_image.mpr ⟨W, hWs', rfl⟩)
    have hhW : ∀ w ∈ W, ¬ G.Adj h w := (Finset.mem_filter.mp hhX).2
    have hhT : h ∈ H ∪ D ∪ NL := Finset.mem_union_left _ (Finset.mem_union_left _ hhH)
    have hhI : h ∉ I := fun hh => Finset.disjoint_left.mp hdisj hh hhT
    obtain ⟨v, hvI, hadj⟩ := hI.2 h hhI
    have hvT : v ∉ H ∪ D ∪ NL := fun hv => Finset.disjoint_left.mp hdisj hvI hv
    by_cases h1 : degIn G A v < p
    · exact hvT (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, h, hhH, hadj⟩))
    by_cases h2 : degIn G A v < q
    · exact hvT (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp h1, h2⟩)))
    exact hhW v (Finset.mem_filter.mpr ⟨hvI, not_lt.mp h2⟩) hadj

/-! ### Choosing a sparse band -/

theorem exists_band {n : ℕ} (deg : Fin n → ℕ) (Q : ℕ → ℕ) (hQ : ∀ j, Q (j + 1) ≤ Q j)
    (J : ℕ) (hJ : 1 ≤ J) :
    ∃ j < J, (((univ : Finset (Fin n)).filter
      (fun v => Q (j + 1) ≤ deg v ∧ deg v < Q j)).card : ℝ) ≤ n / J := by
  by_contra hcon
  have hcon' : ∀ j < J, (n : ℝ) / J < (((univ : Finset (Fin n)).filter
      (fun v => Q (j + 1) ≤ deg v ∧ deg v < Q j)).card : ℝ) :=
    fun j hj => not_le.mp fun hle => hcon ⟨j, hj, hle⟩
  have hanti : Antitone Q := antitone_nat_of_succ_le hQ
  set Dj : ℕ → Finset (Fin n) := fun j => (univ : Finset (Fin n)).filter
      (fun v => Q (j + 1) ≤ deg v ∧ deg v < Q j) with hDj
  have hdisj : (↑(range J) : Set ℕ).PairwiseDisjoint Dj := by
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [hDj, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    rcases lt_or_gt_of_ne hij with h | h
    · have := hanti (show i + 1 ≤ j by omega); omega
    · have := hanti (show j + 1 ≤ i by omega); omega
  have hcard : ((range J).biUnion Dj).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  rw [Finset.card_biUnion hdisj] at hcard
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hlt : (n : ℝ) < ∑ j ∈ range J, ((Dj j).card : ℝ) := by
    calc (n : ℝ) = ∑ j ∈ range J, ((n : ℝ) / J) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
      _ < _ := Finset.sum_lt_sum_of_nonempty (by simp; omega)
          (fun j hj => hcon' j (by simpa using hj))
  have : (∑ j ∈ range J, ((Dj j).card : ℝ)) ≤ n := by exact_mod_cast hcard
  linarith

/-! ### One block with the right parameters -/

theorem block_bound (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
      ¬ HasInducedBiclique G s t → ∀ A : Finset (Fin n), (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) →
      c * n / 2 ≤ A.card →
      ∃ T : Finset (Fin n), (T.card : ℝ) ≤ C * n / Real.log (Real.log n) ∧
        ∀ I, MaximalIndependent G I → Disjoint I T → ((I ∩ A).card : ℝ) < c / 2 * A.card := by
  obtain ⟨C, hC, N, hN, hasym⟩ := asym s t hs (c / 2) (by positivity) (by linarith)
  refine ⟨2 * C, by positivity, N, hN, fun n hn G hG A hA hAc => ?_⟩
  obtain ⟨hJ, hnJ, hmono, hbands⟩ := hasym n hn
  have hn0 : (0 : ℝ) < n := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hN.trans hn
    linarith
  have hApos : 0 < A.card := by
    have : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hAc
    exact_mod_cast this
  obtain ⟨j, hjJ, hDj⟩ := exists_band (degIn G A) (qT s n) hmono (numBands s n) hJ
  obtain ⟨hq2s, hcost⟩ := hbands j hjJ
  have ha : 0 < bandA s n j := Real.exp_pos _
  have haq : bandA s n j * n ≤ qT s n j := Nat.le_ceil _
  have hAn : A.card ≤ n := (Finset.card_le_univ A).trans (by simp)
  have hratio := choose_ratio A.card n (qT s n j) s (bandA s n j) ha hAn hq2s haq
  have hqpos : 0 < (qT s n j).choose s := Nat.choose_pos (by omega)
  have hL : (t - 1) * A.card.choose s < (LT s t n j + 1) * (qT s n j).choose s := by
    have hfl : ((t : ℝ) - 1) * (2 / bandA s n j) ^ s < (LT s t n j : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht]; simp
    have hqp : (0 : ℝ) < (qT s n j).choose s := by exact_mod_cast hqpos
    have ht0 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
      have : (1 : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    have : (((t - 1) * A.card.choose s : ℕ) : ℝ) <
        (((LT s t n j + 1) * (qT s n j).choose s : ℕ) : ℝ) := by
      push_cast
      rw [ht1]
      calc ((t : ℝ) - 1) * (A.card.choose s : ℝ)
          ≤ ((t : ℝ) - 1) * ((2 / bandA s n j) ^ s * (qT s n j).choose s) := by gcongr
        _ = (((t : ℝ) - 1) * (2 / bandA s n j) ^ s) * (qT s n j).choose s := by ring
        _ < ((LT s t n j : ℝ) + 1) * (qT s n j).choose s := by gcongr
    exact_mod_cast this
  have hr := r_cond n (LT s t n j) (rT s t n j (c / 2)) (by omega) (c / 2) (by positivity)
    (by linarith) (Nat.le_ceil _)
  obtain ⟨T, hTcard, hTprop⟩ := block G s t hs hG A hA hApos (c / 2) (by positivity)
    (by linarith) (qT s n (j + 1)) (qT s n j) (LT s t n j) (rT s t n j (c / 2)) hL hr
  refine ⟨T, ?_, hTprop⟩
  have hp0 : (0 : ℝ) ≤ qT s n (j + 1) := by positivity
  have hg : 2 * (n : ℝ) * (qT s n (j + 1)) / (c / 2 * A.card) ≤
      2 * (qT s n (j + 1) : ℝ) / (c / 2) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : c / 2 * n ≤ A.card := by
      have he : c / 2 * n = c * n / 2 := by ring
      linarith only [hAc, he]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * qT s n (j + 1) * (c / 2))
    have h3 : 2 * (qT s n (j + 1) : ℝ) * (c / 2) * (c / 2 * n) =
        2 * (n : ℝ) * (qT s n (j + 1)) * (c / 2) ^ 2 := by ring
    have h4 : 2 * (qT s n (j + 1) : ℝ) * (c / 2) * A.card =
        2 * (qT s n (j + 1) : ℝ) * (c / 2 * A.card) := by ring
    linarith only [h2, h3, h4]
  have hr0 : (0 : ℝ) ≤ rT s t n j (c / 2) := by positivity
  have h3 : (rT s t n j (c / 2) : ℝ) * (2 * (n : ℝ) * (qT s n (j + 1)) / (c / 2 * A.card)) ≤
      (rT s t n j (c / 2) : ℝ) * (2 * (qT s n (j + 1) : ℝ) / (c / 2) ^ 2) :=
    mul_le_mul_of_nonneg_left hg hr0
  have hDjC : (((univ : Finset (Fin n)).filter
      (fun v => qT s n (j + 1) ≤ degIn G A v ∧ degIn G A v < qT s n j)).card : ℝ) ≤
      C * n / Real.log (Real.log n) := hDj.trans hnJ
  calc (T.card : ℝ) ≤ _ := hTcard
    _ ≤ C * n / Real.log (Real.log n) + C * n / Real.log (Real.log n) := by
        linarith only [hcost, h3, hDjC]
    _ = 2 * C * n / Real.log (Real.log n) := by ring

/-! ### Covering by independent blocks -/

theorem cover {n : ℕ} (G : SimpleGraph (Fin n)) (c B : ℝ) (hc : 0 < c) (hB : 0 ≤ B) (hn : 0 < n)
    (hblock : ∀ A : Finset (Fin n), (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) → c * n / 2 ≤ A.card →
      ∃ T : Finset (Fin n), (T.card : ℝ) ≤ B ∧
        ∀ I, MaximalIndependent G I → Disjoint I T → ((I ∩ A).card : ℝ) < c / 2 * A.card) :
    ∃ T : Finset (Fin n), (T.card : ℝ) ≤ 2 / c * B ∧
      ∀ I, MaximalIndependent G I → Disjoint I T → (I.card : ℝ) < c * n := by
  have key : ∀ k : ℕ, ∀ R : Finset (Fin n), (R.card : ℝ) < (k + 1) * (c * n / 2) →
      ∃ T : Finset (Fin n), (T.card : ℝ) ≤ k * B ∧ ∀ I, MaximalIndependent G I → Disjoint I T →
        ((I ∩ R).card : ℝ) < c / 2 * R.card + c * n / 2 := by
    intro k
    induction k with
    | zero =>
      intro R hR
      refine ⟨∅, by simp, fun I _ _ => ?_⟩
      have h1 : ((I ∩ R).card : ℝ) ≤ R.card := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      have h2 : (0 : ℝ) ≤ c / 2 * R.card := by positivity
      simp only [Nat.cast_zero, zero_add, one_mul] at hR
      linarith only [h1, h2, hR]
    | succ k ih =>
      intro R hR
      by_cases hex : ∃ A ⊆ R, (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) ∧ c * n / 2 ≤ A.card
      · obtain ⟨A, hAR, hAi, hAc⟩ := hex
        obtain ⟨TA, hTA, hTAI⟩ := hblock A hAi hAc
        have hRsplit : (R.card : ℝ) = A.card + (R \ A).card := by
          have := Finset.card_sdiff_add_card_eq_card hAR
          have hsd : ((R \ A).card : ℝ) + A.card = R.card := by exact_mod_cast this
          linarith only [hsd]
        have hR' : ((R \ A).card : ℝ) < (k + 1) * (c * n / 2) := by
          push_cast at hR
          have he : ((k : ℝ) + 1 + 1) * (c * n / 2) = ((k : ℝ) + 1) * (c * n / 2) + c * n / 2 := by ring
          linarith only [hR, hRsplit, hAc, he]
        obtain ⟨T', hT', hT'I⟩ := ih (R \ A) hR'
        refine ⟨T' ∪ TA, ?_, fun I hI hdisj => ?_⟩
        · have := Finset.card_union_le T' TA
          have hcu : ((T' ∪ TA).card : ℝ) ≤ T'.card + TA.card := by exact_mod_cast this
          push_cast
          have he : ((k : ℝ) + 1) * B = k * B + B := by ring
          linarith only [hcu, hT', hTA, he]
        · have hd1 : Disjoint I T' := Finset.disjoint_of_subset_right Finset.subset_union_left hdisj
          have hd2 : Disjoint I TA := Finset.disjoint_of_subset_right Finset.subset_union_right hdisj
          have h1 := hT'I I hI hd1
          have h2 := hTAI I hI hd2
          have hunion : I ∩ R = (I ∩ A) ∪ (I ∩ (R \ A)) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ⟨hxI, hxR⟩
              by_cases hxA : x ∈ A
              · exact Or.inl ⟨hxI, hxA⟩
              · exact Or.inr ⟨hxI, hxR, hxA⟩
            · rintro (⟨hxI, hxA⟩ | ⟨hxI, hxR, _⟩)
              · exact ⟨hxI, hAR hxA⟩
              · exact ⟨hxI, hxR⟩
          have hdj : Disjoint (I ∩ A) (I ∩ (R \ A)) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
          have hsplit : ((I ∩ R).card : ℝ) = (I ∩ A).card + (I ∩ (R \ A)).card := by
            rw [hunion]
            exact_mod_cast Finset.card_union_of_disjoint hdj
          rw [hsplit, hRsplit]
          have he : c / 2 * ((A.card : ℝ) + (R \ A).card) + c * n / 2 =
              c / 2 * A.card + (c / 2 * (R \ A).card + c * n / 2) := by ring
          linarith only [h1, h2, he]
      · have hex' : ∀ A ⊆ R, (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) → (A.card : ℝ) < c * n / 2 :=
          fun A hAR hAi => not_le.mp fun hle => hex ⟨A, hAR, hAi, hle⟩
        refine ⟨∅, by simp; exact mul_nonneg (add_nonneg (Nat.cast_nonneg k) zero_le_one) hB, fun I hI _ => ?_⟩
        have hIR := hex' (I ∩ R) Finset.inter_subset_right
          (fun u hu v hv => hI.1 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1)
        have h2 : (0 : ℝ) ≤ c / 2 * R.card := by positivity
        linarith only [hIR, h2]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨T, hT, hTI⟩ := key ⌊2 / c⌋₊ univ (by
    simp only [Finset.card_univ, Fintype.card_fin]
    have h1 : 2 / c < (⌊2 / c⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : 2 < ((⌊2 / c⌋₊ : ℝ) + 1) * c := (div_lt_iff₀ hc).mp h1
    have h3 := mul_lt_mul_of_pos_right h2 (half_pos hn')
    have h4 : 2 * ((n : ℝ) / 2) = (n : ℝ) := by ring
    have h5 : ((⌊2 / c⌋₊ : ℝ) + 1) * c * ((n : ℝ) / 2) = ((⌊2 / c⌋₊ : ℝ) + 1) * (c * n / 2) := by ring
    linarith only [h3, h4, h5])
  refine ⟨T, ?_, fun I hI hd => ?_⟩
  · exact hT.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg zero_le_two hc.le)) hB)
  · have hIu := hTI I hI hd
    simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hIu
    have he : c / 2 * (n : ℝ) + c * n / 2 = c * n := by ring
    linarith only [hIu, he]

end BETAux

theorem solution(s t : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t) (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ G : SimpleGraph (Fin n), ¬ HasInducedBiclique G s t →
        ∃ T : Finset (Fin n), Transversal G (c*n) T ∧
          (T.card : ℝ) ≤ C*n/Real.log (Real.log n) := by
  obtain ⟨C, hC, N, hN, hbb⟩ := BETAux.block_bound s t (by omega) (by omega) c hc hc'
  refine ⟨2 / c * C, by positivity, N, hN, fun n hn G hG => ?_⟩
  have hn0 : 0 < n := by omega
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hN.trans hn
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hB0 : 0 ≤ C * n / Real.log (Real.log n) :=
    div_nonneg (by positivity) (Real.log_nonneg hlog1)
  obtain ⟨T, hT, hTI⟩ := BETAux.cover G c (C * n / Real.log (Real.log n)) hc hB0 hn0
    (fun A hA hAc => hbb n hn G hG A hA hAc)
  refine ⟨T, fun S hS hSc => ?_, ?_⟩
  · by_contra hne
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun u huS huT => hne ⟨u, huT, huS⟩
    have := hTI S hS hdisj
    linarith
  · calc (T.card : ℝ) ≤ 2 / c * (C * n / Real.log (Real.log n)) := hT
      _ = 2 / c * C * n / Real.log (Real.log n) := by ring
