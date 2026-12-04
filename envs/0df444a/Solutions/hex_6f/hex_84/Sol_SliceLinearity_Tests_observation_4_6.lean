-- Prove2me | solution 1 for SliceLinearity.Tests.observation_4_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:09:24.448967+00:00
-- url     : https://prove2.me/submissions/3eb18c75-6d23-400d-a76f-c34ee8227455

import Mathlib
import Definitions.hex_d8.hex_e5.Def_SliceLinearity_Tests_FiniteFourier


open SliceLinearity.Tests

theorem obs46_part1 {E : Type*} [AddCommGroup E] {k : ℕ} (T : (Fin k → E) → ℂ) (N : E → ℝ)
    (hN : ∀ x, 0 ≤ N x)
    (hadd : ∀ (i : Fin k) (u : Fin k → E) (a b : E),
        T (Function.update u i (a + b)) = T (Function.update u i a) + T (Function.update u i b))
    (C : ℝ) (f g : Fin k → E)
    (hb : ∀ (i : Fin k) (h : E) (u : Fin k → E), (∀ j, j ≠ i → u j = f j ∨ u j = g j) →
          ‖T (Function.update u i h)‖ ≤ C * N h) :
    ‖T f - T g‖ ≤ C * ∑ i, N (f i - g i) ∧
      C * ∑ i, N (f i - g i) ≤ (k : ℝ) * C * ⨆ i, N (f i - g i) := by
  classical
  let w : ℕ → Fin k → E := fun m j => if j.val < m then g j else f j
  have hw : ∀ m j, w m j = f j ∨ w m j = g j := by
    intro m j; simp only [w]; split_ifs <;> simp
  have key : ∀ m, m ≤ k → ‖T f - T (w m)‖ ≤
      C * ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < m), N (f i - g i) := by
    intro m
    induction m with
    | zero => intro _; simp [w]
    | succ m ih =>
      intro hm
      have hmk : m < k := hm
      set i0 : Fin k := ⟨m, hmk⟩ with hi0
      have e1 : Function.update (w m) i0 (g i0) = w (m+1) := by
        funext j
        simp only [w, Function.update_apply]
        by_cases hj : j = i0
        · subst hj; simp [i0]
        · have : j.val ≠ m := fun h => hj (Fin.ext h)
          simp only [hj, if_false]
          by_cases h1 : j.val < m
          · simp [h1, show j.val < m + 1 by omega]
          · simp [h1, show ¬ j.val < m + 1 by omega]
      have e0 : Function.update (w m) i0 (f i0) = w m := by
        funext j
        simp only [Function.update_apply]
        by_cases hj : j = i0
        · subst hj; simp [w, i0]
        · simp [hj]
      have hdiff : T (w m) - T (w (m+1)) = T (Function.update (w m) i0 (f i0 - g i0)) := by
        have := hadd i0 (w m) (f i0 - g i0) (g i0)
        rw [sub_add_cancel, e0, e1] at this
        rw [this]; ring
      have hs : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < m + 1), N (f i - g i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < m), N (f i - g i) + N (f i0 - g i0) := by
        rw [show Finset.univ.filter (fun i : Fin k => i.val < m + 1) =
            insert i0 (Finset.univ.filter (fun i : Fin k => i.val < m)) by
              ext j; simp [Fin.ext_iff, i0]; omega,
          Finset.sum_insert (by simp [i0])]
        ring
      have hstep : ‖T (w m) - T (w (m+1))‖ ≤ C * N (f i0 - g i0) := by
        rw [hdiff]; exact hb i0 _ (w m) (fun j _ => hw m j)
      calc ‖T f - T (w (m+1))‖ ≤ ‖T f - T (w m)‖ + ‖T (w m) - T (w (m+1))‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add (ih (by omega)) hstep
        _ = _ := by rw [hs]; ring
  refine ⟨?_, ?_⟩
  · have hwk : w k = g := by funext j; simp [w, j.isLt]
    have := key k le_rfl
    rw [hwk] at this
    simpa using this
  · have hbdd : BddAbove (Set.range fun i => N (f i - g i)) := (Set.finite_range _).bddAbove
    by_cases hC : 0 ≤ C
    · have : ∑ i, N (f i - g i) ≤ (k : ℝ) * ⨆ i, N (f i - g i) := by
        calc ∑ i, N (f i - g i) ≤ ∑ _i : Fin k, ⨆ i, N (f i - g i) :=
              Finset.sum_le_sum fun i _ => le_ciSup hbdd i
          _ = _ := by simp
      calc C * ∑ i, N (f i - g i) ≤ C * ((k : ℝ) * ⨆ i, N (f i - g i)) :=
            mul_le_mul_of_nonneg_left this hC
        _ = _ := by ring
    · replace hC := not_le.mp hC
      have hz : ∀ i, N (f i - g i) = 0 := by
        intro i
        have h1 := hb i (f i - g i) f (fun j _ => Or.inl rfl)
        have h2 := norm_nonneg (T (Function.update f i (f i - g i)))
        have h3 := hN (f i - g i)
        nlinarith
      simp [hz]

theorem obs46_part2 {F H : Type*} [Field F] [Fintype F] [AddCommGroup H] [Module F H] [Fintype H]
    (k : ℕ) (hk : 3 ≤ k) (lam : F) (hlam : lam ≠ 0)
    (f g : Fin k → H → ℂ) (hf : ∀ i x, ‖f i x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1)
    (i : Fin k) (h : H → ℂ) (u : Fin k → H → ℂ) (hu : ∀ j, j ≠ i → u j = f j ∨ u j = g j) :
    ‖mixedAvg k lam (Function.update u i h)‖ ≤ 1 * l1Unif h := by
  classical
  set c : Fin k → F := kiwiCoeff k lam with hc_def
  have hc : ∀ j, c j ≠ 0 := by
    intro j; simp only [hc_def, kiwiCoeff]; split_ifs <;> simp [hlam]
  set R := kiwiRel (F := F) (H := H) k lam with hR
  have hmem : ∀ t, t ∈ R ↔ ∑ j, c j • t j = 0 := by intro t; simp [R, kiwiRel, c]
  have hadd : ∀ t s, t ∈ R → s ∈ R → t + s ∈ R := by
    intro t s ht hs
    rw [hmem] at *
    simp [smul_add, Finset.sum_add_distrib, ht, hs]
  have hsub : ∀ t s, t ∈ R → s ∈ R → t - s ∈ R := by
    intro t s ht hs
    rw [hmem] at *
    simp [smul_sub, Finset.sum_sub_distrib, ht, hs]
  obtain ⟨j, hji⟩ : ∃ j : Fin k, j ≠ i := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
  have hshift : ∀ y : H, ∃ s ∈ R, s i = y := by
    intro y
    refine ⟨Pi.single i y + Pi.single j (-((c j)⁻¹ * c i) • y), ?_, ?_⟩
    · rw [hmem]
      simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      have e1 : ∑ l, c l • (Pi.single i y : Fin k → H) l = c i • y := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      have e2 : ∑ l, c l • (Pi.single j (-((c j)⁻¹ * c i) • y) : Fin k → H) l =
          c j • (-((c j)⁻¹ * c i) • y) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      rw [e1, e2, smul_smul, mul_neg, mul_inv_cancel_left₀ (hc j), neg_smul, add_neg_cancel]
    · simp [hji.symm]
  set φ : H → ℝ := fun x => ‖h x‖
  have htrans : ∀ y : H, ∑ t ∈ R, φ (t i + y) = ∑ t ∈ R, φ (t i) := by
    intro y
    obtain ⟨s, hsR, hsi⟩ := hshift y
    refine Finset.sum_nbij' (fun t => t + s) (fun t => t - s) (fun t ht => hadd t s ht hsR)
      (fun t ht => hsub t s ht hsR) (fun t _ => by simp) (fun t _ => by simp) ?_
    intro t _; simp [hsi]
  have hcount : (Fintype.card H : ℝ) * ∑ t ∈ R, φ (t i) = (R.card : ℝ) * ∑ x, φ x := by
    calc (Fintype.card H : ℝ) * ∑ t ∈ R, φ (t i) = ∑ y : H, ∑ t ∈ R, φ (t i + y) := by
          simp [htrans]
      _ = ∑ t ∈ R, ∑ y : H, φ (t i + y) := Finset.sum_comm
      _ = ∑ t ∈ R, ∑ x : H, φ x := by
          refine Finset.sum_congr rfl fun t _ => ?_
          exact Fintype.sum_equiv (Equiv.addLeft (t i)) _ _ (fun y => rfl)
      _ = _ := by simp
  have hRpos : (0 : ℝ) < R.card := by
    have : (0 : Fin k → H) ∈ R := by rw [hmem]; simp
    exact_mod_cast Finset.card_pos.mpr ⟨0, this⟩
  have hHpos : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hterm : ∀ t : Fin k → H, ‖∏ l, (if kiwiConj k l then (starRingEnd ℂ)
      (Function.update u i h l (t l)) else Function.update u i h l (t l))‖ ≤ φ (t i) := by
    intro t
    rw [norm_prod]
    calc ∏ l, ‖(if kiwiConj k l then (starRingEnd ℂ)
          (Function.update u i h l (t l)) else Function.update u i h l (t l))‖
        ≤ ∏ l, (if l = i then φ (t i) else 1) := by
          apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          intro l _
          have hn : ‖(if kiwiConj k l then (starRingEnd ℂ)
              (Function.update u i h l (t l)) else Function.update u i h l (t l))‖ =
              ‖Function.update u i h l (t l)‖ := by
            split_ifs <;> simp
          rw [hn]
          by_cases hl : l = i
          · subst hl; simp [φ]
          · simp only [hl, if_false, Function.update_of_ne hl]
            rcases hu l hl with e | e <;> rw [e]
            · exact hf l _
            · exact hg l _
      _ = φ (t i) := by simp
  unfold mixedAvg
  rw [← hR, norm_div, Complex.norm_natCast, one_mul, l1Unif]
  rw [div_le_div_iff₀ hRpos hHpos]
  calc ‖∑ t ∈ R, ∏ l, (if kiwiConj k l then (starRingEnd ℂ)
          (Function.update u i h l (t l)) else Function.update u i h l (t l))‖ *
        (Fintype.card H : ℝ)
      ≤ (∑ t ∈ R, φ (t i)) * (Fintype.card H : ℝ) := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => hterm t)
    _ = (∑ x, ‖h x‖) * R.card := by rw [mul_comm, hcount]; simp [φ, mul_comm]

theorem solution :
    (∀ {E : Type*} [AddCommGroup E] {k : ℕ} (T : (Fin k → E) → ℂ) (N : E → ℝ),
      (∀ x, 0 ≤ N x) →
      (∀ (i : Fin k) (u : Fin k → E) (a b : E),
        T (Function.update u i (a + b)) = T (Function.update u i a) + T (Function.update u i b)) →
      ∀ (C : ℝ) (f g : Fin k → E),
        (∀ (i : Fin k) (h : E) (u : Fin k → E), (∀ j, j ≠ i → u j = f j ∨ u j = g j) →
          ‖T (Function.update u i h)‖ ≤ C * N h) →
        ‖T f - T g‖ ≤ C * ∑ i, N (f i - g i) ∧
          C * ∑ i, N (f i - g i) ≤ (k : ℝ) * C * ⨆ i, N (f i - g i)) ∧
    (∀ {F H : Type*} [Field F] [Fintype F] [AddCommGroup H] [Module F H] [Fintype H]
      (k : ℕ), 3 ≤ k → ∀ lam : F, lam ≠ 0 →
      ∀ f g : Fin k → H → ℂ, (∀ i x, ‖f i x‖ ≤ 1) → (∀ i x, ‖g i x‖ ≤ 1) →
      ∀ (i : Fin k) (h : H → ℂ) (u : Fin k → H → ℂ), (∀ j, j ≠ i → u j = f j ∨ u j = g j) →
        ‖mixedAvg k lam (Function.update u i h)‖ ≤ 1 * l1Unif h) :=
  ⟨fun T N hN hadd C f g hb => obs46_part1 T N hN hadd C f g hb,
   fun k hk lam hlam f g hf hg i h u hu => obs46_part2 k hk lam hlam f g hf hg i h u hu⟩
