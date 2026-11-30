-- Prove2me | solution 1 for FoundationsML.MultiClass.multiway_tree_growth_vw_run_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:57:13.093854+00:00
-- url     : https://prove2.me/submissions/75774ead-d60b-4fa9-946a-d8cf718a5e14

import Mathlib

open Finset

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (w₀ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : w₀ ≤ 1) :
    let e : ℕ → ℝ := fun n => ∏ i ∈ range (n - 1), (1 - γ / (i + 1))
    -- a VW-tree is represented by the multiset of its leaves `(weight w_l, visitation count v_l)`;
    -- `I(T) = ∑_l e(v_l) w_l` and `|T| = ∑_l v_l`
    let I : Multiset (ℝ × ℕ) → ℝ := fun T => (T.map fun q => e q.2 * q.1).sum
    let size : Multiset (ℝ × ℕ) → ℕ := fun T => (T.map Prod.snd).sum
    -- one iteration: visit a leaf maximizing `e(v_l) w_l / v_l`, then optionally replace it by
    -- `k ≤ v_l` new leaves of visitation count 1 whose weights sum to at most `e(v_l) w_l`
    -- (with `v_l` the incremented count)
    let step : Multiset (ℝ × ℕ) → Multiset (ℝ × ℕ) → Prop := fun T T' =>
      ∃ w v R, T = (w, v) ::ₘ R ∧ (∀ q ∈ T, e q.2 * q.1 / q.2 ≤ e v * w / v) ∧
        (T' = (w, v + 1) ::ₘ R ∨
          ∃ ws : Multiset ℝ, (∀ x ∈ ws, 0 ≤ x) ∧ ws.sum ≤ e (v + 1) * w ∧
            Multiset.card ws ≤ v + 1 ∧ T' = R + ws.map fun x => (x, 1))
    ∀ T, Relation.ReflTransGen step {(w₀, 1)} T → I T ≤ e (size T) := by
  intro e I size step
  have hfac : ∀ i : ℕ, 0 < 1 - γ / ((i : ℝ) + 1) := by
    intro i
    have : γ / ((i : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
    linarith
  have hepos : ∀ n, 0 < e n := fun n => prod_pos fun i _ => hfac i
  have hesucc : ∀ n, 1 ≤ n → e (n + 1) = (1 - γ / n) * e n := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [e, show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, prod_range_succ]
    push_cast; ring
  have he1 : e 1 = 1 := by simp [e]
  have he0 : e 0 = 1 := by simp [e]
  have hanti : ∀ a b, a ≤ b → e b ≤ e a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; simp only [zero_add, he1]; rw [he0] at ih; linarith
      · rw [hesucc n hpos]
        have : 0 ≤ γ / n := by positivity
        have : γ / n ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hpos)]
          have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
          linarith
        have := hepos n
        nlinarith
  -- invariant: weights nonnegative, counts positive, `I(T) ≤ e(|T|)`
  let Inv : Multiset (ℝ × ℕ) → Prop := fun T => (∀ q ∈ T, 0 ≤ q.1 ∧ 1 ≤ q.2) ∧ I T ≤ e (size T)
  have hinit : Inv {(w₀, 1)} := by
    refine ⟨fun q hq => ?_, ?_⟩
    · rw [Multiset.mem_singleton] at hq; subst hq; exact ⟨hw₀, le_rfl⟩
    · simp only [I, size, Multiset.map_singleton, Multiset.sum_singleton, he1]; linarith
  -- the visit step
  have hvisit : ∀ w v R, Inv ((w, v) ::ₘ R) →
      (∀ q ∈ (w, v) ::ₘ R, e q.2 * q.1 / q.2 ≤ e v * w / v) → Inv ((w, v + 1) ::ₘ R) := by
    intro w v R ⟨hpos, hI⟩ hmax
    have hv : 1 ≤ v := (hpos (w, v) (Multiset.mem_cons_self _ _)).2
    have hw : 0 ≤ w := (hpos (w, v) (Multiset.mem_cons_self _ _)).1
    have hvR : (0 : ℝ) < v := by exact_mod_cast hv
    refine ⟨fun q hq => ?_, ?_⟩
    · rcases Multiset.mem_cons.1 hq with rfl | hq
      · exact ⟨hw, by omega⟩
      · exact hpos q (Multiset.mem_cons_of_mem hq)
    set M := e v * w / v with hM
    set N := size ((w, v) ::ₘ R) with hN
    have hsizeT : size ((w, v + 1) ::ₘ R) = N + 1 := by
      simp only [hN, size, Multiset.map_cons, Multiset.sum_cons]; ring
    have hNv : v ≤ N := by
      simp only [hN, size, Multiset.map_cons, Multiset.sum_cons]; omega
    have hN1 : 1 ≤ N := le_trans hv hNv
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
    have hIT : I ((w, v + 1) ::ₘ R) = I ((w, v) ::ₘ R) - γ * M := by
      simp only [I, Multiset.map_cons, Multiset.sum_cons]
      rw [hesucc v hv, hM]; field_simp; ring
    -- pigeonhole: `I(T) ≤ |T| · M`
    have hpig : I ((w, v) ::ₘ R) ≤ N * M := by
      have h1 : ∀ q ∈ (w, v) ::ₘ R, e q.2 * q.1 ≤ (q.2 : ℝ) * M := by
        intro q hq
        have hq1 : (0 : ℝ) < q.2 := by exact_mod_cast (hpos q hq).2
        have := hmax q hq
        rw [div_le_iff₀ hq1] at this
        linarith
      calc I ((w, v) ::ₘ R) ≤ (((w, v) ::ₘ R).map fun q => (q.2 : ℝ) * M).sum :=
            Multiset.sum_map_le_sum_map _ _ h1
        _ = N * M := by
            rw [Multiset.sum_map_mul_right, hN]; simp only [size]
            push_cast; rw [Multiset.map_map]; rfl
    rw [hIT, hsizeT, hesucc N hN1]
    have hγN : γ / N ≤ 1 := by
      rw [div_le_one hNR]; have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      linarith
    have hMge : I ((w, v) ::ₘ R) / N ≤ M := by rw [div_le_iff₀ hNR]; linarith
    have : γ * (I ((w, v) ::ₘ R) / N) ≤ γ * M := mul_le_mul_of_nonneg_left hMge hγ0.le
    have e3 : (1 - γ / N) * I ((w, v) ::ₘ R) = I ((w, v) ::ₘ R) - γ * (I ((w, v) ::ₘ R) / N) := by
      ring
    have : (1 - γ / N) * I ((w, v) ::ₘ R) ≤ (1 - γ / N) * e N :=
      mul_le_mul_of_nonneg_left hI (by linarith)
    linarith
  have hstep : ∀ T T', step T T' → Inv T → Inv T' := by
    intro T T' ⟨w, v, R, hT, hmax, hT'⟩ hinv
    subst hT
    have h1 := hvisit w v R hinv hmax
    rcases hT' with rfl | ⟨ws, hws0, hwsum, hcard, rfl⟩
    · exact h1
    obtain ⟨hpos1, hI1⟩ := h1
    refine ⟨fun q hq => ?_, ?_⟩
    · rcases Multiset.mem_add.1 hq with hq | hq
      · exact hpos1 q (Multiset.mem_cons_of_mem hq)
      · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hq
        exact ⟨hws0 x hx, le_rfl⟩
    have hIeq : I (R + ws.map fun x => (x, 1)) = I R + ws.sum := by
      simp only [I, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def, he1,
        one_mul, Multiset.map_id']
    have hI1' : I ((w, v + 1) ::ₘ R) = e (v + 1) * w + I R := by
      simp only [I, Multiset.map_cons, Multiset.sum_cons]
    have hs1 : size ((w, v + 1) ::ₘ R) = v + 1 + size R := by
      simp only [size, Multiset.map_cons, Multiset.sum_cons]
    have hs2 : size (R + ws.map fun x => (x, 1)) = size R + Multiset.card ws := by
      simp only [size, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def,
        Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]
    rw [hIeq, hs2]
    rw [hI1', hs1] at hI1
    have := hanti (size R + Multiset.card ws) (v + 1 + size R) (by omega)
    linarith
  intro T hT
  have : Inv T := by
    induction hT with
    | refl => exact hinit
    | tail _ hst ih => exact hstep _ _ hst ih
  exact this.2
