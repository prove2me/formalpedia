-- Prove2me | solution 1 for PaceSSSP517.Certified.potential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:51:55.177739+00:00
-- url     : https://prove2.me/submissions/2153d366-f77c-4e67-b28c-b12f5aa954be

import Theorems.hex_cb.hex_6c.Thm_PaceSSSP517_Certified_advance_spec
import Theorems.hex_14.hex_56.Thm_PaceSSSP517_Certified_traj_structure2
set_option autoImplicit false
open scoped ENNReal NNReal
namespace PaceSSSP517.Certified
theorem pot_roundAt_append {n : ℕ} (ts : List (Round n)) (t : Round n) (j : ℕ)
    (h1 : 1 ≤ j) (hj : j ≤ ts.length) : roundAt (ts ++ [t]) j = roundAt ts j := by
  unfold roundAt
  rw [List.getD_append _ _ _ _ (by omega)]
theorem pot_roundAt_last {n : ℕ} (ts : List (Round n)) (t : Round n) :
    roundAt (ts ++ [t]) (ts.length + 1) = t := by
  unfold roundAt
  simp
theorem pot_list_prod {n : ℕ} (ts : List (Round n)) (f : Round n → ℝ) :
    (ts.map f).prod = ∏ j ∈ Finset.Icc 1 ts.length, f (roundAt ts j) := by
  induction ts using List.reverseRecOn with
  | nil => simp
  | append_singleton ts t ih =>
    rw [List.map_append, List.prod_append, List.length_append, List.length_singleton,
      Finset.prod_Icc_succ_top (by omega), pot_roundAt_last, ih]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [pot_roundAt_append _ _ _ hj.1 hj.2]
theorem pot_qat_append {n : ℕ} (G : WeightedGraph n) (ts : List (Round n)) (t : Round n) (j : ℕ)
    (hj : j ≤ ts.length + 1) (e : Edge n) : qat G (ts ++ [t]) j e = qat G ts j e := by
  unfold qat
  rw [List.take_append_of_le_length (by omega)]
theorem pot_Qat_append {n : ℕ} (G : WeightedGraph n) (ts : List (Round n)) (t : Round n) (j : ℕ)
    (hj : j ≤ ts.length + 1) : Qat G (ts ++ [t]) j = Qat G ts j := by
  unfold Qat
  rw [List.take_append_of_le_length (by omega)]
theorem pot_rhoAt_append {n : ℕ} (G : WeightedGraph n) (ts : List (Round n)) (t : Round n) (j : ℕ)
    (h1 : 1 ≤ j) (hj : j ≤ ts.length) : rhoAt G (ts ++ [t]) j = rhoAt G ts j := by
  unfold rhoAt
  rw [pot_roundAt_append _ _ _ h1 hj, pot_Qat_append _ _ _ _ (by omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [pot_qat_append _ _ _ _ (by omega)]
def pot_PJ (n k : ℕ) (ε : ℝ) {m : ℕ} (t : Round m) (ρ : ℝ) (j : ℕ) : Prop :=
  0 ≤ ρ ∧ (t.bulk = true → t.c = 0) ∧ (t.bulk = false → 1 + root n k ≤ t.mu) ∧
  1 + t.c ≤ (1 + 1 / (j : ℝ)) * Real.exp (ε / (10 * k)) * Real.exp (root n k * ρ) ∧
  (t.bulk = false → ρ ≤ 2 * theta n k ε → t.c ≤ max (1 / (j : ℝ)) (ε / (5 * k)))
theorem pot_root_pos (n k : ℕ) (ε : ℝ) (hp : Parameters n k ε) : 0 < root n k := by
  obtain ⟨hk, he, he1, hl, h12⟩ := hp
  have hn : (0 : ℝ) < n := by
    by_contra h
    push Not at h
    have : ε * (n : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le h
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  unfold root
  exact Real.rpow_pos_of_pos hn _
theorem pot_new_round (n k : ℕ) (ε : ℝ) (hp : Parameters n k ε) {m : ℕ} (t : Round m)
    (ρ : ℝ) (j : ℕ) (hj : 1 ≤ j) (hρ : 0 ≤ ρ)
    (hmu : t.mu = (if t.bulk then 1 else multiplier n k j ε ρ))
    (hc : t.c = (if t.bulk then 0 else (t.mu - 1) * ρ)) : pot_PJ n k ε t ρ j := by
  have hr := pot_root_pos n k ε hp
  obtain ⟨hk, he, he1, hl, h12⟩ := hp
  have hkpos : (0 : ℝ) < k := by have : (2 : ℝ) ≤ k := by exact_mod_cast hk
                                 linarith
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hj1 : 0 < 1 / (j : ℝ) := by positivity
  have hE1 : 0 ≤ ε / (10 * k) := by positivity
  have hE2 : 0 < ε / (5 * k) := by positivity
  have hexp1 : 1 ≤ Real.exp (ε / (10 * k)) := Real.one_le_exp hE1
  have hexp2 : 1 ≤ Real.exp (root n k * ρ) := Real.one_le_exp (by positivity)
  have hRHS1 : 1 ≤ (1 + 1 / (j : ℝ)) * Real.exp (ε / (10 * k)) * Real.exp (root n k * ρ) := by
    have h1 : 1 ≤ 1 + 1 / (j : ℝ) := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  refine ⟨hρ, ?_, ?_, ?_, ?_⟩
  · intro hb; rw [hc, if_pos hb]
  · intro hb; rw [hmu, if_neg (by simp [hb])]; unfold multiplier; exact le_max_right _ _
  · by_cases hb : t.bulk = true
    · rw [hc, if_pos hb]; linarith
    · rw [hc, if_neg hb]
      rcases hρ.lt_or_eq with hρp | hρ0
      · rw [hmu, if_neg hb]
        unfold multiplier
        set M := max (1 / (j : ℝ)) (ε / (10 * k))
        have hM : (max (1 + M / ρ) (1 + root n k) - 1) * ρ = max M (root n k * ρ) := by
          rw [← max_sub_sub_right]
          simp only [add_sub_cancel_left]
          rw [max_mul_of_nonneg _ _ hρp.le, div_mul_cancel₀ _ hρp.ne']
        rw [hM]
        have hM0 : 0 ≤ M := le_trans hj1.le (le_max_left _ _)
        have hMle : M ≤ 1 / (j : ℝ) + ε / (10 * k) := max_le (by linarith) (by linarith)
        have hrρ : 0 ≤ root n k * ρ := by positivity
        calc 1 + max M (root n k * ρ) ≤ 1 + M + root n k * ρ := by
                have := max_le_add_of_nonneg hM0 hrρ; linarith
          _ ≤ (1 + 1 / (j : ℝ)) * (1 + ε / (10 * k)) * (1 + root n k * ρ) := by
                nlinarith [mul_nonneg hj1.le hE1, mul_nonneg (mul_nonneg hj1.le hE1) hrρ,
                  mul_nonneg hj1.le hrρ, mul_nonneg hE1 hrρ]
          _ ≤ _ := by
                gcongr
                · linarith [Real.add_one_le_exp (ε / (10 * k))]
                · linarith [Real.add_one_le_exp (root n k * ρ)]
      · subst hρ0; simpa using hRHS1
  · intro hb hρθ
    rw [hc, if_neg (by simp [hb])]
    rcases hρ.lt_or_eq with hρp | hρ0
    · rw [hmu, if_neg (by simp [hb])]
      unfold multiplier
      set M := max (1 / (j : ℝ)) (ε / (10 * k))
      have hM : (max (1 + M / ρ) (1 + root n k) - 1) * ρ = max M (root n k * ρ) := by
        rw [← max_sub_sub_right]
        simp only [add_sub_cancel_left]
        rw [max_mul_of_nonneg _ _ hρp.le, div_mul_cancel₀ _ hρp.ne']
      rw [hM]
      apply max_le
      · apply max_le (le_max_left _ _)
        refine le_trans ?_ (le_max_right _ _)
        apply div_le_div_of_nonneg_left he.le (by positivity); linarith
      · refine le_trans ?_ (le_max_right _ _)
        have h2 : root n k * (2 * theta n k ε) = ε / (5 * k) := by
          unfold theta; field_simp; ring
        calc root n k * ρ ≤ root n k * (2 * theta n k ε) := by gcongr
          _ = _ := h2
    · rw [← hρ0]; simp only [mul_zero]; exact le_trans hj1.le (le_max_left _ _)
theorem pot_harmonic_prod (L : ℕ) : ∏ j ∈ Finset.Icc 1 L, (1 + 1 / (j : ℝ)) = L + 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    push_cast
    field_simp
theorem pot_prod_bound (L : ℕ) (c x : ℕ → ℝ) (A : ℝ)
    (hc0 : ∀ j ∈ Finset.Icc 1 L, 0 ≤ 1 + c j)
    (hb : ∀ j ∈ Finset.Icc 1 L, 1 + c j ≤ (1 + 1 / (j : ℝ)) * Real.exp A * Real.exp (x j)) :
    ∏ j ∈ Finset.Icc 1 L, (1 + c j) ≤
      ((L : ℝ) + 1) * Real.exp (L * A) * Real.exp (∑ j ∈ Finset.Icc 1 L, x j) := by
  calc ∏ j ∈ Finset.Icc 1 L, (1 + c j)
      ≤ ∏ j ∈ Finset.Icc 1 L, ((1 + 1 / (j : ℝ)) * Real.exp A * Real.exp (x j)) :=
        Finset.prod_le_prod hc0 hb
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, pot_harmonic_prod,
          Finset.prod_const, Nat.card_Icc, Real.exp_sum, Nat.add_sub_cancel, ← Real.exp_nat_mul]
theorem pot_core {n : ℕ} (k : ℕ) (ε : ℝ) (G : WeightedGraph n) (H : Finset (Edge n))
    (s₀ : Fin n) (hp : Parameters n k ε) (Fs : List (Finset (Edge n))) :
    (trajectory G H s₀ k ε Fs).Q =
        G.edges.card * ((trajectory G H s₀ k ε Fs).rounds.map (fun t => 1 + t.c)).prod ∧
    ∀ j ∈ Finset.Icc 1 (trajectory G H s₀ k ε Fs).rounds.length,
      pot_PJ n k ε (roundAt (trajectory G H s₀ k ε Fs).rounds j)
        (rhoAt G (trajectory G H s₀ k ε Fs).rounds j) j := by
  induction Fs using List.reverseRecOn with
  | nil => simp [trajectory, initial]
  | append_singleton Fs F ih =>
    obtain ⟨ihQ, ihJ⟩ := ih
    have htr : trajectory G H s₀ k ε (Fs ++ [F]) =
        advance G H s₀ k ε (trajectory G H s₀ k ε Fs) F := by
      unfold trajectory; rw [List.foldl_append]; rfl
    have TS := traj_structure2 G H s₀ k ε Fs
    dsimp only at TS
    obtain ⟨-, -, -, -, -, -, -, -, hw1, hmc, -⟩ := TS
    generalize trajectory G H s₀ k ε Fs = a at ihQ ihJ hw1 hmc htr
    have AS := advance_spec G H s₀ k ε a F
    dsimp only at AS
    obtain ⟨t, hb, -, hd, -, -, -, hmu, hc, -⟩ := AS
    rw [htr, hb]
    dsimp only
    have hQnn : 0 ≤ a.Q := by
      rw [ihQ]
      apply mul_nonneg (Nat.cast_nonneg _)
      apply List.prod_nonneg
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      linarith [(hmc u hu).2]
    refine ⟨?_, ?_⟩
    · rw [ihQ, List.map_append, List.prod_append]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      ring
    · intro j hj
      rw [List.length_append, List.length_singleton, Finset.mem_Icc] at hj
      by_cases hjL : j ≤ a.rounds.length
      · rw [pot_roundAt_append _ _ _ hj.1 hjL, pot_rhoAt_append _ _ _ _ hj.1 hjL]
        exact ihJ j (Finset.mem_Icc.2 ⟨hj.1, hjL⟩)
      · have hjeq : j = a.rounds.length + 1 := by omega
        subst hjeq
        have hrho : rhoAt G (a.rounds ++ [t]) (a.rounds.length + 1) =
            violatingWeight G a (localProfile G (roundGraph G H a F) s₀) / a.Q := by
          unfold rhoAt
          rw [pot_roundAt_last, hd]
          have hq : ∀ e, qat G (a.rounds ++ [t]) (a.rounds.length + 1) e = edgeWeight G a e := by
            intro e; unfold qat edgeWeight; simp
          have hQ : Qat G (a.rounds ++ [t]) (a.rounds.length + 1) = a.Q := by
            unfold Qat; rw [ihQ]; simp
          rw [hQ]
          unfold violatingWeight
          simp only [hq]
        rw [pot_roundAt_last, hrho]
        apply pot_new_round n k ε hp t _ _ (by omega)
        · apply div_nonneg _ hQnn
          unfold violatingWeight
          apply Finset.sum_nonneg
          intro e _; linarith [hw1 e]
        · exact hmu
        · exact hc
end PaceSSSP517.Certified
open PaceSSSP517.Certified in
theorem solution
    (n k : ℕ) (ε : ℝ) (G : WeightedGraph n) (H : Finset (Edge n))
    (s₀ : Fin n)
    (hparams : Parameters n k ε) (hG : Connected G.edges)
    (hH : IsSpanner G H (2 * (k : ℝ) - 1 + ε))
    (a : State n) (ha : PreHistory G H s₀ k ε a) :
    let ts := a.rounds
    let r := ts.length + 1
    a.Q = ∑ e ∈ G.edges, edgeWeight G a e ∧
    a.Q = G.edges.card * ∏ j ∈ (past (r - 1)).filter (fun j => (roundAt ts j).bulk = false),
      (1 + (roundAt ts j).c) ∧
    a.Q ≤ G.edges.card * (r : ℝ) * Real.exp (ε * (r - 1) / (10 * k)) *
      Real.exp (root n k * ∑ j ∈ past (r - 1), rhoAt G ts j) ∧
    (∀ j ∈ past (r - 1), (roundAt ts j).bulk = false →
      1 + root n k ≤ (roundAt ts j).mu) ∧
    ((∀ j ∈ past (r - 1), (roundAt ts j).bulk = false → rhoAt G ts j ≤ 2 * theta n k ε) →
      (∀ j ∈ past (r - 1), (roundAt ts j).bulk = false →
        (roundAt ts j).c ≤ max (1 / (j : ℝ)) (ε / (5 * k))) ∧
      a.Q ≤ G.edges.card * (r : ℝ) * Real.exp (ε * (r - 1) / (5 * k))) := by
  obtain ⟨Fs, -, rfl, -⟩ := ha
  obtain ⟨hQ, hJ⟩ := pot_core k ε G H s₀ hparams Fs
  have TS := traj_structure2 G H s₀ k ε Fs
  dsimp only at TS
  obtain ⟨-, -, -, -, -, -, -, -, -, hmc, hsum⟩ := TS
  generalize trajectory G H s₀ k ε Fs = a at hQ hJ hmc hsum
  intro ts r
  have hpast : past (r - 1) = Finset.Icc 1 a.rounds.length := by
    simp [past, r, ts]
  have hrc : (r : ℝ) = (a.rounds.length : ℝ) + 1 := by simp [r, ts]
  rw [hpast, hrc]
  rw [pot_list_prod] at hQ
  have hc0 : ∀ j ∈ Finset.Icc 1 a.rounds.length, 0 ≤ 1 + (roundAt a.rounds j).c := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hmem : roundAt a.rounds j ∈ a.rounds := by
      unfold roundAt
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    linarith [(hmc _ hmem).2]
  have hpos : (0 : ℝ) < k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hparams.1
    linarith
  have he := hparams.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases hne : G.edges.Nonempty
    · exact (hsum hne).2
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hQ, hne]; simp
  · rw [hQ, Finset.prod_filter]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    by_cases hb : (roundAt a.rounds j).bulk = false
    · rw [if_pos hb]
    · rw [if_neg hb]
      have hbt : (roundAt a.rounds j).bulk = true := by simpa using hb
      rw [(hJ j hj).2.1 hbt]; ring
  · have := pot_prod_bound a.rounds.length (fun j => (roundAt a.rounds j).c)
      (fun j => root n k * rhoAt G a.rounds j) (ε / (10 * k)) hc0
      (fun j hj => (hJ j hj).2.2.2.1)
    rw [← Finset.mul_sum] at this
    rw [show ε * ((a.rounds.length : ℝ) + 1 - 1) / (10 * k) =
      (a.rounds.length : ℝ) * (ε / (10 * k)) by ring, hQ]
    calc _ ≤ (G.edges.card : ℝ) * (((a.rounds.length : ℝ) + 1) *
          Real.exp (↑a.rounds.length * (ε / (10 * ↑k))) *
          Real.exp (root n k * ∑ i ∈ Finset.Icc 1 a.rounds.length, rhoAt G a.rounds i)) :=
          mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      _ = _ := by ring
  · intro j hj hb
    exact (hJ j hj).2.2.1 hb
  · intro hθ
    have hcb : ∀ j ∈ Finset.Icc 1 a.rounds.length, (roundAt a.rounds j).bulk = false →
        (roundAt a.rounds j).c ≤ max (1 / (j : ℝ)) (ε / (5 * k)) :=
      fun j hj hb => (hJ j hj).2.2.2.2 hb (hθ j hj hb)
    refine ⟨hcb, ?_⟩
    have := pot_prod_bound a.rounds.length (fun j => (roundAt a.rounds j).c)
      (fun _ => 0) (ε / (5 * k)) hc0 (by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hjp : (0 : ℝ) < j := by exact_mod_cast hj.1
        have hA : 0 ≤ ε / (5 * k) := by positivity
        have hexp : 1 + ε / (5 * k) ≤ Real.exp (ε / (5 * k)) := by
          linarith [Real.add_one_le_exp (ε / (5 * k))]
        have h1j : 0 ≤ 1 / (j : ℝ) := by positivity
        simp only [Real.exp_zero, mul_one]
        calc 1 + (roundAt a.rounds j).c ≤ (1 + 1 / (j : ℝ)) * (1 + ε / (5 * k)) := by
              by_cases hb : (roundAt a.rounds j).bulk = false
              · have := hcb j (Finset.mem_Icc.2 hj) hb
                have hm : max (1 / (j : ℝ)) (ε / (5 * k)) ≤ 1 / (j : ℝ) + ε / (5 * k) :=
                  max_le (by linarith) (by linarith)
                nlinarith [mul_nonneg h1j hA]
              · have hbt : (roundAt a.rounds j).bulk = true := by simpa using hb
                rw [(hJ j (Finset.mem_Icc.2 hj)).2.1 hbt]
                nlinarith [mul_nonneg h1j hA]
          _ ≤ _ := by gcongr)
    simp only [Finset.sum_const_zero, Real.exp_zero, mul_one] at this
    rw [show ε * ((a.rounds.length : ℝ) + 1 - 1) / (5 * k) =
      (a.rounds.length : ℝ) * (ε / (5 * k)) by ring, hQ]
    calc _ ≤ (G.edges.card : ℝ) * (((a.rounds.length : ℝ) + 1) *
          Real.exp (↑a.rounds.length * (ε / (5 * ↑k)))) :=
          mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      _ = _ := by ring
