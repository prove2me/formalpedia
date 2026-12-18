-- Prove2me | solution 1 for DisjointSubsys.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:48:07.569489+00:00
-- url     : https://prove2.me/submissions/6f42474e-4eed-498e-ba57-0e911dd8db09

import Mathlib
import Definitions.hex_c6.hex_b0.Def_DisjointSubsys_States
import Definitions.hex_43.hex_7c.Def_DisjointSubsys_Brickwork
import Definitions.hex_c9.hex_ff.Def_DisjointSubsys_Subsystem
import Definitions.hex_d1.hex_c7.Def_DisjointSubsys_Diagrams
import Theorems.hex_43.hex_68.Thm_DisjointSubsys_eq_3_1
import Theorems.hex_86.hex_97.Thm_DisjointSubsys_lemma_3

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

namespace T1Aux

open DisjointSubsys Finset

lemma start_eq (m na nb : ℕ) (k : Fin (2 * m)) :
    intervalStart (equalLengths m na nb) k = k.val / 2 * (na + nb) + k.val % 2 * na := by
  unfold intervalStart equalLengths
  have h : ∀ K : ℕ, K ≤ 2 * m → ∑ j : Fin (2 * m), (if j.val < K then (if j.val % 2 = 0 then na else nb) else 0) =
      K / 2 * (na + nb) + K % 2 * na := by
    intro K
    induction K with
    | zero => intro _; simp
    | succ K ih =>
      intro hK
      have hsplit : ∀ j : Fin (2 * m), (if j.val < K + 1 then (if j.val % 2 = 0 then na else nb) else 0) =
          (if j.val < K then (if j.val % 2 = 0 then na else nb) else 0) +
            (if j.val = K then (if K % 2 = 0 then na else nb) else 0) := by
        intro j
        by_cases h1 : j.val < K
        · have : j.val ≠ K := by omega
          simp [h1, this, show j.val < K + 1 by omega]
        · by_cases h2 : j.val = K
          · simp [h1, h2]
          · have : ¬ j.val < K + 1 := by omega
            simp [h1, h2, this]
      rw [sum_congr rfl (fun j _ => hsplit j), sum_add_distrib, ih (by omega)]
      rw [sum_eq_single (⟨K, by omega⟩ : Fin (2 * m))]
      · simp only [if_true]
        rcases Nat.mod_two_eq_zero_or_one K with h | h
        · have h' : (K + 1) % 2 = 1 := by omega
          have h'' : (K + 1) / 2 = K / 2 := by omega
          rw [if_pos h, h', h'', h]; ring
        · have h' : (K + 1) % 2 = 0 := by omega
          have h'' : (K + 1) / 2 = K / 2 + 1 := by omega
          rw [if_neg (by omega), h', h'', h]; ring
      · intro j _ hj
        have : j.val ≠ K := fun h => hj (Fin.ext h)
        simp [this]
      · simp
  have := h k.val (by omega)
  rw [← this]
  apply sum_congr rfl
  intro j _
  by_cases hjk : j < k
  · rw [if_pos hjk, if_pos (Fin.lt_def.mp hjk)]
  · rw [if_neg hjk, if_neg (fun h' => hjk (Fin.lt_def.mpr h'))]

lemma mem_iff (m na nb : ℕ) (hna : 1 ≤ na) (o : ℕ) (ho : o < m * (na + nb)) :
    (∃ k : Fin (2 * m), k.val % 2 = 0 ∧ intervalStart (equalLengths m na nb) k ≤ o ∧
      o < intervalStart (equalLengths m na nb) k + equalLengths m na nb k) ↔ o % (na + nb) < na := by
  have hpos : 0 < na + nb := by omega
  have hdm := Nat.div_add_mod o (na + nb)
  constructor
  · rintro ⟨k, hk, h1, h2⟩
    rw [start_eq] at h1 h2
    have hl : equalLengths m na nb k = na := by simp [equalLengths, hk]
    rw [hl] at h2
    rw [hk, zero_mul, add_zero] at h1 h2
    -- `o = i (na+nb) + s` with `s < na`
    obtain ⟨s, hs⟩ : ∃ s, o = k.val / 2 * (na + nb) + s := ⟨o - k.val / 2 * (na + nb), by omega⟩
    have hs2 : s < na := by omega
    rw [hs, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    exact hs2
  · intro h
    have hi : o / (na + nb) < m := by
      rw [Nat.div_lt_iff_lt_mul hpos]; linarith
    refine ⟨⟨2 * (o / (na + nb)), by omega⟩, by simp, ?_, ?_⟩
    · rw [start_eq]
      simp only
      have e1 : 2 * (o / (na + nb)) / 2 = o / (na + nb) := by omega
      have e2 : 2 * (o / (na + nb)) % 2 = 0 := by omega
      rw [e1, e2, zero_mul, add_zero]
      have := Nat.div_mul_le_self o (na + nb)
      linarith
    · rw [start_eq]
      simp only
      have e1 : 2 * (o / (na + nb)) / 2 = o / (na + nb) := by omega
      have e2 : 2 * (o / (na + nb)) % 2 = 0 := by omega
      have hl : equalLengths m na nb ⟨2 * (o / (na + nb)), by omega⟩ = na := by
        simp [equalLengths]
      rw [e1, e2, zero_mul, add_zero, hl]
      have : o = o / (na + nb) * (na + nb) + o % (na + nb) := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod o (na + nb)).symm
      linarith

lemma card_mod_lt (m P na : ℕ) (hna : na ≤ P) :
    (univ.filter (fun o : Fin (m * P) => o.val % P < na)).card = m * na := by
  have hP : 0 < P ∨ P = 0 := by omega
  rcases hP with hP | hP
  · rw [← card_map finProdFinEquiv.symm.toEmbedding]
    have : (univ.filter (fun o : Fin (m * P) => o.val % P < na)).map finProdFinEquiv.symm.toEmbedding =
        (univ : Finset (Fin m)) ×ˢ (univ.filter (fun b : Fin P => b.val < na)) := by
      ext ⟨a, b⟩
      simp only [mem_map_equiv, Equiv.symm_symm, mem_filter, mem_univ, true_and, mem_product]
      rw [finProdFinEquiv_apply_val]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    rw [this, card_product, card_univ, Fintype.card_fin]
    congr 1
    have : (univ.filter (fun b : Fin P => b.val < na)) = (range na).attachFin (fun i hi => by
      simp at hi; omega) := by
      ext b; simp
    rw [this, card_attachFin, card_range]
  · subst hP
    have : na = 0 := by omega
    subst this
    simp

lemma sub_val {n : ℕ} (p r : Fin n) : (p - r).val = (p.val + n - r.val) % n := by
  rw [Fin.sub_def]
  simp only
  congr 1
  have := r.isLt
  omega

lemma card_eqSub (m na nb : ℕ) (hna : 1 ≤ na) (r : Fin (m * (na + nb))) :
    (equalSubsystem m na nb r).card = m * na := by
  classical
  haveI : NeZero (m * (na + nb)) := ⟨by have := r.isLt; omega⟩
  unfold equalSubsystem altSubsystem
  have hfilt : (univ.filter fun p : Fin (m * (na + nb)) => ∃ k : Fin (2 * m), k.val % 2 = 0 ∧
      intervalStart (equalLengths m na nb) k ≤ (p.val + m * (na + nb) - r.val) % (m * (na + nb)) ∧
      (p.val + m * (na + nb) - r.val) % (m * (na + nb)) <
        intervalStart (equalLengths m na nb) k + equalLengths m na nb k) =
      (univ.filter fun o : Fin (m * (na + nb)) => o.val % (na + nb) < na).map
        (Equiv.subRight r).symm.toEmbedding := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_symm, Equiv.subRight_apply]
    rw [sub_val]
    exact mem_iff m na nb hna _ (Nat.mod_lt _ (by have := r.isLt; omega))
  rw [hfilt, card_map, card_mod_lt m (na + nb) na (by omega)]

end T1Aux

namespace T1Aux

lemma final_bound (P D I x C3 δ ε M B : ℝ) (m : ℕ) (hδ : 0 < δ)
    (h31 : P ≤ (D * I - 1) / (4 * δ ^ 2)) (hDI : D * I ≤ (1 + x) ^ m + C3 * B * M)
    (hpow : (1 + x) ^ m ≤ 1 + 4 * δ ^ 2 * ε) :
    P ≤ ε + C3 * M / (4 * δ ^ 2) * B := by
  have h4 : 0 < 4 * δ ^ 2 := by positivity
  refine h31.trans ?_
  rw [div_le_iff₀ h4]
  have : (ε + C3 * M / (4 * δ ^ 2) * B) * (4 * δ ^ 2) = 4 * δ ^ 2 * ε + C3 * B * M := by
    field_simp
    try ring
  rw [this]
  linarith

lemma expand (Q x C3 B : ℝ) (m : ℕ) (hQ : 0 < Q) :
    Q * ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) / Q * x ^ k + C3 * x ^ k / Q * B) =
      (1 + x) ^ m + C3 * B * ∑ k ∈ Finset.range (m + 1), x ^ k := by
  rw [add_comm (1 : ℝ) x, add_pow, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  field_simp
  ring

end T1Aux

open T1Aux DisjointSubsys MeasureTheory Finset in
theorem solution : ∀ m : ℕ, 1 ≤ m → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q na nb : ℕ), 2 ≤ q → 1 ≤ na → na < nb → Even (m * (na + nb)) →
    ∀ (r : Fin (m * (na + nb))) (φ : Config q (m * (na + nb)) → ℂ), IsUnitVec φ →
    ∀ ε : ℝ, 0 < ε → ∀ t : ℕ, 1 ≤ t →
      max (((⌈(1 / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) *
              (((m * na : ℕ) : ℝ) / (2 * m) * Real.log q +
                1 / 2 * Real.log (1 / Real.log (1 + 4 * δ ^ 2 * ε)) +
                1 / 2 * Real.log m)⌉ : ℤ) : ℝ))
          (((⌈((m * na : ℕ) : ℝ) / (2 * m) * Real.log q /
              Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))⌉ : ℤ) : ℝ)) ≤ (t : ℝ) - 1 →
      (gateLaw q (m * (na + nb)) t
          {g | δ ≤ traceDistance (rhoA (equalSubsystem m na nb r) (brickwork g) φ)
                (maxMixed (equalSubsystem m na nb r → Fin q))}).toReal ≤
        ε + C * ((q : ℝ) ^ na / (q : ℝ) ^ nb) := by
  intro m hm δ hδ
  obtain ⟨C3, hC3, h3⟩ := lemma_3 m hm
  refine ⟨C3 * (m + 1) / (4 * δ ^ 2), by positivity, ?_⟩
  intro q na nb hq hna hnab heven r φ hφ ε hε t ht hthr
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hD : (Fintype.card (equalSubsystem m na nb r → Fin q) : ℝ) = (q : ℝ) ^ (m * na) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_eqSub m na nb hna r]
    push_cast; ring
  have h31 := (eq_3_1 q (m * (na + nb)) t hq heven (equalSubsystem m na nb r) φ hφ δ hδ).2
  rw [hD] at h31
  obtain ⟨hI, hid⟩ := h3 q na nb hq hna (by omega) (Or.inl hnab.le) heven r φ hφ t ht
  -- the variable `x = D_a α²`
  set a : ℝ := 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by
    rw [ha, div_lt_one (by positivity)]; nlinarith
  set x : ℝ := (Real.sqrt ((q : ℝ) ^ na) * alpha q t) ^ 2 with hx
  have hxk : ∀ k, (Real.sqrt ((q : ℝ) ^ na) * alpha q t) ^ (2 * k) = x ^ k := fun k => by
    rw [hx, pow_mul]
  have hxval : x = (q : ℝ) ^ na * a ^ (2 * (t - 1)) := by
    rw [hx, mul_pow, Real.sq_sqrt (by positivity)]
    unfold alpha
    rw [← pow_mul, mul_comm (t - 1) 2]
  have hx0 : 0 < x := by rw [hxval]; positivity
  set L := Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) with hL
  have hLa : L = -Real.log a := by
    rw [hL, ha, ← Real.log_inv, inv_div]
  have hLpos : 0 < L := by
    rw [hLa]; have := Real.log_neg ha0 ha1; linarith
  have hlogx : Real.log x = na * Real.log q - 2 * ((t : ℝ) - 1) * L := by
    rw [hxval, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, hLa]
    push_cast [Nat.cast_sub ht]
    ring
  have hmn : (((m * na : ℕ) : ℝ) / (2 * m)) = (na : ℝ) / 2 := by
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    push_cast; field_simp
  rw [hmn] at hthr
  have hT1 := (le_max_left _ _).trans hthr
  have hT2 := (le_max_right _ _).trans hthr
  have hT1' := (Int.le_ceil _).trans (show _ ≤ (t : ℝ) - 1 from by exact_mod_cast hT1)
  have hT2' := (Int.le_ceil _).trans (show _ ≤ (t : ℝ) - 1 from by exact_mod_cast hT2)
  set ℓε := Real.log (1 + 4 * δ ^ 2 * ε) with hℓ
  have hℓpos : 0 < ℓε := Real.log_pos (by nlinarith [sq_pos_of_pos hδ])
  have hx1 : x ≤ 1 := by
    have : Real.log x ≤ 0 := by
      rw [hlogx]
      rw [div_le_iff₀ hLpos] at hT2'
      nlinarith
    exact (Real.log_nonpos_iff hx0.le).mp this
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hxε : x ≤ ℓε / m := by
    have h1 : (na : ℝ) / 2 * Real.log q + 1 / 2 * Real.log (1 / ℓε) + 1 / 2 * Real.log m ≤ ((t : ℝ) - 1) * L := by
      have := hT1'
      rw [one_div_mul_eq_div, div_le_iff₀ hLpos] at this
      linarith
    have h2 : Real.log x ≤ Real.log (ℓε / m) := by
      rw [hlogx, Real.log_div hℓpos.ne' hm0.ne']
      have h3 : Real.log (1 / ℓε) = -Real.log ℓε := by rw [one_div, Real.log_inv]
      rw [h3] at h1
      linarith
    exact (Real.log_le_log_iff hx0 (by positivity)).mp h2
  have hpow : (1 + x) ^ m ≤ 1 + 4 * δ ^ 2 * ε := by
    calc (1 + x) ^ m ≤ Real.exp x ^ m := by
          apply pow_le_pow_left₀ (by linarith); linarith [Real.add_one_le_exp x]
      _ = Real.exp (m * x) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ℓε := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_left hxε hm0.le
          rwa [mul_div_cancel₀ _ hm0.ne'] at this
      _ = 1 + 4 * δ ^ 2 * ε := by
          rw [hℓ, Real.exp_log (by nlinarith [sq_pos_of_pos hδ])]
  have hsumx : ∑ k ∈ range (m + 1), x ^ k ≤ (m + 1 : ℝ) := by
    calc ∑ k ∈ range (m + 1), x ^ k ≤ ∑ _k ∈ range (m + 1), (1 : ℝ) :=
          sum_le_sum (fun k _ => pow_le_one₀ hx0.le hx1)
      _ = (m + 1 : ℝ) := by simp
  have hqm : (0 : ℝ) < (q : ℝ) ^ (m * na) := by positivity
  have hI' : (∫ g, purity (rhoA (equalSubsystem m na nb r) (brickwork g) φ) ∂gateLaw q (m * (na + nb)) t) ≤
      ∑ k ∈ range (m + 1), ((m.choose k : ℝ) / (q : ℝ) ^ (m * na) * x ^ k +
        C3 * x ^ k / (q : ℝ) ^ (m * na) * ((q : ℝ) ^ na / (q : ℝ) ^ nb)) := by
    refine hI.trans (le_of_eq (sum_congr rfl (fun k hk => ?_)))
    rw [hid k hk, hxk k]
  have hexp := expand ((q : ℝ) ^ (m * na)) x C3 ((q : ℝ) ^ na / (q : ℝ) ^ nb) m hqm
  have hDI : (q : ℝ) ^ (m * na) *
      (∫ g, purity (rhoA (equalSubsystem m na nb r) (brickwork g) φ) ∂gateLaw q (m * (na + nb)) t) ≤
      (1 + x) ^ m + C3 * ((q : ℝ) ^ na / (q : ℝ) ^ nb) * (m + 1) := by
    refine (mul_le_mul_of_nonneg_left hI' hqm.le).trans ?_
    rw [hexp]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsumx (by positivity))
  exact final_bound _ _ _ x C3 δ ε (m + 1) ((q : ℝ) ^ na / (q : ℝ) ^ nb) m hδ h31 hDI hpow
