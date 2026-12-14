-- Prove2me | solution 1 for VRPTWColGen92.Bound.no_overcovering_of_strict_triangle
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T19:38:24.309865+00:00
-- url     : https://prove2.me/submissions/9de55bc5-825e-49ee-b630-f2c3af03736e

import Mathlib
import Definitions.hex_42.hex_fb.Def_VRPTWColGen92_Bound_Network
import Definitions.hex_f9.hex_87.Def_VRPTWColGen92_Bound_CoveringLP
set_option autoImplicit false
namespace VRPTWColGen92.Bound
section Aux
variable {n : ℕ}

lemma nodes_length (p : List (Fin (n+1))) : (nodes p).length = p.length + 2 := by
  simp [nodes]

def Lg (p : List (Fin (n+1))) (k : ℕ) : Fin (n+1) := (nodes p).getD k 0

lemma nodes_getElem (p : List (Fin (n+1))) (k : ℕ) (hk : k < (nodes p).length) :
    (nodes p)[k] = Lg p k := by
  simp only [Lg]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

lemma zipsum (f : Fin (n+1) → Fin (n+1) → ℝ) : ∀ (l : List (Fin (n+1))) (a : Fin (n+1)),
    (((a :: l).zip (a :: l).tail).map (fun e => f e.1 e.2)).sum
      = ∑ k ∈ Finset.range l.length, f ((a :: l).getD k 0) ((a :: l).getD (k+1) 0) := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons b l ih =>
    intro a
    rw [List.length_cons, Finset.sum_range_succ']
    have h1 := ih b
    simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons] at h1 ⊢
    rw [h1]
    simp only [List.getD_cons_succ, List.getD_cons_zero, zero_add]
    rw [add_comm]

lemma arcSum_eq (f : Fin (n+1) → Fin (n+1) → ℝ) (p : List (Fin (n+1))) :
    arcSum f p = ∑ k ∈ Finset.range (p.length + 1), f (Lg p k) (Lg p (k+1)) := by
  have h := zipsum f (p ++ [0]) 0
  have e : nodes p = 0 :: (p ++ [0]) := rfl
  unfold arcSum Lg
  rw [e, h]
  simp

lemma nodes_inj (p : List (Fin (n+1))) (hnd : p.Nodup) (h0 : (0 : Fin (n+1)) ∉ p)
    (a b : ℕ) (hab : a < b) (hb : b < p.length + 2) (h : Lg p a = Lg p b) :
    a = 0 ∧ b = p.length + 1 := by
  have hnd' : (0 :: p).Nodup := List.nodup_cons.mpr ⟨h0, hnd⟩
  have e : nodes p = (0 :: p) ++ [0] := rfl
  have hLg : ∀ k (hk : k < p.length + 1), Lg p k = (0 :: p)[k] := by
    intro k hk
    have : k < (nodes p).length := by rw [nodes_length]; omega
    unfold Lg
    rw [List.getD_eq_getElem _ _ this]
    simp only [e]
    rw [List.getElem_append_left (by simpa using hk)]
  have hlast : Lg p (p.length + 1) = 0 := by
    have : p.length + 1 < (nodes p).length := by rw [nodes_length]; omega
    unfold Lg
    rw [List.getD_eq_getElem _ _ this]
    simp only [e]
    rw [List.getElem_append_right (by simp)]
    simp
  by_cases hb' : b < p.length + 1
  · exfalso
    rw [hLg a (by omega), hLg b hb'] at h
    have := (hnd'.getElem_inj_iff).mp h
    omega
  · have hb2 : b = p.length + 1 := by omega
    refine ⟨?_, hb2⟩
    rw [hb2, hlast, hLg a (by omega)] at h
    have h' : (0 :: p)[a]'(by simp; omega) = (0 :: p)[0]'(by simp) := h
    exact (hnd'.getElem_inj_iff).mp h'


lemma Lg_ne_succ (p : List (Fin (n+1))) (hnd : p.Nodup) (h0 : (0 : Fin (n+1)) ∉ p) (hne : p ≠ [])
    (k : ℕ) (hk : k < p.length + 1) : Lg p k ≠ Lg p (k+1) := by
  intro h
  have := nodes_inj p hnd h0 k (k+1) (by omega) (by omega) h
  apply hne
  apply List.eq_nil_of_length_eq_zero
  omega

lemma cost_pos (I : Instance n) (hcpos : ∀ i j : Fin (n + 1), i ≠ j → 0 < I.c i j)
    (p : List (Fin (n+1))) (hp : IsRoute I p) : 0 < cost I p := by
  obtain ⟨⟨hne, h0, -⟩, hnd⟩ := hp
  unfold cost
  rw [arcSum_eq]
  refine Finset.sum_pos (fun k hk => ?_) ⟨0, by simp⟩
  exact hcpos _ _ (Lg_ne_succ p hnd h0 hne k (Finset.mem_range.mp hk))

lemma arcsOK_iff (I : Instance n) (p : List (Fin (n+1))) :
    ArcsOK I p ↔ ∀ k, k + 1 < p.length + 2 → I.arc (Lg p k) (Lg p (k+1)) := by
  unfold ArcsOK
  constructor
  · intro h k hk
    have := h k (by rw [nodes_length]; exact hk)
    rwa [nodes_getElem p k (by rw [nodes_length]; omega),
      nodes_getElem p (k+1) (by rw [nodes_length]; omega)] at this
  · intro h k hk
    rw [nodes_getElem p k (by omega), nodes_getElem p (k+1) hk]
    exact h k (by rw [nodes_length] at hk; exact hk)

lemma sched_iff (I : Instance n) (p : List (Fin (n+1))) :
    Schedulable I p ↔ ∃ T : ℕ → ℝ, T 0 = 0 ∧
      (∀ k, k + 1 < p.length + 2 → T k + I.t (Lg p k) (Lg p (k+1)) ≤ T (k+1)) ∧
      (∀ k, k < p.length + 2 → I.a (Lg p k) ≤ T k ∧ T k ≤ I.b (Lg p k)) := by
  unfold Schedulable
  constructor
  · rintro ⟨T, h0, h1, h2⟩
    refine ⟨T, h0, fun k hk => ?_, fun k hk => ?_⟩
    · have := h1 k (by rw [nodes_length]; exact hk)
      rwa [nodes_getElem p k (by rw [nodes_length]; omega),
        nodes_getElem p (k+1) (by rw [nodes_length]; omega)] at this
    · have := h2 k (by rw [nodes_length]; exact hk)
      rwa [nodes_getElem p k (by rw [nodes_length]; omega)] at this
  · rintro ⟨T, h0, h1, h2⟩
    refine ⟨T, h0, fun k hk => ?_, fun k hk => ?_⟩
    · rw [nodes_getElem p k (by omega), nodes_getElem p (k+1) hk]
      exact h1 k (by rw [nodes_length] at hk; exact hk)
    · rw [nodes_getElem p k hk]
      exact h2 k (by rw [nodes_length] at hk; exact hk)

lemma Lg_erase (p : List (Fin (n+1))) (r : ℕ) (hr : r < p.length) (k : ℕ) :
    Lg (p.eraseIdx r) k = Lg p (if k < r + 1 then k else k + 1) := by
  have e : nodes (p.eraseIdx r) = (nodes p).eraseIdx (r+1) := by
    simp only [nodes, List.cons_append]
    rw [List.eraseIdx_cons_succ, List.eraseIdx_append_of_lt_length hr]
  unfold Lg
  rw [e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
  split_ifs <;> rfl


lemma split2 (F : ℕ → ℝ) (r s : ℕ) :
    ∑ k ∈ Finset.range (r + (s + 2)), F k
      = ∑ k ∈ Finset.range r, F k + (∑ x ∈ Finset.range s, F (r + (x + 2)) + F (r + 1) + F r) := by
  rw [Finset.sum_range_add, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.add_zero, Nat.zero_add]

lemma split1 (F : ℕ → ℝ) (r s : ℕ) :
    ∑ k ∈ Finset.range (r + (s + 1)), F k
      = ∑ k ∈ Finset.range r, F k + (∑ x ∈ Finset.range s, F (r + (x + 1)) + F r) := by
  rw [Finset.sum_range_add, Finset.sum_range_succ']
  simp only [Nat.add_zero]

lemma route_erase (I : Instance n)
    (htri : ∀ i j k : Fin (n + 1), i ≠ j → j ≠ k → i ≠ k → I.c i k < I.c i j + I.c j k)
    (harc : ∀ i j : Fin (n + 1), i ≠ j → I.arc i j)
    (httri : ∀ i j k : Fin (n + 1), i ≠ j → j ≠ k → i ≠ k → I.t i k ≤ I.t i j + I.t j k)
    (hq : ∀ i : Fin (n + 1), 0 ≤ I.q i)
    (p : List (Fin (n+1))) (hp : IsRoute I p) (r : ℕ) (hr : r < p.length) (h1 : p.length ≠ 1) :
    IsRoute I (p.eraseIdx r) ∧ cost I (p.eraseIdx r) < cost I p := by
  obtain ⟨⟨hne, h0, hA, hS, hL⟩, hnd⟩ := hp
  have hlen : (p.eraseIdx r).length = p.length - 1 := List.length_eraseIdx_of_lt hr
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  have hsub : List.Sublist (p.eraseIdx r) p := List.eraseIdx_sublist _ _
  have hnd' : (p.eraseIdx r).Nodup := hnd.sublist hsub
  have h0' : (0 : Fin (n+1)) ∉ p.eraseIdx r := fun h => h0 (hsub.subset h)
  have hne' : p.eraseIdx r ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  -- distinctness at the junction
  have d1 : Lg p r ≠ Lg p (r+1) := Lg_ne_succ p hnd h0 hne r (by omega)
  have d2 : Lg p (r+1) ≠ Lg p (r+2) := Lg_ne_succ p hnd h0 hne (r+1) (by omega)
  have d3 : Lg p r ≠ Lg p (r+2) := by
    intro h
    have := nodes_inj p hnd h0 r (r+2) (by omega) (by omega) h
    omega
  have hσ : ∀ k, Lg (p.eraseIdx r) k = Lg p (if k < r + 1 then k else k + 1) := Lg_erase p r hr
  refine ⟨⟨⟨hne', h0', ?_, ?_, ?_⟩, hnd'⟩, ?_⟩
  · rw [arcsOK_iff]
    intro k hk
    exact harc _ _ (Lg_ne_succ _ hnd' h0' hne' k (by omega))
  · rw [sched_iff]
    obtain ⟨T, hT0, hT1, hT2⟩ := (sched_iff I p).mp hS
    refine ⟨fun k => T (if k < r + 1 then k else k + 1), ?_, ?_, ?_⟩
    · simpa using hT0
    · intro k hk
      rw [hlen] at hk
      rw [hσ k, hσ (k+1)]
      by_cases hkr : k < r
      · simp only [if_pos (show k < r + 1 by omega), if_pos (show k + 1 < r + 1 by omega)]
        exact hT1 k (by omega)
      · by_cases hkr2 : k = r
        · subst hkr2
          simp only [if_pos (show k < k + 1 by omega), if_neg (show ¬ (k + 1 < k + 1) by omega)]
          have a1 := hT1 k (by omega)
          have a2 := hT1 (k+1) (by omega)
          have a3 := httri (Lg p k) (Lg p (k+1)) (Lg p (k+1+1)) d1 d2 d3
          have e : k + 1 + 1 = k + 2 := rfl
          rw [e] at a2 a3 ⊢
          linarith
        · simp only [if_neg (show ¬ (k < r + 1) by omega), if_neg (show ¬ (k + 1 < r + 1) by omega)]
          have := hT1 (k+1) (by omega)
          exact this
    · intro k hk
      rw [hlen] at hk
      rw [hσ k]
      exact hT2 _ (by split_ifs <;> omega)
  · have hs : List.Sublist ((p.eraseIdx r).map I.q) (p.map I.q) := hsub.map _
    have := hs.sum_le_sum (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact hq x)
    unfold load at hL ⊢
    linarith
  · -- cost
    obtain ⟨s, hs⟩ : ∃ s, p.length = r + 1 + s := ⟨p.length - (r+1), by omega⟩
    have hs' : p.length - 1 = r + s := by omega
    unfold cost
    rw [arcSum_eq, arcSum_eq, hlen, hs']
    have e1 : r + s + 1 = r + (s + 1) := by omega
    have e2 : p.length + 1 = r + (s + 2) := by omega
    rw [e1, e2, split1, split2]
    have c1 : ∑ k ∈ Finset.range r, I.c (Lg (p.eraseIdx r) k) (Lg (p.eraseIdx r) (k+1))
        = ∑ k ∈ Finset.range r, I.c (Lg p k) (Lg p (k+1)) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk := Finset.mem_range.mp hk
      rw [hσ k, hσ (k+1), if_pos (by omega), if_pos (by omega)]
    have c2 : ∑ x ∈ Finset.range s, I.c (Lg (p.eraseIdx r) (r + (x + 1))) (Lg (p.eraseIdx r) (r + (x + 1) + 1))
        = ∑ x ∈ Finset.range s, I.c (Lg p (r + (x + 2))) (Lg p (r + (x + 2) + 1)) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [hσ, hσ, if_neg (by omega), if_neg (by omega)]
      have : r + (k + 1) + 1 + 1 = r + (k + 2) + 1 := by omega
      rw [this]
      have : r + (k + 1) + 1 = r + (k + 2) := by omega
      rw [this]
    have c3 : I.c (Lg (p.eraseIdx r) r) (Lg (p.eraseIdx r) (r + 1))
        = I.c (Lg p r) (Lg p (r + 2)) := by
      rw [hσ, hσ, if_pos (by omega), if_neg (by omega)]
    have t := htri (Lg p r) (Lg p (r+1)) (Lg p (r+2)) d1 d2 d3
    rw [c1, c2, c3]
    linarith


lemma sum_exch (x : List (Fin (n+1)) →₀ ℝ) (p p' : List (Fin (n+1))) (e e' : ℝ)
    (G : List (Fin (n+1)) → ℝ) :
    ∑ q ∈ (x + Finsupp.single p (-e) + Finsupp.single p' e').support,
        G q * (x + Finsupp.single p (-e) + Finsupp.single p' e') q
      = ∑ q ∈ x.support, G q * x q - e * G p + e' * G p' := by
  show (x + Finsupp.single p (-e) + Finsupp.single p' e').sum (fun q a => G q * a) = _
  have hz : ∀ q : List (Fin (n+1)), G q * (0:ℝ) = 0 := fun q => by simp
  have ha : ∀ (q : List (Fin (n+1))) (a b : ℝ), G q * (a + b) = G q * a + G q * b :=
    fun q a b => by ring
  rw [Finsupp.sum_add_index' hz ha, Finsupp.sum_add_index' hz ha, Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]
  show (∑ q ∈ x.support, G q * x q) + G p * (-e) + G p' * e' = _
  ring

end Aux

theorem no_over_aux {n : ℕ} (I : Instance n)
    (htri : ∀ i j k : Fin (n + 1), i ≠ j → j ≠ k → i ≠ k → I.c i k < I.c i j + I.c j k)
    (harc : ∀ i j : Fin (n + 1), i ≠ j → I.arc i j)
    (hcpos : ∀ i j : Fin (n + 1), i ≠ j → 0 < I.c i j)
    (httri : ∀ i j k : Fin (n + 1), i ≠ j → j ≠ k → i ≠ k → I.t i k ≤ I.t i j + I.t j k)
    (hq : ∀ i : Fin (n + 1), 0 ≤ I.q i)
    (z : LPPoint n) (hz : LPOptimal I {p | IsRoute I p} z) :
    ∀ i : Fin (n + 1), i ≠ 0 → ∑ p ∈ z.x.support, (p.count i : ℝ) * z.x p = 1 := by
  intro i hi0
  obtain ⟨⟨hsup, hnn, hcov, hXd, hXc, hXd0, hXc0⟩, hopt⟩ := hz
  by_contra hne
  have hlt : 1 < ∑ p ∈ z.x.support, (p.count i : ℝ) * z.x p :=
    lt_of_le_of_ne (hcov i hi0) (Ne.symm hne)
  obtain ⟨p, hpS, hpos⟩ : ∃ p ∈ z.x.support, 0 < (p.count i : ℝ) * z.x p := by
    by_contra h
    push_neg at h
    have := Finset.sum_nonpos h
    linarith
  have hxp : 0 < z.x p := by
    rcases (hnn p).eq_or_lt with h | h
    · rw [← h] at hpos; simp at hpos
    · exact h
  have hcnt : 0 < p.count i := by
    by_contra h
    have : p.count i = 0 := by omega
    rw [this] at hpos; simp at hpos
  have hroute : IsRoute I p := hsup p hpS
  have hnd : p.Nodup := hroute.2
  have hi : i ∈ p := List.count_pos_iff.mp hcnt
  obtain ⟨r, hr, hri⟩ := List.mem_iff_getElem.mp hi
  have hp'e : p.eraseIdx r = p.erase i := by
    rw [← hnd.erase_getElem r hr, hri]
  set p' := p.eraseIdx r with hp'
  have hlen' : p'.length = p.length - 1 := List.length_eraseIdx_of_lt hr
  have hplen : 0 < p.length := by omega
  have hpp : p ≠ p' := by
    intro h; have := congrArg List.length h; omega
  set cov := ∑ p ∈ z.x.support, (p.count i : ℝ) * z.x p with hcovdef
  set ε := min (z.x p) (cov - 1) with hε
  have hεpos : 0 < ε := lt_min hxp (by linarith)
  have hε1 : ε ≤ z.x p := min_le_left _ _
  have hε2 : ε ≤ cov - 1 := min_le_right _ _
  set ε' : ℝ := if p.length = 1 then 0 else ε with hε'
  have hε'0 : 0 ≤ ε' := by
    rw [hε']; split_ifs
    · exact le_rfl
    · exact hεpos.le
  have hcnti : p.count i = 1 := List.count_eq_one_of_mem hnd hi
  have hcnt'i : p'.count i = 0 := by
    rw [hp'e, List.count_erase]; simp [hcnti]
  have hcntj : ∀ j, j ≠ i → ε * (p.count j : ℝ) = ε' * (p'.count j : ℝ) := by
    intro j hj
    by_cases hl : p.length = 1
    · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl
      have hia : i = a := by rw [ha] at hi; simpa using hi
      have : p.count j = 0 := by
        rw [ha]; simp [List.count_singleton', hia, hj]
        intro h; exact hj (h.symm ▸ hia.symm ▸ rfl)
      simp [hε', hl, this]
    · have : p'.count j = p.count j := by
        rw [hp'e, List.count_erase]
        have : ¬ ((i == j) = true) := by simpa using Ne.symm hj
        simp [this]
      simp [hε', hl, this]
  set x' : List (Fin (n+1)) →₀ ℝ := z.x + Finsupp.single p (-ε) + Finsupp.single p' ε' with hx'
  have hx'q : ∀ q, x' q = z.x q + (if p = q then -ε else 0) + (if p' = q then ε' else 0) := by
    intro q
    simp only [hx', Finsupp.add_apply, Finsupp.single_apply]
  have hnn' : ∀ q, 0 ≤ x' q := by
    intro q
    rw [hx'q]
    by_cases h1 : p = q
    · subst h1
      have : p' ≠ p := fun h => hpp h.symm
      simp only [if_true, if_neg this]
      linarith
    · by_cases h2 : p' = q
      · simp only [if_neg h1, if_pos h2]
        have := hnn q
        linarith
      · simp only [if_neg h1, if_neg h2]
        have := hnn q
        linarith
  have hroute' : ∀ q ∈ x'.support, IsRoute I q := by
    intro q hqs
    have h := Finsupp.support_add hqs
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp (Finsupp.support_add h) with h | h
      · exact hsup q h
      · have := Finsupp.support_single_subset h
        rw [Finset.mem_singleton] at this
        rw [this]; exact hroute
    · have := Finsupp.support_single_subset h
      rw [Finset.mem_singleton] at this
      by_cases hl : p.length = 1
      · exfalso
        have h0 : ε' = 0 := by rw [hε']; simp [hl]
        rw [h0, Finsupp.single_zero] at h
        simp at h
      · rw [this]
        exact (route_erase I htri harc httri hq p hroute r hr hl).1
  have hcovG : ∀ G : List (Fin (n+1)) → ℝ,
      ∑ q ∈ x'.support, G q * x' q = ∑ q ∈ z.x.support, G q * z.x q - ε * G p + ε' * G p' :=
    fun G => sum_exch z.x p p' ε ε' G
  have hZ : LPFeasible I {p | IsRoute I p} ⟨x', ∑ q ∈ x'.support, x' q, ∑ q ∈ x'.support, cost I q * x' q⟩ := by
    refine ⟨hroute', hnn', ?_, rfl, rfl, ?_, ?_⟩
    · intro j hj
      show 1 ≤ ∑ q ∈ x'.support, (q.count j : ℝ) * x' q
      rw [hcovG (fun q => (q.count j : ℝ))]
      by_cases hji : j = i
      · subst hji
        simp only [hcnti, hcnt'i]
        push_cast
        have := hε2
        simp only [hcovdef] at this
        linarith
      · have := hcntj j hji
        have := hcov j hj
        linarith
    · exact Finset.sum_nonneg (fun q _ => hnn' q)
    · refine Finset.sum_nonneg (fun q hq => ?_)
      exact mul_nonneg (cost_pos I hcpos q (hroute' q hq)).le (hnn' q)
  have hle := hopt _ hZ
  unfold objective at hle
  simp only at hle
  rw [hcovG (fun q => cost I q)] at hle
  have hcp := cost_pos I hcpos p hroute
  by_cases hl : p.length = 1
  · have h0 : ε' = 0 := by rw [hε']; simp [hl]
    rw [h0] at hle
    nlinarith
  · have h0 : ε' = ε := by rw [hε']; simp [hl]
    rw [h0] at hle
    have := (route_erase I htri harc httri hq p hroute r hr hl).2
    nlinarith

end VRPTWColGen92.Bound

theorem solution {n : ℕ} (I : VRPTWColGen92.Bound.Instance n)
    (htri : ∀ i j k : Fin (n + 1), i ≠ j → j ≠ k → i ≠ k → I.c i k < I.c i j + I.c j k)
    (harc : ∀ i j : Fin (n + 1), i ≠ j → I.arc i j)
    (hcpos : ∀ i j : Fin (n + 1), i ≠ j → 0 < I.c i j)
    (httri : ∀ i j k : Fin (n + 1), i ≠ j → j ≠ k → i ≠ k → I.t i k ≤ I.t i j + I.t j k)
    (hq : ∀ i : Fin (n + 1), 0 ≤ I.q i)
    (z : VRPTWColGen92.Bound.LPPoint n)
    (hz : VRPTWColGen92.Bound.LPOptimal I {p | VRPTWColGen92.Bound.IsRoute I p} z) :
    ∀ i : Fin (n + 1), i ≠ 0 → ∑ p ∈ z.x.support, (p.count i : ℝ) * z.x p = 1 :=
  VRPTWColGen92.Bound.no_over_aux I htri harc hcpos httri hq z hz
