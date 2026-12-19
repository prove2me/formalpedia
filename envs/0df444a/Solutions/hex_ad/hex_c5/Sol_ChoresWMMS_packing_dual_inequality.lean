-- Prove2me | solution 1 for ChoresWMMS.packing_dual_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:28:55.435767+00:00
-- url     : https://prove2.me/submissions/31718b88-94e0-42ee-ba50-d64bfc9493d2

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS.Dual

open Finset

variable {N M : Type} [Fintype N] [Nonempty N] [DecidableEq N] [Fintype M]

/-- `ω(t)`: the largest weight among agents with multiplier `≤ t` (`0` if none). -/
def om (w lam : N → ℝ) (t : ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i => if lam i ≤ t then w i else 0)

/-- `R(t)`: total weight of agents with multiplier `> t`. -/
def RR (w lam : N → ℝ) (t : ℝ) : ℝ := ∑ i ∈ univ.filter (fun i => t < lam i), w i

theorem le_om (w lam : N → ℝ) (t : ℝ) (i : N) (hi : lam i ≤ t) : w i ≤ om w lam t := by
  have := Finset.le_sup' (fun i => if lam i ≤ t then w i else 0) (Finset.mem_univ i)
  simp only [hi, if_true] at this
  exact this

theorem om_nonneg (w lam : N → ℝ) (hw : ∀ i, 0 < w i) (t : ℝ) : 0 ≤ om w lam t := by
  obtain ⟨i⟩ := ‹Nonempty N›
  have := Finset.le_sup' (fun i => if lam i ≤ t then w i else 0) (Finset.mem_univ i)
  refine le_trans ?_ this
  split_ifs; exacts [(hw i).le, le_refl 0]

theorem om_mono (w lam : N → ℝ) {s t : ℝ} (hst : s ≤ t) (hw : ∀ i, 0 < w i) :
    om w lam s ≤ om w lam t := by
  unfold om
  apply Finset.sup'_le
  intro i _
  split_ifs with h
  · exact le_om w lam t i (le_trans h hst)
  · exact om_nonneg w lam hw t

theorem om_le_wmax (w lam : N → ℝ) (hw : ∀ i, 0 < w i) (t : ℝ) :
    om w lam t ≤ univ.sup' univ_nonempty w := by
  unfold om
  apply Finset.sup'_le
  intro i _
  split_ifs
  · exact Finset.le_sup' w (Finset.mem_univ i)
  · obtain ⟨j⟩ := ‹Nonempty N›
    exact le_trans (hw j).le (Finset.le_sup' w (Finset.mem_univ j))

/-- The pointwise packing inequality (discrete form of (13) in Nguyen–Elbassioni–Rothe). -/
theorem pointwise (w : N → ℝ) (hw : ∀ i, 0 < w i) (c : N → M → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hpack : ∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ w j)
    (lam : N → ℝ) (p : M → ℝ) (hp : ∀ h, 0 ≤ p h)
    (hdual : ∀ i h, c i h ≤ 2 * w i → p h ≤ lam i * c i h) (t : ℝ) (ht : 0 < t) :
    ∑ h ∈ univ.filter (fun h => 2 * t * om w lam t < p h), min (p h) (4 * t * om w lam (2 * t))
      ≤ 2 * t * RR w lam t := by
  have hRR : 0 ≤ RR w lam t := Finset.sum_nonneg (fun i _ => (hw i).le)
  rcases (om_nonneg w lam hw (2 * t)).lt_or_eq with hpos | hzero
  · -- the maximizer `a`
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := N))
      (fun i => if lam i ≤ 2 * t then w i else 0)
    have ha' : om w lam (2 * t) = if lam a ≤ 2 * t then w a else 0 := ha
    have hla : lam a ≤ 2 * t := by
      by_contra hcon; rw [if_neg hcon] at ha'; linarith
    rw [if_pos hla] at ha'
    obtain ⟨B, hB⟩ := hpack a
    set z : M → ℝ := fun h => min (p h) (4 * t * om w lam (2 * t)) with hzdef
    have hz0 : ∀ h, 0 ≤ z h := fun h => le_min (hp h) (by positivity)
    have hzc : ∀ h, z h ≤ 2 * t * c a h := by
      intro h
      by_cases hel : c a h ≤ 2 * w a
      · calc z h ≤ p h := min_le_left _ _
          _ ≤ lam a * c a h := hdual a h hel
          _ ≤ 2 * t * c a h := mul_le_mul_of_nonneg_right hla (hc a h)
      · push Not at hel
        calc z h ≤ 4 * t * om w lam (2 * t) := min_le_right _ _
          _ = 2 * t * (2 * w a) := by rw [ha']; ring
          _ ≤ 2 * t * c a h := by
              apply mul_le_mul_of_nonneg_left hel.le (by positivity)
    have hbin : ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), z h ≤ 2 * t * w j := by
      intro j
      calc ∑ h ∈ univ.filter (fun h => B h = j), z h
          ≤ ∑ h ∈ univ.filter (fun h => B h = j), 2 * t * c a h := sum_le_sum (fun h _ => hzc h)
        _ = 2 * t * ∑ h ∈ univ.filter (fun h => B h = j), c a h := by rw [mul_sum]
        _ ≤ 2 * t * w j := mul_le_mul_of_nonneg_left (hB j) (by positivity)
    set F := univ.filter (fun h => 2 * t * om w lam t < p h)
    have hcap : 2 * t * om w lam t < 4 * t * om w lam (2 * t) := by
      have := om_mono w lam (show t ≤ 2 * t by linarith) hw
      nlinarith
    -- split by bins
    have hsplit : ∑ h ∈ F, z h = ∑ j, ∑ h ∈ F.filter (fun h => B h = j), z h := by
      rw [Finset.sum_fiberwise_of_maps_to (g := B) (t := univ) (fun _ _ => mem_univ _)]
    show ∑ h ∈ F, z h ≤ _
    rw [hsplit]
    calc ∑ j, ∑ h ∈ F.filter (fun h => B h = j), z h
        ≤ ∑ j, if t < lam j then 2 * t * w j else 0 := by
          apply sum_le_sum
          intro j _
          split_ifs with hj
          · calc ∑ h ∈ F.filter (fun h => B h = j), z h
                ≤ ∑ h ∈ univ.filter (fun h => B h = j), z h := by
                  apply sum_le_sum_of_subset_of_nonneg
                  · intro h; simp only [mem_filter, mem_univ, true_and]; exact fun hh => hh.2
                  · intro h _ _; exact hz0 h
              _ ≤ 2 * t * w j := hbin j
          · push Not at hj
            apply le_of_eq
            apply sum_eq_zero
            intro h hh
            exfalso
            simp only [F, mem_filter, mem_univ, true_and] at hh
            have h1 : 2 * t * om w lam t < z h := lt_min hh.1 hcap
            have h2 : z h ≤ 2 * t * w j := by
              calc z h ≤ ∑ h' ∈ univ.filter (fun h' => B h' = j), z h' := by
                    apply single_le_sum (f := z) (fun h' _ => hz0 h')
                    simp [hh.2]
                _ ≤ 2 * t * w j := hbin j
            have h3 : 2 * t * w j ≤ 2 * t * om w lam t :=
              mul_le_mul_of_nonneg_left (le_om w lam t j hj) (by positivity)
            linarith
      _ = 2 * t * RR w lam t := by
          unfold RR; rw [mul_sum, sum_filter]
  · -- `ω(2t) = 0`: every capped price is `0`
    rw [← hzero]
    apply le_trans _ (mul_nonneg (by positivity) hRR)
    apply le_of_eq
    apply sum_eq_zero
    intro h _
    simp [min_eq_right (hp h)]

/-- Geometric sum: `∑_{k<K, τ 2^k < λ} τ 2^k ≤ 2λ`. -/
theorem geom_bound (τ l : ℝ) (hτ : 0 < τ) (hl : 0 ≤ l) (K : ℕ) :
    ∑ k ∈ (range K).filter (fun k => τ * 2 ^ k < l), τ * 2 ^ k ≤ 2 * l := by
  set S := (range K).filter (fun k => τ * 2 ^ k < l)
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, sum_empty]; linarith
  · set kmax := S.max' hS
    have hk : τ * 2 ^ kmax < l := (mem_filter.mp (S.max'_mem hS)).2
    calc ∑ k ∈ S, τ * 2 ^ k ≤ ∑ k ∈ range (kmax + 1), τ * 2 ^ k := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro k hkS
            rw [mem_range]
            exact Nat.lt_succ_of_le (S.le_max' k hkS)
          · intro k _ _; positivity
      _ = τ * (2 ^ (kmax + 1) - 1) := by
          rw [← mul_sum]
          congr 1
          have := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) (kmax + 1)
          rw [this]; ring
      _ ≤ 2 * l := by
          have : τ * 2 ^ (kmax + 1) = 2 * (τ * 2 ^ kmax) := by ring
          nlinarith

/-- **Dual inequality** (discretized multiscale bound): with eligibility threshold `2w_i`, every
dual pair satisfies `∑ p ≤ 4 ∑ λ_i w_i`. -/
theorem dual_ineq (w : N → ℝ) (hw : ∀ i, 0 < w i) (c : N → M → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hpack : ∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ w j)
    (lam : N → ℝ) (hlam : ∀ i, 0 ≤ lam i) (p : M → ℝ) (hp : ∀ h, 0 ≤ p h)
    (hdual : ∀ i h, c i h ≤ 2 * w i → p h ≤ lam i * c i h) :
    ∑ h, p h ≤ 4 * ∑ i, lam i * w i := by
  have hW0 : 0 ≤ ∑ i, lam i * w i := sum_nonneg (fun i _ => mul_nonneg (hlam i) (hw i).le)
  by_cases hP : ∀ h, p h = 0
  · simp only [hP, sum_const_zero]; linarith
  push Not at hP
  obtain ⟨h0, hh0⟩ := hP
  set Ppos := univ.filter (fun h => 0 < p h)
  have hne : Ppos.Nonempty := ⟨h0, by simp [Ppos]; exact lt_of_le_of_ne (hp h0) (Ne.symm hh0)⟩
  set δ := Ppos.inf' hne p
  have hδ : 0 < δ := by
    obtain ⟨h1, h1m, h1e⟩ := Finset.exists_mem_eq_inf' hne p
    rw [show δ = p h1 from h1e]; exact (mem_filter.mp h1m).2
  have hδle : ∀ h, 0 < p h → δ ≤ p h := fun h hh => Finset.inf'_le p (by simp [Ppos, hh])
  set wmax := univ.sup' univ_nonempty w
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := N)) w
  have hwmax : 0 < wmax := by rw [show wmax = w imax from himax]; exact hw imax
  set τ := δ / (4 * wmax)
  have hτ : 0 < τ := by positivity
  set lmax := univ.sup' univ_nonempty lam
  set pmax := univ.sup' (univ_nonempty_iff.mpr ⟨h0⟩) p
  set X := max lmax (pmax / (2 * wmax))
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (X / τ) (one_lt_two : (1 : ℝ) < 2)
  have hXK : X < τ * 2 ^ K := by rw [div_lt_iff₀ hτ] at hK; linarith
  set t : ℕ → ℝ := fun k => τ * 2 ^ k
  have ht : ∀ k, 0 < t k := fun k => by positivity
  have ht2 : ∀ k, t (k + 1) = 2 * t k := fun k => by simp only [t]; ring
  set term : ℕ → M → ℝ := fun k h =>
    if 2 * t k * om w lam (t k) < p h then min (p h) (4 * t k * om w lam (2 * t k)) else 0
  have hterm0 : ∀ k h, 0 ≤ term k h := by
    intro k h; simp only [term]; split_ifs
    · exact le_min (hp h) (mul_nonneg (by linarith [ht k]) (om_nonneg w lam hw _))
    · exact le_refl 0
  -- every price is captured at its crossing scale
  have hkey : ∀ h, p h ≤ ∑ k ∈ range K, term k h := by
    intro h
    rcases (hp h).lt_or_eq with hph | hph
    · set S := (range (K + 1)).filter (fun k => 2 * t k * om w lam (t k) < p h)
      have h0S : 0 ∈ S := by
        simp only [S, mem_filter, mem_range]
        refine ⟨by omega, ?_⟩
        have h1 := om_le_wmax w lam hw (t 0)
        have h2 : t 0 = τ := by simp [t]
        rw [h2]
        calc 2 * τ * om w lam τ ≤ 2 * τ * wmax := by
              apply mul_le_mul_of_nonneg_left _ (by positivity); rw [← h2]; exact h1
          _ = δ / 2 := by simp only [τ]; field_simp; ring
          _ < δ := by linarith
          _ ≤ p h := hδle h hph
      have hKS : K ∉ S := by
        simp only [S, mem_filter, mem_range, not_and, not_lt]
        intro _
        have hlm : lam imax ≤ t K := by
          have : lam imax ≤ lmax := Finset.le_sup' lam (mem_univ imax)
          have : lmax ≤ X := le_max_left _ _
          simp only [t]; linarith
        have hom : wmax ≤ om w lam (t K) := by
          rw [show wmax = w imax from himax]; exact le_om w lam _ imax hlm
        have hpm : p h ≤ pmax := Finset.le_sup' p (mem_univ h)
        have hpX : pmax / (2 * wmax) ≤ X := le_max_right _ _
        have : pmax ≤ 2 * wmax * t K := by
          rw [div_le_iff₀ (by positivity)] at hpX
          simp only [t]; nlinarith
        nlinarith [ht K]
      set k0 := S.max' ⟨0, h0S⟩
      have hk0S : k0 ∈ S := S.max'_mem _
      have hk0K : k0 < K := by
        have h1 : k0 < K + 1 := mem_range.mp (mem_filter.mp hk0S).1
        have h2 : k0 ≠ K := fun he => hKS (he ▸ hk0S)
        omega
      have hk1 : k0 + 1 ∉ S := by
        intro hm
        have := S.le_max' (k0 + 1) hm
        omega
      have hcross : p h ≤ 4 * t k0 * om w lam (2 * t k0) := by
        simp only [S, mem_filter, mem_range, not_and, not_lt] at hk1
        have := hk1 (by omega)
        rw [ht2 k0] at this
        linarith
      have hterm : term k0 h = p h := by
        simp only [term]
        rw [if_pos (mem_filter.mp hk0S).2, min_eq_left hcross]
      calc p h = term k0 h := hterm.symm
        _ ≤ ∑ k ∈ range K, term k h :=
          single_le_sum (f := fun k => term k h) (fun k _ => hterm0 k h) (mem_range.mpr hk0K)
    · rw [← hph]; exact sum_nonneg (fun k _ => hterm0 k h)
  calc ∑ h, p h ≤ ∑ h, ∑ k ∈ range K, term k h := sum_le_sum (fun h _ => hkey h)
    _ = ∑ k ∈ range K, ∑ h, term k h := sum_comm
    _ ≤ ∑ k ∈ range K, 2 * t k * RR w lam (t k) := by
        apply sum_le_sum
        intro k _
        have := pointwise w hw c hc hpack lam p hp hdual (t k) (ht k)
        simp only [term]
        rw [← sum_filter]
        exact this
    _ = ∑ i, w i * ∑ k ∈ (range K).filter (fun k => t k < lam i), 2 * t k := by
        simp only [RR, mul_sum, sum_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro k _
        split_ifs <;> ring
    _ ≤ ∑ i, w i * (4 * lam i) := by
        apply sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hw i).le
        have := geom_bound τ (lam i) hτ (hlam i) K
        rw [← mul_sum] at *
        simp only [t] at *
        rw [← mul_sum]
        linarith
    _ = 4 * ∑ i, lam i * w i := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring

end ChoresWMMS.Dual

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [Nonempty N] [DecidableEq N] [Fintype M]
    (w : N → ℝ) (hw : ∀ i, 0 < w i) (c : N → M → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hpack : ∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ w j)
    (lam : N → ℝ) (hlam : ∀ i, 0 ≤ lam i) (p : M → ℝ) (hp : ∀ h, 0 ≤ p h)
    (hdual : ∀ i h, c i h ≤ 2 * w i → p h ≤ lam i * c i h) :
    ∑ h, p h ≤ 4 * ∑ i, lam i * w i :=
  Dual.dual_ineq w hw c hc hpack lam hlam p hp hdual
