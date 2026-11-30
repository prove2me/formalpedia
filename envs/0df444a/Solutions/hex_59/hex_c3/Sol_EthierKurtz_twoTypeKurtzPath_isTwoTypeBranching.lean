-- Prove2me | solution 1 for EthierKurtz.twoTypeKurtzPath_isTwoTypeBranching
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T12:23:21.054835+00:00
-- url     : https://prove2.me/submissions/4d58a279-a9c5-4637-a61d-14cea7d46d02

import Definitions.hex_02.hex_47.Def_EthierKurtz_IsTwoTypeBranching
import Definitions.hex_fb.hex_91.Def_EthierKurtz_twoTypeKurtzPath

section PartA
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators

namespace EthierKurtz
namespace K2a

variable (rate : Fin 2 → ℝ) (g : Fin 2 → ℕ → ℝ) (k : Fin 2 → ℕ → ℕ × ℕ)

noncomputable def lamS (s : TwoTypeKurtzState) (r : Fin 2) : ℝ := rate r * twoTypeKurtzCoord s.pop r

noncomputable def holdS (s : TwoTypeKurtzState) (r : Fin 2) : ℝ≥0∞ :=
  if 0 < lamS rate s r then ENNReal.ofReal (s.resid r / lamS rate s r) else ⊤

noncomputable def winS (s : TwoTypeKurtzState) : Fin 2 :=
  if holdS rate s 0 ≤ holdS rate s 1 then 0 else 1

/-- the non-frozen step -/
noncomputable def moveS (s : TwoTypeKurtzState) : TwoTypeKurtzState :=
  { time := s.time + holdS rate s (winS rate s)
    pop := if winS rate s = 0 then
        (s.pop.1 - 1 + (k (winS rate s) (s.cnt (winS rate s))).1,
          s.pop.2 + (k (winS rate s) (s.cnt (winS rate s))).2)
      else (s.pop.1 + (k (winS rate s) (s.cnt (winS rate s))).1,
          s.pop.2 - 1 + (k (winS rate s) (s.cnt (winS rate s))).2)
    cnt := fun r => if r = winS rate s then s.cnt r + 1 else s.cnt r
    resid := fun r => if r = winS rate s then g r (s.cnt r + 1)
      else s.resid r - lamS rate s r * (holdS rate s (winS rate s)).toReal }

lemma step_eq (s : TwoTypeKurtzState) :
    twoTypeKurtzStep rate g k s =
      if holdS rate s 0 = ⊤ ∧ holdS rate s 1 = ⊤ then { s with time := ⊤ }
      else moveS rate g k s := rfl

lemma coord_nonneg (p : ℕ × ℕ) (r : Fin 2) : 0 ≤ twoTypeKurtzCoord p r := by
  unfold twoTypeKurtzCoord; split_ifs <;> positivity

lemma step_time_le (s : TwoTypeKurtzState) : s.time ≤ (twoTypeKurtzStep rate g k s).time := by
  rw [step_eq]; split_ifs
  · simp
  · simp [moveS]

lemma time_mono (z₀ : ℕ × ℕ) : Monotone (fun j => (twoTypeKurtzState z₀ rate g k j).time) :=
  monotone_nat_of_le_succ fun _ => step_time_le rate g k _

lemma lamS_nonneg (hrate : ∀ i, 0 < rate i) (s : TwoTypeKurtzState) (r : Fin 2) :
    0 ≤ lamS rate s r := mul_nonneg (hrate r).le (coord_nonneg _ _)

lemma hold_winner_le (s : TwoTypeKurtzState) (r : Fin 2) :
    holdS rate s (winS rate s) ≤ holdS rate s r := by
  unfold winS
  split_ifs with h
  · fin_cases r <;> simp_all
  · fin_cases r <;> simp_all [le_of_lt (not_le.1 h)]

lemma hold_winner_ne_top (s : TwoTypeKurtzState) (h : ¬(holdS rate s 0 = ⊤ ∧ holdS rate s 1 = ⊤)) :
    holdS rate s (winS rate s) ≠ ⊤ := by
  intro htop
  apply h
  constructor
  · exact top_le_iff.1 (htop ▸ hold_winner_le rate s 0)
  · exact top_le_iff.1 (htop ▸ hold_winner_le rate s 1)

lemma step_resid_nonneg (hrate : ∀ i, 0 < rate i) (hg : ∀ r i, 0 ≤ g r i)
    (s : TwoTypeKurtzState) (hs : ∀ r, 0 ≤ s.resid r) (r : Fin 2) :
    0 ≤ (twoTypeKurtzStep rate g k s).resid r := by
  rw [step_eq]
  split_ifs with h1
  · exact hs r
  · simp only [moveS]
    split_ifs with h2
    · exact hg _ _
    · set w : Fin 2 := winS rate s with hw
      have hle := hold_winner_le rate s r
      rw [← hw] at hle
      rcases (lamS_nonneg rate hrate s r).lt_or_eq with hl | hl
      · have hr : holdS rate s r = ENNReal.ofReal (s.resid r / lamS rate s r) := by
          simp [holdS, hl]
        have h3 : (holdS rate s w).toReal ≤ s.resid r / lamS rate s r := by
          have := ENNReal.toReal_mono (by rw [hr]; exact ENNReal.ofReal_ne_top) hle
          rwa [hr, ENNReal.toReal_ofReal (div_nonneg (hs r) hl.le)] at this
        have : lamS rate s r * (holdS rate s w).toReal ≤ s.resid r := by
          calc lamS rate s r * (holdS rate s w).toReal ≤ lamS rate s r * (s.resid r / lamS rate s r) :=
                mul_le_mul_of_nonneg_left h3 hl.le
            _ = s.resid r := by field_simp
        linarith
      · rw [← hl]; simp [hs r]

lemma resid_nonneg (hrate : ∀ i, 0 < rate i) (hg : ∀ r i, 0 ≤ g r i) (z₀ : ℕ × ℕ) :
    ∀ j r, 0 ≤ (twoTypeKurtzState z₀ rate g k j).resid r := by
  intro j
  induction j with
  | zero => intro r; exact hg r 0
  | succ j ih => exact step_resid_nonneg rate g k hrate hg _ ih

lemma time_one_pos (hrate : ∀ i, 0 < rate i) (hg : ∀ r i, 0 < g r i) (z₀ : ℕ × ℕ) :
    0 < (twoTypeKurtzState z₀ rate g k 1).time := by
  show 0 < (twoTypeKurtzStep rate g k (twoTypeKurtzState z₀ rate g k 0)).time
  rw [step_eq]
  split_ifs with h1
  · simp
  · simp only [moveS]
    have h0 : (twoTypeKurtzState z₀ rate g k 0).time = 0 := rfl
    have hr : ∀ r, (twoTypeKurtzState z₀ rate g k 0).resid r = g r 0 := fun _ => rfl
    rw [h0, zero_add]
    generalize winS rate (twoTypeKurtzState z₀ rate g k 0) = w
    unfold holdS
    rw [hr]
    split_ifs with h
    · rw [ENNReal.ofReal_pos]
      exact div_pos (hg w 0) h
    · simp

lemma find_eq (z₀ : ℕ × ℕ)
    (hNE : ∀ u : ℝ≥0, ∃ j, (u : ℝ≥0∞) < (twoTypeKurtzState z₀ rate g k j).time)
    (t : ℝ≥0) (j : ℕ) (h1 : (twoTypeKurtzState z₀ rate g k j).time ≤ t)
    (h2 : (t : ℝ≥0∞) < (twoTypeKurtzState z₀ rate g k (j + 1)).time) :
    Nat.find (hNE t) = j + 1 := by
  rw [Nat.find_eq_iff]
  refine ⟨h2, fun n hn => not_lt.2 ((time_mono rate g k z₀ (Nat.lt_succ_iff.1 hn)).trans h1)⟩

lemma path_eq_of (z₀ : ℕ × ℕ)
    (hNE : ∀ u : ℝ≥0, ∃ j, (u : ℝ≥0∞) < (twoTypeKurtzState z₀ rate g k j).time)
    (t : ℝ≥0) (j : ℕ) (h1 : (twoTypeKurtzState z₀ rate g k j).time ≤ t)
    (h2 : (t : ℝ≥0∞) < (twoTypeKurtzState z₀ rate g k (j + 1)).time) :
    twoTypeKurtzPath z₀ rate g k t = (twoTypeKurtzState z₀ rate g k j).pop := by
  unfold twoTypeKurtzPath
  rw [dif_pos hNE, find_eq rate g k z₀ hNE t j h1 h2]
  simp

lemma exists_bracket (T : ℕ → ℝ≥0∞) (hT0 : T 0 = 0) (hNE : ∀ u : ℝ≥0, ∃ j, (u : ℝ≥0∞) < T j)
    (t : ℝ≥0) : ∃ j, T j ≤ t ∧ (t : ℝ≥0∞) < T (j + 1) := by
  classical
  have hN : Nat.find (hNE t) ≠ 0 := by
    intro h0
    have := Nat.find_spec (hNE t)
    rw [h0, hT0] at this
    exact (ENNReal.not_lt_zero this)
  refine ⟨Nat.find (hNE t) - 1, ?_, ?_⟩
  · exact not_lt.1 (Nat.find_min (hNE t) (by omega))
  · rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hN)]
    exact Nat.find_spec (hNE t)

/-- generic càdlàg criterion for piecewise constant paths -/
lemma cadlag_of_piecewise (p : ℝ≥0 → ℕ × ℕ) (T : ℕ → ℝ≥0∞) (z : ℕ → ℕ × ℕ)
    (_hmono : Monotone T) (hT0 : T 0 = 0) (hNE : ∀ u : ℝ≥0, ∃ j, (u : ℝ≥0∞) < T j)
    (hp : ∀ t : ℝ≥0, ∀ j, T j ≤ t → (t : ℝ≥0∞) < T (j + 1) → p t = z j) :
    (∀ t, ContinuousWithinAt p (Set.Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto p (𝓝[<] t) (𝓝 a) := by
  constructor
  · intro t
    obtain ⟨j, h1, h2⟩ := exists_bracket T hT0 hNE t
    have hopen : IsOpen {s : ℝ≥0 | (s : ℝ≥0∞) < T (j + 1)} :=
      isOpen_lt ENNReal.continuous_coe continuous_const
    have hev : ∀ᶠ s in 𝓝[Set.Ici t] t, p s = p t := by
      have : {s : ℝ≥0 | (s : ℝ≥0∞) < T (j + 1)} ∈ 𝓝 t := hopen.mem_nhds h2
      filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with s hs hst
      rw [hp s j (h1.trans (by exact_mod_cast hst)) hs, hp t j h1 h2]
    exact tendsto_const_nhds.congr' (hev.mono fun s hs => hs.symm)
  · intro t ht
    classical
    have hex : ∃ j, (t : ℝ≥0∞) ≤ T j := by
      obtain ⟨j, hj⟩ := hNE t; exact ⟨j, hj.le⟩
    have hM : Nat.find hex ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      rw [h0, hT0] at this
      exact (ne_of_gt ht) (by exact_mod_cast le_antisymm this bot_le)
    set j := Nat.find hex - 1 with hj
    have hj1 : j + 1 = Nat.find hex := by omega
    have hlt : T j < t := not_le.1 (Nat.find_min hex (by omega))
    have hle : (t : ℝ≥0∞) ≤ T (j + 1) := by rw [hj1]; exact Nat.find_spec hex
    refine ⟨z j, ?_⟩
    have hopen : IsOpen {s : ℝ≥0 | T j < (s : ℝ≥0∞)} :=
      isOpen_lt continuous_const ENNReal.continuous_coe
    have : {s : ℝ≥0 | T j < (s : ℝ≥0∞)} ∈ 𝓝 t := hopen.mem_nhds hlt
    have hev : ∀ᶠ s in 𝓝[<] t, p s = z j := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with s hs hst
      exact hp s j hs.le (lt_of_lt_of_le (by exact_mod_cast hst) hle)
    exact tendsto_const_nhds.congr' (hev.mono fun s hs => hs.symm)

lemma path_cadlag (z₀ : ℕ × ℕ) :
    (∀ t, ContinuousWithinAt (fun s => twoTypeKurtzPath z₀ rate g k s) (Set.Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto (fun s => twoTypeKurtzPath z₀ rate g k s) (𝓝[<] t) (𝓝 a) := by
  by_cases hNE : ∀ u : ℝ≥0, ∃ j, (u : ℝ≥0∞) < (twoTypeKurtzState z₀ rate g k j).time
  · exact cadlag_of_piecewise _ _ (fun j => (twoTypeKurtzState z₀ rate g k j).pop)
      (time_mono rate g k z₀) rfl hNE (fun t j h1 h2 => path_eq_of rate g k z₀ hNE t j h1 h2)
  · have : (fun s => twoTypeKurtzPath z₀ rate g k s) = fun _ => z₀ := by
      funext s; unfold twoTypeKurtzPath; rw [dif_neg hNE]
    rw [this]
    exact ⟨fun t => continuousWithinAt_const, fun t _ => ⟨z₀, tendsto_const_nhds⟩⟩

lemma path_zero (hrate : ∀ i, 0 < rate i) (hg : ∀ r i, 0 < g r i) (z₀ : ℕ × ℕ) :
    twoTypeKurtzPath z₀ rate g k 0 = z₀ := by
  by_cases hNE : ∀ u : ℝ≥0, ∃ j, (u : ℝ≥0∞) < (twoTypeKurtzState z₀ rate g k j).time
  · rw [path_eq_of rate g k z₀ hNE 0 0 (by simp [twoTypeKurtzState])
      (by simpa using time_one_pos rate g k hrate hg z₀)]
    rfl
  · unfold twoTypeKurtzPath; rw [dif_neg hNE]

end K2a
end EthierKurtz
end PartA

section PartC
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace Finset
open scoped NNReal ENNReal Topology BigOperators

namespace EthierKurtz
namespace K2a

variable (rate : Fin 2 → ℝ) (g : Fin 2 → ℕ → ℝ) (k : Fin 2 → ℕ → ℕ × ℕ)

lemma step_of_ne_top (s : TwoTypeKurtzState) (h : (twoTypeKurtzStep rate g k s).time ≠ ⊤) :
    twoTypeKurtzStep rate g k s = moveS rate g k s ∧ s.time ≠ ⊤ ∧
      holdS rate s (winS rate s) ≠ ⊤ := by
  rw [step_eq] at h ⊢
  split_ifs at h ⊢ with h1
  · simp at h
  · refine ⟨rfl, ?_, hold_winner_ne_top rate s h1⟩
    intro h2; apply h; simp [moveS, h2]

/-- size of an offspring vector -/
def ksz (x : ℕ × ℕ) : ℝ := (x.1 : ℝ) + x.2

noncomputable def dS (z₀ : ℕ × ℕ) (i : ℕ) : ℝ :=
  (holdS rate (twoTypeKurtzState z₀ rate g k i) (winS rate (twoTypeKurtzState z₀ rate g k i))).toReal

lemma lam_mul_hold_winner (s : TwoTypeKurtzState) (hs : ∀ r, 0 ≤ s.resid r)
    (h : holdS rate s (winS rate s) ≠ ⊤) :
    lamS rate s (winS rate s) * (holdS rate s (winS rate s)).toReal = s.resid (winS rate s) := by
  revert h
  unfold holdS
  split_ifs with hl
  · intro _
    rw [ENNReal.toReal_ofReal (div_nonneg (hs _) hl.le)]
    field_simp
  · intro h; exact absurd rfl h

lemma invariant (hrate : ∀ i, 0 < rate i) (hg : ∀ r i, 0 ≤ g r i) (z₀ : ℕ × ℕ) (j : ℕ)
    (hj : (twoTypeKurtzState z₀ rate g k j).time ≠ ⊤) :
    (twoTypeKurtzState z₀ rate g k j).time = ENNReal.ofReal (∑ i ∈ range j, dS rate g k z₀ i) ∧
    (∀ r, ∑ i ∈ range j, lamS rate (twoTypeKurtzState z₀ rate g k i) r * dS rate g k z₀ i
        + (twoTypeKurtzState z₀ rate g k j).resid r
        = ∑ i ∈ range ((twoTypeKurtzState z₀ rate g k j).cnt r + 1), g r i) ∧
    (∀ r, (twoTypeKurtzState z₀ rate g k j).resid r ≤ g r ((twoTypeKurtzState z₀ rate g k j).cnt r)) ∧
    (twoTypeKurtzState z₀ rate g k j).cnt 0 + (twoTypeKurtzState z₀ rate g k j).cnt 1 = j ∧
    ksz (twoTypeKurtzState z₀ rate g k j).pop ≤ ksz z₀ +
      ∑ r : Fin 2, ∑ i ∈ range ((twoTypeKurtzState z₀ rate g k j).cnt r), ksz (k r i) := by
  induction j with
  | zero =>
    refine ⟨by simp [twoTypeKurtzState], fun r => by simp [twoTypeKurtzState],
      fun r => le_rfl, rfl, by simp [twoTypeKurtzState]⟩
  | succ j ih =>
    obtain ⟨hstep, hj', hhold⟩ := step_of_ne_top rate g k _ hj
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih hj'
    set s := twoTypeKurtzState z₀ rate g k j with hs
    have hS : twoTypeKurtzState z₀ rate g k (j + 1) = moveS rate g k s := hstep
    have hres := resid_nonneg rate g k hrate hg z₀ j
    have hd : dS rate g k z₀ j = (holdS rate s (winS rate s)).toReal := rfl
    have hdnn : 0 ≤ dS rate g k z₀ j := ENNReal.toReal_nonneg
    rw [hS]
    have hk : ∀ x : ℕ × ℕ, 0 ≤ ksz x := fun x => by unfold ksz; positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [moveS, sum_range_succ]
      have hsum : 0 ≤ ∑ i ∈ range j, dS rate g k z₀ i := sum_nonneg fun i _ => ENNReal.toReal_nonneg
      rw [h1, ENNReal.ofReal_add hsum hdnn, hd, ENNReal.ofReal_toReal hhold]
    · intro r
      simp only [moveS, sum_range_succ]
      have := h2 r
      by_cases hr : r = winS rate s
      · subst hr
        simp only [if_true]
        have hw := lam_mul_hold_winner rate s hres hhold
        rw [hd]
        rw [sum_range_succ] at this ⊢
        linarith
      · simp only [hr, if_false]
        have e1 : lamS rate (twoTypeKurtzState z₀ rate g k j) r = lamS rate s r := rfl
        rw [e1, ← hd]
        rw [sum_range_succ] at this
        linarith
    · intro r
      simp only [moveS]
      by_cases hr : r = winS rate s
      · simp [hr]
      · simp only [hr, if_false]
        have := h3 r
        have : 0 ≤ lamS rate s r * (holdS rate s (winS rate s)).toReal :=
          mul_nonneg (lamS_nonneg rate hrate s r) ENNReal.toReal_nonneg
        linarith
    · simp only [moveS]
      rcases Fin.exists_fin_two.1 ⟨winS rate s, rfl⟩ with hw | hw
      · rw [hw]; simp; omega
      · rw [hw]; simp; omega
    · simp only [moveS]
      simp only [Fin.sum_univ_two] at h5 ⊢
      rcases Fin.exists_fin_two.1 ⟨winS rate s, rfl⟩ with hw | hw
      · rw [hw]
        simp only [if_true, sum_range_succ, Fin.isValue,
          show ((1 : Fin 2) = 0) = False from by decide, if_false]
        have : ksz (s.pop.1 - 1 + (k 0 (s.cnt 0)).1, s.pop.2 + (k 0 (s.cnt 0)).2)
            ≤ ksz s.pop + ksz (k 0 (s.cnt 0)) := by
          unfold ksz; push_cast
          have : ((s.pop.1 - 1 : ℕ) : ℝ) ≤ s.pop.1 := by exact_mod_cast Nat.sub_le _ _
          linarith
        linarith
      · rw [hw]
        simp only [if_true, sum_range_succ, Fin.isValue,
          show ((1 : Fin 2) = 0) = False from by decide,
          show ((0 : Fin 2) = 1) = False from by decide, if_false]
        have : ksz (s.pop.1 + (k 1 (s.cnt 1)).1, s.pop.2 - 1 + (k 1 (s.cnt 1)).2)
            ≤ ksz s.pop + ksz (k 1 (s.cnt 1)) := by
          unfold ksz; push_cast
          have : ((s.pop.2 - 1 : ℕ) : ℝ) ≤ s.pop.2 := by exact_mod_cast Nat.sub_le _ _
          linarith
        linarith

lemma real_contra (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (u : ℝ) (hu : ∀ j, ∑ i ∈ range j, d i ≤ u)
    (c B A C' : ℝ) (hc : 0 < c) (hA : 0 ≤ A) (hC : 0 ≤ C')
    (h : ∀ j : ℕ, c * j - B ≤ ∑ i ∈ range j, (A + C' * i) * d i) : False := by
  set s : ℕ → ℝ := fun j => ∑ i ∈ range j, d i with hs
  have hbdd : BddAbove (Set.range s) := ⟨u, by rintro _ ⟨j, rfl⟩; exact hu j⟩
  set L := ⨆ j, s j
  set ε : ℝ := c / (2 * (C' + 1)) with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨m, hm⟩ : ∃ m, L - ε < s m := by
    by_contra hcon
    push Not at hcon
    have : L ≤ L - ε := ciSup_le hcon
    linarith
  set Q := ∑ i ∈ range m, (A + C' * i) * d i
  have key : ∀ j, m ≤ j → c * j - B ≤ Q + (A + C' * j) * ε := by
    intro j hj
    have h1 := h j
    rw [← sum_range_add_sum_Ico _ hj] at h1
    have h2 : ∑ i ∈ Ico m j, (A + C' * i) * d i ≤ (A + C' * j) * ∑ i ∈ Ico m j, d i := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have : (i : ℝ) ≤ j := by exact_mod_cast (mem_Ico.1 hi).2.le
      exact mul_le_mul_of_nonneg_right (by nlinarith) (hd i)
    have h3 : ∑ i ∈ Ico m j, d i ≤ ε := by
      rw [sum_Ico_eq_sub _ hj]
      have : s j ≤ L := le_ciSup hbdd j
      simp only [hs] at this hm
      linarith
    have h4 : (A + C' * j) * ∑ i ∈ Ico m j, d i ≤ (A + C' * j) * ε :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have hCε : C' * ε ≤ c / 2 := by
    rw [hε]
    rw [show C' * (c / (2 * (C' + 1))) = (c / 2) * (C' / (C' + 1)) by field_simp]
    have : C' / (C' + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (B + Q + A * ε) / c)
  have := key (max m n) (le_max_left _ _)
  have hmn : (n : ℝ) ≤ (max m n : ℕ) := by exact_mod_cast le_max_right m n
  have h5 : c * (max m n : ℕ) - B ≤ Q + A * ε + (c / 2) * (max m n : ℕ) := by
    have : C' * ε * (max m n : ℕ) ≤ (c / 2) * (max m n : ℕ) :=
      mul_le_mul_of_nonneg_right hCε (Nat.cast_nonneg _)
    nlinarith
  have h6 : 2 * (B + Q + A * ε) / c < (max m n : ℕ) := lt_of_lt_of_le hn hmn
  rw [div_lt_iff₀ hc] at h6
  nlinarith

lemma nonexplosion_of_bounds (hrate : ∀ i, 0 < rate i) (hg : ∀ r i, 0 ≤ g r i) (z₀ : ℕ × ℕ)
    (c B : ℝ) (hc : 0 < c) (hG : ∀ r n, c * n - B ≤ ∑ i ∈ range n, g r i)
    (C : ℝ) (hK : ∀ r n, ∑ i ∈ range n, ksz (k r i) ≤ C * (n + 1)) :
    ∀ u : ℝ≥0, ∃ j, (u : ℝ≥0∞) < (twoTypeKurtzState z₀ rate g k j).time := by
  by_contra hcon
  push Not at hcon
  obtain ⟨u, hu⟩ := hcon
  have hfin : ∀ j, (twoTypeKurtzState z₀ rate g k j).time ≠ ⊤ :=
    fun j h => by have := hu j; rw [h] at this; exact ENNReal.coe_ne_top (top_le_iff.1 this)
  have hC0 : 0 ≤ C := by have := hK 0 0; simp at this; linarith
  set d := dS rate g k z₀ with hd
  have hdnn : ∀ i, 0 ≤ d i := fun i => ENNReal.toReal_nonneg
  set R := rate 0 + rate 1
  have hR : 0 ≤ R := by have := hrate 0; have := hrate 1; positivity
  apply real_contra d hdnn u ?_ c (2 * B) (R * (ksz z₀ + 2 * C)) (2 * R * C) hc ?_ ?_ ?_
  · intro j
    have h1 := (invariant rate g k hrate hg z₀ j (hfin j)).1
    have := hu j
    rw [h1, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    exact this
  · have : 0 ≤ ksz z₀ := by unfold ksz; positivity
    positivity
  · positivity
  · intro j
    obtain ⟨_, h2, h3, h4, _⟩ := invariant rate g k hrate hg z₀ j (hfin j)
    set S := twoTypeKurtzState z₀ rate g k j
    -- lower bound
    have hlow : c * j - 2 * B ≤ ∑ r : Fin 2, ∑ i ∈ range (S.cnt r), g r i := by
      rw [Fin.sum_univ_two]
      have := hG 0 (S.cnt 0); have := hG 1 (S.cnt 1)
      have : (j : ℝ) = S.cnt 0 + S.cnt 1 := by exact_mod_cast h4.symm
      nlinarith
    have hcons : ∀ r : Fin 2, ∑ i ∈ range (S.cnt r), g r i ≤
        ∑ i ∈ range j, lamS rate (twoTypeKurtzState z₀ rate g k i) r * d i := by
      intro r
      have := h2 r; have := h3 r
      rw [sum_range_succ] at *
      linarith
    have hup : ∀ i ∈ range j, ∑ r : Fin 2, lamS rate (twoTypeKurtzState z₀ rate g k i) r * d i
        ≤ (R * (ksz z₀ + 2 * C) + 2 * R * C * i) * d i := by
      intro i hi
      have hi' : i < j := mem_range.1 hi
      have hfi := hfin i
      obtain ⟨_, _, _, h4', h5'⟩ := invariant rate g k hrate hg z₀ i hfi
      set Si := twoTypeKurtzState z₀ rate g k i
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (hdnn i)
      have hlam : ∑ r : Fin 2, lamS rate Si r ≤ R * ksz Si.pop := by
        simp only [Fin.sum_univ_two, lamS, twoTypeKurtzCoord, ksz, R]
        simp
        have := hrate 0; have := hrate 1
        have : (0 : ℝ) ≤ Si.pop.1 := by positivity
        have : (0 : ℝ) ≤ Si.pop.2 := by positivity
        nlinarith
      have hpop : ksz Si.pop ≤ ksz z₀ + 2 * C * (i + 1) := by
        have hb : ∀ r : Fin 2, ∑ i' ∈ range (Si.cnt r), ksz (k r i') ≤ C * (i + 1) := by
          intro r
          refine (hK r _).trans ?_
          have : Si.cnt r ≤ i := by
            have := h4'; fin_cases r <;> simp <;> omega
          have : ((Si.cnt r : ℕ) : ℝ) ≤ i := by exact_mod_cast this
          nlinarith
        rw [Fin.sum_univ_two] at h5'
        have := hb 0; have := hb 1
        linarith
      calc ∑ r : Fin 2, lamS rate Si r ≤ R * ksz Si.pop := hlam
        _ ≤ R * (ksz z₀ + 2 * C * (i + 1)) := mul_le_mul_of_nonneg_left hpop hR
        _ = R * (ksz z₀ + 2 * C) + 2 * R * C * i := by ring
    calc c * j - 2 * B ≤ ∑ r : Fin 2, ∑ i ∈ range (S.cnt r), g r i := hlow
      _ ≤ ∑ r : Fin 2, ∑ i ∈ range j, lamS rate (twoTypeKurtzState z₀ rate g k i) r * d i :=
          sum_le_sum fun r _ => hcons r
      _ = ∑ i ∈ range j, ∑ r : Fin 2, lamS rate (twoTypeKurtzState z₀ rate g k i) r * d i :=
          sum_comm
      _ ≤ _ := sum_le_sum hup

/-! ## Probabilistic part on the canonical driver space -/

abbrev Ω' := Fin 2 × ℕ → ℝ × (ℕ × ℕ)

instance instProbExp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

/-- gaps and offspring read off a driver -/
def gs (w : Ω') : Fin 2 → ℕ → ℝ := fun r i => (w (r, i)).1
def ks (w : Ω') : Fin 2 → ℕ → ℕ × ℕ := fun r i => (w (r, i)).2

noncomputable def nuR (ρ : Fin 2 → Measure (ℕ × ℕ)) (r : Fin 2) : Measure (ℝ × (ℕ × ℕ)) :=
  (expMeasure 1).prod (ρ r)

noncomputable def muD (ρ : Fin 2 → Measure (ℕ × ℕ)) : Measure Ω' :=
  Measure.infinitePi (fun p : Fin 2 × ℕ => nuR ρ p.1)

section prob
variable (ρ : Fin 2 → Measure (ℕ × ℕ)) [hρ : ∀ i, IsProbabilityMeasure (ρ i)]

instance instProbNu (r : Fin 2) : IsProbabilityMeasure (nuR ρ r) := by
  unfold nuR; infer_instance

instance instProbMu : IsProbabilityMeasure (muD ρ) := by
  unfold muD; infer_instance

lemma map_eval_muD (p : Fin 2 × ℕ) : (muD ρ).map (fun w => w p) = nuR ρ p.1 :=
  Measure.infinitePi_map_eval _ p

lemma iIndep_coords : iIndepFun (fun (p : Fin 2 × ℕ) (w : Ω') => w p) (muD ρ) :=
  iIndepFun_infinitePi (P := fun p : Fin 2 × ℕ => nuR ρ p.1) (X := fun _ x => x)
    (fun _ => measurable_id)

lemma slln_coord (r : Fin 2) (φ : ℝ × (ℕ × ℕ) → ℝ) (hφ : Measurable φ)
    (hint : Integrable φ (nuR ρ r)) :
    ∀ᵐ w ∂(muD ρ), Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ range n, φ (w (r, i))) atTop
      (𝓝 (∫ x, φ x ∂(nuR ρ r))) := by
  have hmeas : ∀ i, Measurable (fun w : Ω' => w (r, i)) := fun i => measurable_pi_apply _
  have hid : ∀ i, IdentDistrib (fun w : Ω' => w (r, i)) (fun w : Ω' => w (r, 0)) (muD ρ) (muD ρ) :=
    fun i => ⟨(hmeas i).aemeasurable, (hmeas 0).aemeasurable, by
      rw [map_eval_muD, map_eval_muD]⟩
  have hint0 : Integrable (fun w : Ω' => φ (w (r, 0))) (muD ρ) := by
    have : Integrable φ ((muD ρ).map (fun w => w (r, 0))) := by rw [map_eval_muD]; exact hint
    exact this.comp_measurable (hmeas 0)
  have h := strong_law_ae (fun i (w : Ω') => φ (w (r, i))) hint0 ?_ (fun i => (hid i).comp hφ)
  · have hmean : ∫ w, φ (w (r, 0)) ∂(muD ρ) = ∫ x, φ x ∂(nuR ρ r) := by
      rw [← map_eval_muD ρ (r, 0), integral_map (hmeas 0).aemeasurable hφ.aestronglyMeasurable]
    rw [hmean] at h
    exact h
  · intro i j hij
    have : (r, i) ≠ (r, j) := by simpa using hij
    exact ((iIndep_coords ρ).indepFun this).comp hφ hφ

end prob

lemma upper_of_tendsto (X : ℕ → ℝ) (hX : ∀ i, 0 ≤ X i) (L : ℝ)
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ range n, X i) atTop (𝓝 L)) :
    ∃ C, ∀ n : ℕ, ∑ i ∈ range n, X i ≤ C * (n + 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (lt_add_one L)))
  refine ⟨|L| + 1 + ∑ i ∈ range (N + 1), X i, fun n => ?_⟩
  have hS0 : 0 ≤ ∑ i ∈ range (N + 1), X i := sum_nonneg fun i _ => hX i
  rcases le_or_gt (N + 1) n with hn | hn
  · have h1 := hN n (by omega)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp only [smul_eq_mul] at h1
    rw [inv_mul_lt_iff₀ hnpos] at h1
    have : L ≤ |L| := le_abs_self L
    nlinarith [abs_nonneg L]
  · have : ∑ i ∈ range n, X i ≤ ∑ i ∈ range (N + 1), X i :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hn.le) (fun i _ _ => hX i)
    have : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith [abs_nonneg L]

lemma lower_of_tendsto (X : ℕ → ℝ) (hX : ∀ i, 0 ≤ X i) (L : ℝ) (hL : 0 < L)
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ range n, X i) atTop (𝓝 L)) :
    ∃ c, 0 < c ∧ ∃ B, ∀ n : ℕ, c * n - B ≤ ∑ i ∈ range n, X i := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds (half_lt_self hL)))
  refine ⟨L / 2, by positivity, L / 2 * (N + 1), fun n => ?_⟩
  have hS0 : 0 ≤ ∑ i ∈ range n, X i := sum_nonneg fun i _ => hX i
  rcases le_or_gt (N + 1) n with hn | hn
  · have h1 := hN n (by omega)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp only [smul_eq_mul] at h1
    rw [lt_inv_mul_iff₀ hnpos] at h1
    nlinarith
  · have : (n : ℝ) ≤ N + 1 := by exact_mod_cast hn.le
    nlinarith

lemma expMeasure_Iic_zero : expMeasure 1 (Set.Iic 0) = 0 := by
  have h := cdf_expMeasure_eq one_pos 0
  rw [cdf_eq_real] at h
  simp at h
  rwa [measureReal_eq_zero_iff] at h

lemma expMeasure_Ioi_one_pos : 0 < expMeasure 1 (Set.Ioi 1) := by
  have h := cdf_expMeasure_eq one_pos 1
  rw [cdf_eq_real] at h
  simp only [zero_le_one, if_true, mul_one] at h
  rw [pos_iff_ne_zero, ← Set.compl_Iic]
  intro h0
  rw [prob_compl_eq_zero_iff measurableSet_Iic] at h0
  rw [measureReal_def, h0] at h
  simp at h
  have := Real.exp_pos (-1)
  linarith

section prob2
variable (ρ : Fin 2 → Measure (ℕ × ℕ)) [hρ : ∀ i, IsProbabilityMeasure (ρ i)]

lemma ae_gaps_pos : ∀ᵐ w ∂(muD ρ), ∀ p, 0 < (w p).1 := by
  rw [ae_all_iff]
  intro p
  have : (muD ρ) {w | (w p).1 ≤ 0} = 0 := by
    have hm : MeasurableSet {x : ℝ × (ℕ × ℕ) | x.1 ≤ 0} := measurableSet_le measurable_fst measurable_const
    rw [show {w : Ω' | (w p).1 ≤ 0} = (fun w : Ω' => w p) ⁻¹' {x | x.1 ≤ 0} from rfl,
      ← Measure.map_apply (measurable_pi_apply p) hm, map_eval_muD]
    unfold nuR
    rw [show {x : ℝ × (ℕ × ℕ) | x.1 ≤ 0} = Set.Iic 0 ×ˢ Set.univ by ext; simp,
      Measure.prod_prod, expMeasure_Iic_zero, zero_mul]
  rw [ae_iff]
  simpa using this

theorem ae_nonexplosion (rate : Fin 2 → ℝ) (hrate : ∀ i, 0 < rate i)
    (hmean : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)) (ρ i)) (z₀ : ℕ × ℕ) :
    ∀ᵐ w ∂(muD ρ), ∀ u : ℝ≥0, ∃ j, (u : ℝ≥0∞) <
      (twoTypeKurtzState z₀ rate (gs w) (ks w) j).time := by
  have hY : ∀ r : Fin 2, ∀ᵐ w ∂(muD ρ), Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ range n,
      (Set.Ioi (1 : ℝ)).indicator (1 : ℝ → ℝ) (w (r, i)).1) atTop
      (𝓝 (∫ x, (Set.Ioi (1 : ℝ)).indicator (1 : ℝ → ℝ) x.1 ∂(nuR ρ r))) := by
    intro r
    refine slln_coord ρ r (fun x => (Set.Ioi (1 : ℝ)).indicator (1 : ℝ → ℝ) x.1) ?_ ?_
    · exact (measurable_const.indicator measurableSet_Ioi).comp measurable_fst
    · refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun x => ?_)
      · exact ((measurable_const.indicator measurableSet_Ioi).comp measurable_fst).aestronglyMeasurable
      · by_cases hx : x.1 ∈ Set.Ioi (1 : ℝ) <;> simp [Set.indicator, hx]
  have hK : ∀ r : Fin 2, ∀ᵐ w ∂(muD ρ), Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ range n,
      ksz (w (r, i)).2) atTop (𝓝 (∫ x, ksz x.2 ∂(nuR ρ r))) := by
    intro r
    refine slln_coord ρ r (fun x => ksz x.2) (by unfold ksz; fun_prop) ?_
    unfold nuR ksz
    exact ((hmean r).1.add (hmean r).2).comp_snd (expMeasure 1)
  filter_upwards [ae_gaps_pos ρ, hY 0, hY 1, hK 0, hK 1] with w hpos hY0 hY1 hK0 hK1
  have hmeanY : ∀ r, 0 < ∫ x, (Set.Ioi (1 : ℝ)).indicator (1 : ℝ → ℝ) x.1 ∂(nuR ρ r) := by
    intro r
    have hm : MeasurableSet {x : ℝ × (ℕ × ℕ) | x.1 ∈ Set.Ioi (1 : ℝ)} :=
      measurable_fst measurableSet_Ioi
    have : (fun x : ℝ × (ℕ × ℕ) => (Set.Ioi (1 : ℝ)).indicator (1 : ℝ → ℝ) x.1) =
        {x : ℝ × (ℕ × ℕ) | x.1 ∈ Set.Ioi (1 : ℝ)}.indicator 1 := by
      ext x; by_cases hx : x.1 ∈ Set.Ioi (1 : ℝ) <;> simp_all [Set.indicator]
    rw [this, integral_indicator_one hm]
    unfold nuR
    rw [show {x : ℝ × (ℕ × ℕ) | x.1 ∈ Set.Ioi (1 : ℝ)} = Set.Ioi 1 ×ˢ Set.univ by ext; simp,
      measureReal_def, Measure.prod_prod, measure_univ, mul_one]
    exact ENNReal.toReal_pos (expMeasure_Ioi_one_pos).ne' (measure_ne_top _ _)
  have hYnn : ∀ r i, 0 ≤ (Set.Ioi (1 : ℝ)).indicator (1 : ℝ → ℝ) (w (r, i)).1 := by
    intro r i; by_cases hx : (w (r, i)).1 ∈ Set.Ioi (1 : ℝ) <;> simp [Set.indicator, hx]
  have hYle : ∀ r i, (Set.Ioi (1 : ℝ)).indicator (1 : ℝ → ℝ) (w (r, i)).1 ≤ gs w r i := by
    intro r i
    by_cases hx : (w (r, i)).1 ∈ Set.Ioi (1 : ℝ)
    · simp only [Set.indicator, hx, if_true, Pi.one_apply, gs]; exact (Set.mem_Ioi.1 hx).le
    · simp only [Set.indicator, hx, if_false, gs]; exact (hpos _).le
  obtain ⟨c0, hc0, B0, hB0⟩ := lower_of_tendsto _ (hYnn 0) _ (hmeanY 0) hY0
  obtain ⟨c1, hc1, B1, hB1⟩ := lower_of_tendsto _ (hYnn 1) _ (hmeanY 1) hY1
  have hknn : ∀ r i, 0 ≤ ksz (w (r, i)).2 := fun r i => by unfold ksz; positivity
  obtain ⟨C0, hC0⟩ := upper_of_tendsto _ (hknn 0) _ hK0
  obtain ⟨C1, hC1⟩ := upper_of_tendsto _ (hknn 1) _ hK1
  refine nonexplosion_of_bounds rate (gs w) (ks w) hrate (fun r i => (hpos _).le) z₀
    (min c0 c1) (max B0 B1) (lt_min hc0 hc1) ?_ (max C0 C1) ?_
  · intro r n
    have hle : ∀ r, ∑ i ∈ range n, (Set.Ioi (1 : ℝ)).indicator (1 : ℝ → ℝ) (w (r, i)).1 ≤
        ∑ i ∈ range n, gs w r i := fun r => sum_le_sum fun i _ => hYle r i
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    fin_cases r
    · have := hB0 n; have := hle 0
      have : min c0 c1 * n ≤ c0 * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn
      have := le_max_left B0 B1
      simp only [Fin.zero_eta] at *; linarith
    · have := hB1 n; have := hle 1
      have : min c0 c1 * n ≤ c1 * n := mul_le_mul_of_nonneg_right (min_le_right _ _) hn
      have := le_max_right B0 B1
      simp only [Fin.mk_one] at *; linarith
  · intro r n
    have hn : (0 : ℝ) ≤ n + 1 := by positivity
    fin_cases r
    · exact (hC0 n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
    · exact (hC1 n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)

end prob2

end K2a
end EthierKurtz
end PartC

section PartD
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace Finset
open scoped NNReal ENNReal Topology BigOperators

namespace EthierKurtz
namespace K2a

variable (rate : Fin 2 → ℝ)

def shiftSt (a : ℝ≥0∞) (c : Fin 2 → ℕ) (s : TwoTypeKurtzState) : TwoTypeKurtzState :=
  { time := a + s.time, pop := s.pop, cnt := fun r => s.cnt r + c r, resid := s.resid }

lemma st_ext {s t : TwoTypeKurtzState} (h1 : s.time = t.time) (h2 : s.pop = t.pop)
    (h3 : s.cnt = t.cnt) (h4 : s.resid = t.resid) : s = t := by
  cases s; cases t; simp_all

lemma step_shift (g g' : Fin 2 → ℕ → ℝ) (k k' : Fin 2 → ℕ → ℕ × ℕ) (a : ℝ≥0∞) (c : Fin 2 → ℕ)
    (hk : ∀ r n, k r (n + c r) = k' r n) (hg : ∀ r n, g r (n + c r + 1) = g' r (n + 1))
    (s : TwoTypeKurtzState) :
    twoTypeKurtzStep rate g k (shiftSt a c s) = shiftSt a c (twoTypeKurtzStep rate g' k' s) := by
  have hh : ∀ r, holdS rate (shiftSt a c s) r = holdS rate s r := fun r => rfl
  have hl : ∀ r, lamS rate (shiftSt a c s) r = lamS rate s r := fun r => rfl
  have hw : winS rate (shiftSt a c s) = winS rate s := rfl
  rw [step_eq, step_eq, hh, hh]
  split_ifs with h
  · apply st_ext <;> simp [shiftSt]
  · unfold moveS
    simp only [hw, hh, hl]
    apply st_ext
    · simp only [shiftSt]; rw [add_assoc]
    · simp only [shiftSt]; rw [hk]
    · funext r; simp only [shiftSt]; split_ifs <;> omega
    · funext r; simp only [shiftSt]; split_ifs with h1
      · rw [hg]
      · rfl

/-- the state after `j` events from population `z` driven by `w` -/
noncomputable abbrev St (z : ℕ × ℕ) (w : Ω') (j : ℕ) : TwoTypeKurtzState :=
  twoTypeKurtzState z rate (gs w) (ks w) j

/-- driver after the first event -/
noncomputable def theta (z : ℕ × ℕ) (w : Ω') : Ω' := fun p =>
  if (St rate z w 1).cnt p.1 = 1 then w (p.1, p.2 + 1)
  else if p.2 = 0 then ((St rate z w 1).resid p.1, (w (p.1, 0)).2) else w p

lemma cnt_one (z : ℕ × ℕ) (w : Ω') (r : Fin 2) :
    (St rate z w 1).cnt r = 0 ∨ ((St rate z w 1).cnt r = 1 ∧ (St rate z w 1).resid r = gs w r 1) := by
  show (twoTypeKurtzStep rate (gs w) (ks w) (St rate z w 0)).cnt r = 0 ∨
    ((twoTypeKurtzStep rate (gs w) (ks w) (St rate z w 0)).cnt r = 1 ∧
      (twoTypeKurtzStep rate (gs w) (ks w) (St rate z w 0)).resid r = gs w r 1)
  rw [step_eq]
  split_ifs
  · left; rfl
  · simp only [moveS]
    by_cases hr : r = winS rate (St rate z w 0)
    · right; simp only [hr, if_true]; exact ⟨rfl, rfl⟩
    · left; simp only [hr, if_false]; rfl

lemma St_succ (z : ℕ × ℕ) (w : Ω') (j : ℕ) :
    St rate z w (j + 1) = shiftSt (St rate z w 1).time (St rate z w 1).cnt
      (St rate (St rate z w 1).pop (theta rate z w) j) := by
  induction j with
  | zero =>
    set s1 := St rate z w 1
    have : St rate s1.pop (theta rate z w) 0 =
        { time := 0, pop := s1.pop, cnt := fun _ => 0,
          resid := fun r => (theta rate z w (r, 0)).1 } := rfl
    rw [this]
    apply st_ext
    · simp [shiftSt]
    · rfl
    · funext r; simp [shiftSt]
    funext r
    simp only [shiftSt, theta]
    rcases cnt_one rate z w r with h | ⟨h1, h2⟩
    · simp [h]
      rfl
    · simp only [h1, if_true]
      exact h2
  | succ j ih =>
    show twoTypeKurtzStep rate (gs w) (ks w) (St rate z w (j + 1)) = _
    rw [ih]
    show _ = shiftSt _ _ (twoTypeKurtzStep rate (gs (theta rate z w)) (ks (theta rate z w)) _)
    apply step_shift
    · intro r n
      rcases cnt_one rate z w r with h | ⟨h1, _⟩
      · rw [h]; simp only [ks, theta, h, add_zero]
        simp only [show ((0 : ℕ) = 1) = False from by decide, if_false]
        split_ifs with hn
        · subst hn; rfl
        · rfl
      · rw [h1]; simp [ks, theta, h1]
    · intro r n
      rcases cnt_one rate z w r with h | ⟨h1, _⟩
      · rw [h]; simp [gs, theta, h]
      · rw [h1]; simp [gs, theta, h1]

/-- one step of the (population, driver) chain -/
noncomputable def Fch (x : (ℕ × ℕ) × Ω') : (ℕ × ℕ) × Ω' :=
  ((St rate x.1 x.2 1).pop, theta rate x.1 x.2)

noncomputable def chain (n : ℕ) (x : (ℕ × ℕ) × Ω') : (ℕ × ℕ) × Ω' := (Fch rate)^[n] x

lemma chain_rel (n : ℕ) : ∀ (z : ℕ × ℕ) (w : Ω') (i : ℕ),
    (St rate z w (n + i)).pop = (St rate (chain rate n (z, w)).1 (chain rate n (z, w)).2 i).pop ∧
    (St rate z w (n + i)).time =
      (St rate z w n).time + (St rate (chain rate n (z, w)).1 (chain rate n (z, w)).2 i).time := by
  induction n with
  | zero =>
    intro z w i
    have : (St rate z w 0).time = 0 := rfl
    simp [chain, this]
  | succ n ih =>
    intro z w i
    have hc : chain rate (n + 1) (z, w) = chain rate n ((St rate z w 1).pop, theta rate z w) := by
      simp only [chain, Function.iterate_succ_apply]; rfl
    rw [hc, show n + 1 + i = (n + i) + 1 by omega, St_succ rate z w (n + i), St_succ rate z w n]
    obtain ⟨h1, h2⟩ := ih (St rate z w 1).pop (theta rate z w) i
    refine ⟨h1, ?_⟩
    simp only [shiftSt]
    rw [h2, add_assoc]

lemma chain_succ (n : ℕ) (x : (ℕ × ℕ) × Ω') :
    chain rate (n + 1) x = Fch rate (chain rate n x) := by
  simp only [chain, Function.iterate_succ_apply']

lemma St_pop_chain (z : ℕ × ℕ) (w : Ω') (n : ℕ) :
    (St rate z w n).pop = (chain rate n (z, w)).1 := by
  exact (chain_rel rate n z w 0).1.trans rfl

lemma St_succ_chain (z : ℕ × ℕ) (w : Ω') (n : ℕ) :
    (St rate z w (n + 1)).pop = (St rate (chain rate n (z, w)).1 (chain rate n (z, w)).2 1).pop ∧
    (St rate z w (n + 1)).time =
      (St rate z w n).time + (St rate (chain rate n (z, w)).1 (chain rate n (z, w)).2 1).time :=
  chain_rel rate n z w 1

/-- first-step data: time and population after one event -/
noncomputable def fs (z : ℕ × ℕ) (w : Ω') : ℝ≥0∞ × (ℕ × ℕ) :=
  ((St rate z w 1).time, (St rate z w 1).pop)

abbrev Hist := ℕ → ℝ≥0∞ × (ℕ × ℕ)

noncomputable def hist (z₀ : ℕ × ℕ) (n : ℕ) (w : Ω') : Hist := fun i =>
  if i ≤ n then ((St rate z₀ w i).time, (St rate z₀ w i).pop) else (⊤, (St rate z₀ w n).pop)

def upd (n : ℕ) (h : Hist) (d : ℝ≥0∞ × (ℕ × ℕ)) : Hist := fun i =>
  if i ≤ n then h i else if i = n + 1 then ((h n).1 + d.1, d.2) else (⊤, d.2)

lemma hist_n (z₀ : ℕ × ℕ) (n : ℕ) (w : Ω') :
    hist rate z₀ n w n = ((St rate z₀ w n).time, (chain rate n (z₀, w)).1) := by
  simp [hist, St_pop_chain]

lemma hist_succ (z₀ : ℕ × ℕ) (n : ℕ) (w : Ω') :
    hist rate z₀ (n + 1) w =
      upd n (hist rate z₀ n w) (fs rate (hist rate z₀ n w n).2 (chain rate n (z₀, w)).2) := by
  funext i
  rw [hist_n]
  obtain ⟨h1, h2⟩ := St_succ_chain rate z₀ w n
  simp only [hist, upd, fs]
  by_cases hi : i ≤ n
  · simp [hi, show i ≤ n + 1 by omega]
  · by_cases hi' : i = n + 1
    · subst hi'; simp [h1, h2]
    · simp [hi, hi', show ¬ i ≤ n + 1 by omega, h1]

end K2a
end EthierKurtz
end PartD

section PartB
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace Finset
open scoped NNReal ENNReal Topology BigOperators

namespace EthierKurtz
namespace K2a

variable (rate : Fin 2 → ℝ)

lemma meas_sel {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι] {f : ι → α → β} (hf : ∀ i, Measurable (f i))
    {idx : α → ι} (hidx : Measurable idx) : Measurable (fun a => f (idx a) a) := by
  have : Measurable (fun p : α × ι => f p.2 p.1) := measurable_from_prod_countable_left hf
  exact this.comp (measurable_id.prodMk hidx)

/-- measurability of all fields of a family of states -/
def MS (F : Ω' → TwoTypeKurtzState) : Prop :=
  Measurable (fun w => (F w).time) ∧ Measurable (fun w => (F w).pop) ∧
    (∀ r, Measurable (fun w => (F w).cnt r)) ∧ ∀ r, Measurable (fun w => (F w).resid r)

lemma MS_step (F : Ω' → TwoTypeKurtzState) (hF : MS F) :
    MS (fun w => twoTypeKurtzStep rate (gs w) (ks w) (F w)) := by
  obtain ⟨ht, hp, hc, hr⟩ := hF
  have hlam : ∀ r, Measurable (fun w => lamS rate (F w) r) := fun r =>
    (Measurable.of_discrete (f := fun p : ℕ × ℕ => rate r * twoTypeKurtzCoord p r)).comp hp
  have hhold : ∀ r, Measurable (fun w => holdS rate (F w) r) := by
    intro r
    unfold holdS
    refine Measurable.ite (measurableSet_lt measurable_const (hlam r)) ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp ((hr r).div (hlam r))
  have hwin : Measurable (fun w => winS rate (F w)) := by
    unfold winS
    exact Measurable.ite (measurableSet_le (hhold 0) (hhold 1)) measurable_const measurable_const
  have hholdw : Measurable (fun w => holdS rate (F w) (winS rate (F w))) :=
    meas_sel (f := fun r w => holdS rate (F w) r) hhold hwin
  have hcond : MeasurableSet {w | holdS rate (F w) 0 = ⊤ ∧ holdS rate (F w) 1 = ⊤} :=
    (measurableSet_eq_fun (hhold 0) measurable_const).inter
      (measurableSet_eq_fun (hhold 1) measurable_const)
  have hcw : Measurable (fun w => (F w).cnt (winS rate (F w))) :=
    meas_sel (f := fun r w => (F w).cnt r) hc hwin
  have hoff : Measurable (fun w => ks w (winS rate (F w)) ((F w).cnt (winS rate (F w)))) := by
    have := meas_sel (f := fun (p : Fin 2 × ℕ) (w : Ω') => (w p).2)
      (fun p => (measurable_pi_apply p).snd) (hwin.prodMk hcw)
    exact this
  have key : ∀ (s : TwoTypeKurtzState) (g : Fin 2 → ℕ → ℝ) (k : Fin 2 → ℕ → ℕ × ℕ),
      twoTypeKurtzStep rate g k s = if holdS rate s 0 = ⊤ ∧ holdS rate s 1 = ⊤ then
        { s with time := ⊤ } else moveS rate g k s := fun s g k => step_eq rate g k s
  simp only [key]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [apply_ite TwoTypeKurtzState.time]
    refine Measurable.ite hcond measurable_const ?_
    simp only [moveS]
    exact ht.add hholdw
  · simp only [apply_ite TwoTypeKurtzState.pop]
    refine Measurable.ite hcond hp ?_
    simp only [moveS]
    refine Measurable.ite (measurableSet_eq_fun hwin measurable_const) ?_ ?_
    · exact ((Measurable.of_discrete (f := fun x : ℕ => x - 1)).comp hp.fst |>.add
        hoff.fst).prodMk (hp.snd.add hoff.snd)
    · exact (hp.fst.add hoff.fst).prodMk
        ((Measurable.of_discrete (f := fun x : ℕ => x - 1)).comp hp.snd |>.add hoff.snd)
  · intro r
    simp only [apply_ite (fun s : TwoTypeKurtzState => s.cnt r)]
    refine Measurable.ite hcond (hc r) ?_
    simp only [moveS]
    refine Measurable.ite (measurableSet_eq_fun measurable_const hwin) ?_ (hc r)
    exact (hc r).add_const 1
  · intro r
    simp only [apply_ite (fun s : TwoTypeKurtzState => s.resid r)]
    refine Measurable.ite hcond (hr r) ?_
    simp only [moveS]
    refine Measurable.ite (measurableSet_eq_fun measurable_const hwin) ?_ ?_
    · exact meas_sel (f := fun (n : ℕ) (w : Ω') => (w (r, n)).1)
        (fun n => (measurable_pi_apply _).fst) ((hc r).add_const 1)
    · exact (hr r).sub ((hlam r).mul (ENNReal.measurable_toReal.comp hholdw))

lemma MS_St (z : ℕ × ℕ) (j : ℕ) : MS (fun w => St rate z w j) := by
  induction j with
  | zero =>
    refine ⟨measurable_const, measurable_const, fun r => measurable_const, fun r => ?_⟩
    exact (measurable_pi_apply (r, 0)).fst
  | succ j ih => exact MS_step rate _ ih

lemma measurable_fs (z : ℕ × ℕ) : Measurable (fs rate z) :=
  (MS_St rate z 1).1.prodMk (MS_St rate z 1).2.1

lemma measurable_theta (z : ℕ × ℕ) : Measurable (theta rate z) := by
  apply measurable_pi_lambda
  intro p
  simp only [theta]
  refine Measurable.ite (measurableSet_eq_fun ((MS_St rate z 1).2.2.1 p.1) measurable_const)
    (measurable_pi_apply _) ?_
  refine Measurable.ite (by simp) ?_ (measurable_pi_apply _)
  exact ((MS_St rate z 1).2.2.2 p.1).prodMk (measurable_pi_apply _).snd

lemma measurable_hist (z₀ : ℕ × ℕ) (n : ℕ) : Measurable (hist rate z₀ n) := by
  apply measurable_pi_lambda
  intro i
  simp only [hist]
  split_ifs
  · exact (MS_St rate z₀ i).1.prodMk (MS_St rate z₀ i).2.1
  · exact measurable_const.prodMk (MS_St rate z₀ n).2.1

/-- the non-explosion event -/
def NEset (z₀ : ℕ × ℕ) : Set Ω' :=
  {w | ∀ u : ℝ≥0, ∃ j, (u : ℝ≥0∞) < (St rate z₀ w j).time}

lemma NEset_eq (z₀ : ℕ × ℕ) :
    NEset rate z₀ = ⋂ m : ℕ, ⋃ j : ℕ, {w | ((m : ℝ≥0) : ℝ≥0∞) < (St rate z₀ w j).time} := by
  ext w
  simp only [NEset, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
  constructor
  · intro h m; exact h m
  · intro h u
    obtain ⟨j, hj⟩ := h ⌈(u : ℝ)⌉₊
    refine ⟨j, lt_of_le_of_lt ?_ hj⟩
    have : u ≤ ((⌈(u : ℝ)⌉₊ : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]; push_cast; exact Nat.le_ceil _
    exact_mod_cast this

lemma measurableSet_NEset (z₀ : ℕ × ℕ) : MeasurableSet (NEset rate z₀) := by
  rw [NEset_eq]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun j =>
    measurableSet_lt measurable_const (MS_St rate z₀ j).1

lemma measurable_path (z₀ : ℕ × ℕ) :
    Measurable (fun p : ℝ≥0 × Ω' => twoTypeKurtzPath z₀ rate (gs p.2) (ks p.2) p.1) := by
  apply measurable_to_countable'
  intro y
  have hset : (fun p : ℝ≥0 × Ω' => twoTypeKurtzPath z₀ rate (gs p.2) (ks p.2) p.1) ⁻¹' {y} =
      ({p : ℝ≥0 × Ω' | p.2 ∉ NEset rate z₀} ∩ {_p | z₀ = y}) ∪
      ⋃ j : ℕ, {p : ℝ≥0 × Ω' | p.2 ∈ NEset rate z₀ ∧ (St rate z₀ p.2 j).time ≤ p.1 ∧
        (p.1 : ℝ≥0∞) < (St rate z₀ p.2 (j + 1)).time ∧ (St rate z₀ p.2 j).pop = y} := by
    ext ⟨t, w⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iUnion]
    by_cases hw : w ∈ NEset rate z₀
    · have hNE : ∀ u : ℝ≥0, ∃ j, (u : ℝ≥0∞) < (twoTypeKurtzState z₀ rate (gs w) (ks w) j).time := hw
      simp only [hw, not_true_eq_false, false_and, false_or, true_and]
      constructor
      · intro h
        obtain ⟨j, h1, h2⟩ := exists_bracket _ rfl hNE t
        refine ⟨j, h1, h2, ?_⟩
        rw [← h, path_eq_of rate (gs w) (ks w) z₀ hNE t j h1 h2]
      · rintro ⟨j, h1, h2, h3⟩
        rw [path_eq_of rate (gs w) (ks w) z₀ hNE t j h1 h2, h3]
    · have : twoTypeKurtzPath z₀ rate (gs w) (ks w) t = z₀ := by
        unfold twoTypeKurtzPath; exact dif_neg hw
      simp [hw, this]
  rw [hset]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun j => ?_)
  · exact ((measurableSet_NEset rate z₀).compl.preimage measurable_snd).inter
      (MeasurableSet.const _)
  · refine ((measurableSet_NEset rate z₀).preimage measurable_snd).inter
      ((measurableSet_le ((MS_St rate z₀ j).1.comp measurable_snd)
        (measurable_coe_nnreal_ennreal.comp measurable_fst)).inter
      ((measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst)
        ((MS_St rate z₀ (j + 1)).1.comp measurable_snd)).inter ?_))
    exact (measurableSet_eq_fun ((MS_St rate z₀ j).2.1.comp measurable_snd) measurable_const)

end K2a
end EthierKurtz
end PartB

section PartE
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace Finset
open scoped NNReal ENNReal Topology BigOperators

namespace EthierKurtz
namespace K2a

section gen
variable (ρ : Fin 2 → Measure (ℕ × ℕ)) [hρ : ∀ i, IsProbabilityMeasure (ρ i)]

lemma map_update_muD (p : Fin 2 × ℕ) :
    ((muD ρ).prod (nuR ρ p.1)).map (fun q : Ω' × (ℝ × (ℕ × ℕ)) => Function.update q.1 p q.2)
      = muD ρ := by
  classical
  have hmeas : Measurable (fun q : Ω' × (ℝ × (ℕ × ℕ)) => Function.update q.1 p q.2) :=
    measurable_update'
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply hmeas (MeasurableSet.pi (Finset.countable_toSet s) (fun i _ => ht i))]
  have hset : (fun q : Ω' × (ℝ × (ℕ × ℕ)) => Function.update q.1 p q.2) ⁻¹' (Set.pi (↑s) t) =
      (Set.pi (↑(s.erase p)) t) ×ˢ {y | p ∈ s → y ∈ t p} := by
    ext ⟨w, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase,
      Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨fun i ⟨hip, his⟩ => ?_, fun hps => ?_⟩
      · have := h i his; rwa [Function.update_of_ne hip] at this
      · have := h p hps; rwa [Function.update_self] at this
    · rintro ⟨h1, h2⟩ i his
      by_cases hip : i = p
      · subst hip; rw [Function.update_self]; exact h2 his
      · rw [Function.update_of_ne hip]; exact h1 i ⟨hip, his⟩
  rw [hset, Measure.prod_prod]
  unfold muD
  rw [Measure.infinitePi_pi _ (fun i _ => ht i)]
  by_cases hps : p ∈ s
  · rw [show {y | p ∈ s → y ∈ t p} = t p by ext; simp [hps]]
    exact Finset.prod_erase_mul s (fun i => nuR ρ i.1 (t i)) hps
  · rw [show {y | p ∈ s → y ∈ t p} = Set.univ by ext; simp [hps], measure_univ, mul_one,
      Finset.erase_eq_of_notMem hps]

lemma update_rep (p : Fin 2 × ℕ) (F : Ω' → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ w, F w ∂(muD ρ) = ∫⁻ w, ∫⁻ y, F (Function.update w p y) ∂(nuR ρ p.1) ∂(muD ρ) := by
  classical
  have hmeas : Measurable (fun q : Ω' × (ℝ × (ℕ × ℕ)) => Function.update q.1 p q.2) :=
    measurable_update'
  conv_lhs => rw [← map_update_muD ρ p]
  rw [lintegral_map hF hmeas]
  exact lintegral_prod (fun q : Ω' × (ℝ × (ℕ × ℕ)) => F (Function.update q.1 p q.2))
    (hF.comp hmeas).aemeasurable

lemma reindex_rep (f : Fin 2 × ℕ → Fin 2 × ℕ) (hf : Function.Injective f)
    (hf1 : ∀ p, (f p).1 = p.1) (F : Ω' → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ w, F (fun p => w (f p)) ∂(muD ρ) = ∫⁻ w, F w ∂(muD ρ) := by
  have hmeas : Measurable (fun (w : Ω') (p : Fin 2 × ℕ) => w (f p)) :=
    measurable_pi_lambda _ fun p => measurable_pi_apply _
  have hmap : (muD ρ).map (fun (w : Ω') (p : Fin 2 × ℕ) => w (f p)) = muD ρ := by
    unfold muD
    rw [Measure.map_infinitePi_infinitePi_of_inj hf]
    simp only [hf1]
  rw [← lintegral_map hF hmeas, hmap]

end gen

/-! ## one-dimensional exponential computations -/

lemma expMeasure_eq : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl

lemma measurable_pdf : Measurable (exponentialPDF 1) :=
  (measurable_exponentialPDFReal 1).ennreal_ofReal

lemma expPDF_eq (x : ℝ) : exponentialPDF 1 x =
    if 0 ≤ x then ENNReal.ofReal (Real.exp (-x)) else 0 := by
  rw [exponentialPDF_eq]
  split_ifs <;> simp

lemma expMeasure_singleton (c : ℝ) : expMeasure 1 {c} = 0 := by
  rw [expMeasure_eq]
  exact withDensity_absolutelyContinuous _ _ (Real.volume_singleton)

/-- memorylessness, strict version -/
lemma ml_lt_1d (c : ℝ) (hc : 0 ≤ c) (H : ℝ → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ e, (if c < e then H (e - c) else 0) ∂(expMeasure 1) =
      ENNReal.ofReal (Real.exp (-c)) * ∫⁻ e, H e ∂(expMeasure 1) := by
  rw [expMeasure_eq]
  have hm : Measurable (fun e : ℝ => if c < e then H (e - c) else 0) :=
    Measurable.ite measurableSet_Ioi (hH.comp (measurable_id.sub_const c)) measurable_const
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_pdf hm,
    lintegral_withDensity_eq_lintegral_mul _ measurable_pdf hH]
  have := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun e => exponentialPDF 1 e * (if c < e then H (e - c) else 0)) c
  simp only [Pi.mul_apply] at this ⊢
  rw [← this, ← lintegral_const_mul _
    (show Measurable (fun a => exponentialPDF 1 a * H a) from measurable_pdf.mul hH)]
  apply lintegral_congr_ae
  have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [h0] with x hx
  simp only [add_sub_cancel_right, lt_add_iff_pos_left]
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · simp only [not_lt.2 hneg.le, if_false, mul_zero]
    rw [exponentialPDF_of_neg hneg, zero_mul, mul_zero]
  · simp only [hpos, if_true]
    rw [expPDF_eq, expPDF_eq, if_pos (by linarith), if_pos hpos.le, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3; ring

lemma ae_ne_expMeasure (c : ℝ) : ∀ᵐ e ∂(expMeasure 1), e ≠ c := by
  rw [ae_iff]; simpa using expMeasure_singleton c

lemma ae_pos_expMeasure : ∀ᵐ e ∂(expMeasure 1), 0 < e := by
  rw [ae_iff]; simp only [not_lt]; exact expMeasure_Iic_zero

/-- Laplace transform of Exp(1) -/
lemma laplace_exp (β : ℝ) (hβ : 0 ≤ β) :
    ∫⁻ e, ENNReal.ofReal (Real.exp (-(β * e))) ∂(expMeasure 1) = ENNReal.ofReal (1 / (1 + β)) := by
  rw [expMeasure_eq, lintegral_withDensity_eq_lintegral_mul _
    measurable_pdf (by fun_prop)]
  have : ∀ e, (exponentialPDF 1 * fun e => ENNReal.ofReal (Real.exp (-(β * e)))) e =
      (Set.Ici (0 : ℝ)).indicator (fun e => ENNReal.ofReal (Real.exp ((-(1 + β)) * e))) e := by
    intro e
    simp only [Pi.mul_apply, Set.indicator, Set.mem_Ici]
    rw [expPDF_eq]
    split_ifs
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    · simp
  simp_rw [this]
  rw [lintegral_indicator measurableSet_Ici, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by linarith) 0]
    congr 1
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq]
  · exact (integrableOn_Ici_iff_integrableOn_Ioi).2
      (exp_neg_integrableOn_Ioi 0 (show 0 < 1 + β by linarith))
  · exact Eventually.of_forall fun _ => (Real.exp_pos _).le

section nu
variable (ρ : Fin 2 → Measure (ℕ × ℕ)) [hρ : ∀ i, IsProbabilityMeasure (ρ i)]

lemma nu_ae_fst (r : Fin 2) (P : ℝ → Prop) (hP : ∀ᵐ e ∂(expMeasure 1), P e) :
    ∀ᵐ y ∂(nuR ρ r), P y.1 := by
  apply ae_of_ae_map measurable_fst.aemeasurable
  unfold nuR
  rw [Measure.map_fst_prod, measure_univ, one_smul]
  exact hP

lemma ml_lt_nu (r : Fin 2) (c : ℝ) (hc : 0 ≤ c) (Φ : ℝ × (ℕ × ℕ) → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ y, (if c < y.1 then Φ (y.1 - c, y.2) else 0) ∂(nuR ρ r) =
      ENNReal.ofReal (Real.exp (-c)) * ∫⁻ y, Φ y ∂(nuR ρ r) := by
  unfold nuR
  have hH : Measurable (fun e => ∫⁻ k, Φ (e, k) ∂(ρ r)) := hΦ.lintegral_prod_right'
  rw [lintegral_prod _ ?_, lintegral_prod _ hΦ.aemeasurable]
  · rw [← ml_lt_1d c hc _ hH]
    congr 1; funext e
    split_ifs <;> simp
  · refine Measurable.aemeasurable ?_
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (hΦ.comp ((measurable_fst.sub_const c).prodMk measurable_snd)) measurable_const

/-- holding time of a clock with residual `e` and rate `l` -/
noncomputable def hld (l e : ℝ) : ℝ≥0∞ := if 0 < l then ENNReal.ofReal (e / l) else ⊤

lemma gl_aux (rl : Fin 2) (lw ll : ℝ) (hlw : 0 < lw) (hll : 0 ≤ ll) (yw : ℝ × (ℕ × ℕ))
    (hyw : 0 < yw.1) (Φ : ℝ × (ℕ × ℕ) → ℝ≥0∞) (hΦ : Measurable Φ) (le : Bool) :
    ∫⁻ yl, (if (if le then hld lw yw.1 ≤ hld ll yl.1 else hld lw yw.1 < hld ll yl.1) then
        Φ (yl.1 - ll * (hld lw yw.1).toReal, yl.2) else 0) ∂(nuR ρ rl)
      = ENNReal.ofReal (Real.exp (-(ll * (hld lw yw.1).toReal))) * ∫⁻ y, Φ y ∂(nuR ρ rl) := by
  have hd : hld lw yw.1 = ENNReal.ofReal (yw.1 / lw) := by simp [hld, hlw]
  have hdpos : 0 < yw.1 / lw := div_pos hyw hlw
  rw [hd, ENNReal.toReal_ofReal hdpos.le]
  rcases hll.lt_or_eq with hl | hl
  · rw [← ml_lt_nu ρ rl (ll * (yw.1 / lw)) (by positivity) Φ hΦ]
    apply lintegral_congr_ae
    filter_upwards [nu_ae_fst ρ rl _ ae_pos_expMeasure,
      nu_ae_fst ρ rl _ (ae_ne_expMeasure (ll * (yw.1 / lw)))] with y hy1 hy2
    have hh : hld ll y.1 = ENNReal.ofReal (y.1 / ll) := by simp [hld, hl]
    have key : (ENNReal.ofReal (yw.1 / lw) < hld ll y.1 ↔ ll * (yw.1 / lw) < y.1) ∧
        (ENNReal.ofReal (yw.1 / lw) ≤ hld ll y.1 ↔ ll * (yw.1 / lw) < y.1) := by
      rw [hh, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hdpos.le,
        ENNReal.ofReal_le_ofReal_iff (div_nonneg hy1.le hl.le), lt_div_iff₀ hl, le_div_iff₀ hl]
      constructor
      · rw [mul_comm]
      · rw [mul_comm]; exact ⟨fun h => lt_of_le_of_ne h (Ne.symm hy2), le_of_lt⟩
    cases le
    · simp only [Bool.false_eq_true, if_false]
      rw [if_congr key.1 rfl rfl]
    · simp only [if_true]
      rw [if_congr key.2 rfl rfl]
  · subst hl
    have : hld 0 = fun _ => ⊤ := by funext e; simp [hld]
    simp only [this, le_top, ENNReal.ofReal_lt_top, if_true, zero_mul, sub_zero, neg_zero,
      Real.exp_zero, ENNReal.ofReal_one, one_mul, Prod.mk.eta]
    cases le <;> simp

/-- competing exponential clocks: the loser's residual is a fresh `ν`-variable -/
lemma gl (rw rl : Fin 2) (lw ll : ℝ) (hlw : 0 < lw) (hll : 0 ≤ ll)
    (Φ : (ℝ × (ℕ × ℕ)) × (ℝ × (ℕ × ℕ)) → ℝ≥0∞) (hΦ : Measurable Φ) (le : Bool) :
    ∫⁻ yw, ∫⁻ yl,
      (if (if le then hld lw yw.1 ≤ hld ll yl.1 else hld lw yw.1 < hld ll yl.1) then
        Φ (yw, (yl.1 - ll * (hld lw yw.1).toReal, yl.2)) else 0) ∂(nuR ρ rl) ∂(nuR ρ rw)
      = ∫⁻ yw, ENNReal.ofReal (Real.exp (-(ll * (hld lw yw.1).toReal))) *
          ∫⁻ y, Φ (yw, y) ∂(nuR ρ rl) ∂(nuR ρ rw) := by
  apply lintegral_congr_ae
  filter_upwards [nu_ae_fst ρ rw _ ae_pos_expMeasure] with yw hyw
  exact gl_aux ρ rl lw ll hlw hll yw hyw (fun y => Φ (yw, y)) (hΦ.comp measurable_prodMk_left) le

end nu

end K2a
end EthierKurtz
end PartE

section PartE2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace Finset
open scoped NNReal ENNReal Topology BigOperators

namespace EthierKurtz
namespace K2a

variable (rate : Fin 2 → ℝ)

noncomputable def lz (z : ℕ × ℕ) (r : Fin 2) : ℝ := rate r * twoTypeKurtzCoord z r

def nxt (z : ℕ × ℕ) (r : Fin 2) (k : ℕ × ℕ) : ℕ × ℕ :=
  if r = 0 then (z.1 - 1 + k.1, z.2 + k.2) else (z.1 + k.1, z.2 - 1 + k.2)

def shiftRow (w : Fin 2) (x : Ω') : Ω' := fun p => if p.1 = w then x (p.1, p.2 + 1) else x p

noncomputable def U (x : Ω') (y0 y1 : ℝ × (ℕ × ℕ)) : Ω' :=
  Function.update (Function.update x (0, 0) y0) (1, 0) y1

lemma U_00 (x : Ω') (y0 y1 : ℝ × (ℕ × ℕ)) : U x y0 y1 (0, 0) = y0 := by
  simp [U, Function.update_of_ne (show ((0 : Fin 2), 0) ≠ ((1 : Fin 2), 0) by decide)]

lemma U_10 (x : Ω') (y0 y1 : ℝ × (ℕ × ℕ)) : U x y0 y1 (1, 0) = y1 := by simp [U]

lemma U_succ (x : Ω') (y0 y1 : ℝ × (ℕ × ℕ)) (r : Fin 2) (i : ℕ) :
    U x y0 y1 (r, i + 1) = x (r, i + 1) := by
  simp [U, Function.update_of_ne (show (r, i + 1) ≠ ((1 : Fin 2), 0) by simp),
    Function.update_of_ne (show (r, i + 1) ≠ ((0 : Fin 2), 0) by simp)]

lemma holdS_St0 (z : ℕ × ℕ) (x : Ω') (r : Fin 2) :
    holdS rate (St rate z x 0) r = hld (lz rate z r) (x (r, 0)).1 := rfl

lemma hld_ne_top {l e : ℝ} (hl : 0 < l) : hld l e ≠ ⊤ := by simp [hld, hl]

lemma hld_zero (e : ℝ) : hld 0 e = ⊤ := by simp [hld]

lemma lz_nonneg (hrate : ∀ i, 0 < rate i) (z : ℕ × ℕ) (r : Fin 2) : 0 ≤ lz rate z r :=
  mul_nonneg (hrate r).le (coord_nonneg _ _)

/-- explicit form of the first step and of the shifted driver -/
lemma fs_theta_U (hrate : ∀ i, 0 < rate i) (z : ℕ × ℕ)
    (hz : 0 < lz rate z 0 ∨ 0 < lz rate z 1) (x : Ω') (y0 y1 : ℝ × (ℕ × ℕ)) :
    (fs rate z (U x y0 y1), theta rate z (U x y0 y1)) =
      if hld (lz rate z 0) y0.1 ≤ hld (lz rate z 1) y1.1 then
        ((hld (lz rate z 0) y0.1, nxt z 0 y0.2), Function.update (shiftRow 0 x) (1, 0)
          (y1.1 - lz rate z 1 * (hld (lz rate z 0) y0.1).toReal, y1.2))
      else
        ((hld (lz rate z 1) y1.1, nxt z 1 y1.2), Function.update (shiftRow 1 x) (0, 0)
          (y0.1 - lz rate z 0 * (hld (lz rate z 1) y1.1).toReal, y0.2)) := by
  have hS1 : St rate z (U x y0 y1) 1 = moveS rate (gs (U x y0 y1)) (ks (U x y0 y1))
      (St rate z (U x y0 y1) 0) := by
    show twoTypeKurtzStep _ _ _ _ = _
    rw [step_eq, if_neg]
    rw [holdS_St0, holdS_St0]
    rintro ⟨h0, h1⟩
    rcases hz with h | h
    · exact hld_ne_top h h0
    · exact hld_ne_top h h1
  have hh0 : holdS rate (St rate z (U x y0 y1) 0) 0 = hld (lz rate z 0) y0.1 := by
    rw [holdS_St0, U_00]
  have hh1 : holdS rate (St rate z (U x y0 y1) 0) 1 = hld (lz rate z 1) y1.1 := by
    rw [holdS_St0, U_10]
  have hwin : winS rate (St rate z (U x y0 y1) 0) =
      if hld (lz rate z 0) y0.1 ≤ hld (lz rate z 1) y1.1 then 0 else 1 := by
    simp only [winS, hh0, hh1]
  have hlam : ∀ r, lamS rate (St rate z (U x y0 y1) 0) r = lz rate z r := fun r => rfl
  set X := U x y0 y1 with hX
  set W := winS rate (St rate z X 0) with hW
  have hcnt : ∀ r, (St rate z X 1).cnt r = if r = W then 1 else 0 := by
    intro r; rw [hS1]; simp only [moveS]; rfl
  have hres : ∀ r, r ≠ W → (St rate z X 1).resid r =
      (X (r, 0)).1 - lz rate z r * (holdS rate (St rate z X 0) W).toReal := by
    intro r hr; rw [hS1]; simp only [moveS, ← hW]; rw [if_neg hr]; rfl
  have htheta : ∀ p : Fin 2 × ℕ, theta rate z X p = if p.1 = W then X (p.1, p.2 + 1)
      else if p.2 = 0 then ((X (p.1, 0)).1 - lz rate z p.1 * (holdS rate (St rate z X 0) W).toReal,
        (X (p.1, 0)).2) else X p := by
    intro p
    simp only [theta, hcnt]
    by_cases hp : p.1 = W
    · simp [hp]
    · simp only [hp, if_false, show ((0 : ℕ) = 1) = False from by decide]
      split_ifs with h2
      · rw [hres p.1 hp]
      · rfl
  have hfs : fs rate z X = ((St rate z X 0).time + holdS rate (St rate z X 0) W,
      if W = 0 then (z.1 - 1 + (X (W, 0)).2.1, z.2 + (X (W, 0)).2.2)
      else (z.1 + (X (W, 0)).2.1, z.2 - 1 + (X (W, 0)).2.2)) := by
    simp only [fs, hS1, moveS]; rfl
  have ht0 : (St rate z X 0).time = 0 := rfl
  have hX00 : X (0, 0) = y0 := U_00 x y0 y1
  have hX10 : X (1, 0) = y1 := U_10 x y0 y1
  have hXs : ∀ r i, X (r, i + 1) = x (r, i + 1) := U_succ x y0 y1
  rw [hfs, ht0, zero_add]
  by_cases hc : hld (lz rate z 0) y0.1 ≤ hld (lz rate z 1) y1.1
  · have hW0 : W = 0 := by rw [hwin, if_pos hc]
    rw [if_pos hc]
    simp only [hW0, if_true, hX00, hh0, Prod.mk.injEq]
    refine ⟨⟨trivial, rfl⟩, ?_⟩
    funext ⟨r, i⟩
    rw [htheta, hW0]
    fin_cases r
    · simp [shiftRow, hXs]
    · rcases i with _ | i
      · simp [hX10, hh0]
      · simp [shiftRow, hXs]
  · have hW1 : W = 1 := by rw [hwin, if_neg hc]
    rw [if_neg hc]
    simp only [hW1, show ((1 : Fin 2) = 0) = False from by decide, if_false, hX10, hh1,
      Prod.mk.injEq]
    refine ⟨⟨trivial, rfl⟩, ?_⟩
    funext ⟨r, i⟩
    rw [htheta, hW1]
    fin_cases r
    · rcases i with _ | i
      · simp [hX00, hh1]
      · simp [shiftRow, hXs]
    · simp [shiftRow, hXs]

lemma measurable_hld (l : ℝ) : Measurable (fun e : ℝ => hld l e) := by
  unfold hld; split_ifs
  · exact ENNReal.measurable_ofReal.comp (measurable_id.div_const l)
  · exact measurable_const

lemma measurable_shiftRow (w : Fin 2) : Measurable (shiftRow w) := by
  apply measurable_pi_lambda; intro p; unfold shiftRow; split_ifs <;> exact measurable_pi_apply _

lemma measurable_U : Measurable (fun q : Ω' × (ℝ × (ℕ × ℕ)) × (ℝ × (ℕ × ℕ)) => U q.1 q.2.1 q.2.2) := by
  classical
  unfold U
  have h1 : Measurable (fun q : Ω' × (ℝ × (ℕ × ℕ)) × (ℝ × (ℕ × ℕ)) =>
      Function.update q.1 (0, 0) q.2.1) :=
    (measurable_update' (a := ((0 : Fin 2), 0))).comp (measurable_fst.prodMk measurable_snd.fst)
  exact (measurable_update' (a := ((1 : Fin 2), 0))).comp (h1.prodMk measurable_snd.snd)

section key
variable (ρ : Fin 2 → Measure (ℕ × ℕ)) [hρ : ∀ i, IsProbabilityMeasure (ρ i)]

lemma rep2 (F : Ω' → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ w, F w ∂(muD ρ) =
      ∫⁻ y0, ∫⁻ y1, ∫⁻ w, F (U w y0 y1) ∂(muD ρ) ∂(nuR ρ 1) ∂(nuR ρ 0) := by
  classical
  have hm1 : Measurable (fun q : Ω' × (ℝ × (ℕ × ℕ)) => F (Function.update q.1 (1, 0) q.2)) :=
    hF.comp measurable_update'
  rw [update_rep ρ (1, 0) F hF]
  have hG : Measurable (fun w : Ω' => ∫⁻ y1, F (Function.update w (1, 0) y1) ∂(nuR ρ 1)) :=
    hm1.lintegral_prod_right'
  rw [update_rep ρ (0, 0) _ hG]
  have hFU : Measurable (fun q : Ω' × (ℝ × (ℕ × ℕ)) × (ℝ × (ℕ × ℕ)) => F (U q.1 q.2.1 q.2.2)) :=
    hF.comp measurable_U
  -- swap integrals
  rw [lintegral_lintegral_swap]
  · congr 1; funext y0
    rw [lintegral_lintegral_swap]
    · rfl
    · exact (hFU.comp ((measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).aemeasurable
  · refine Measurable.aemeasurable ?_
    have : Measurable (fun q : (Ω' × (ℝ × (ℕ × ℕ))) × (ℝ × (ℕ × ℕ)) =>
        F (U q.1.1 q.1.2 q.2)) :=
      hFU.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact this.lintegral_prod_right'

lemma shift_rep (w l : Fin 2) (hwl : w ≠ l) (G : Ω' → ℝ≥0∞) (hG : Measurable G)
    (y : ℝ × (ℕ × ℕ)) :
    ∫⁻ x, G (Function.update (shiftRow w x) (l, 0) y) ∂(muD ρ) =
      ∫⁻ x, G (Function.update x (l, 0) y) ∂(muD ρ) := by
  classical
  have := reindex_rep ρ (fun p => if p.1 = w then (p.1, p.2 + 1) else p) ?_ ?_
    (fun x => G (Function.update x (l, 0) y)) (hG.comp (measurable_update_left))
  · rw [← this]
    congr 1; funext x
    congr 2; funext p
    unfold shiftRow; split_ifs <;> rfl
  · intro p q hpq
    simp only at hpq
    split_ifs at hpq with h1 h2 h2
    · ext
      · rw [h1, h2]
      · have := congrArg Prod.snd hpq; simpa using this
    · exfalso; apply h2; have := congrArg Prod.fst hpq; simp at this; rw [← this, h1]
    · exfalso; apply h1; have := congrArg Prod.fst hpq; simp at this; rw [this, h2]
    · exact hpq
  · intro p; split_ifs <;> rfl

lemma back_rep (p : Fin 2 × ℕ) (G : Ω' → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ y, ∫⁻ x, G (Function.update x p y) ∂(muD ρ) ∂(nuR ρ p.1) = ∫⁻ x, G x ∂(muD ρ) := by
  classical
  rw [update_rep ρ p G hG, lintegral_lintegral_swap]
  exact (show Measurable (fun q : (ℝ × (ℕ × ℕ)) × Ω' => G (Function.update q.2 p q.1)) from
    hG.comp (measurable_update'.comp measurable_swap)).aemeasurable

lemma measurable_nxt (z : ℕ × ℕ) (r : Fin 2) : Measurable (nxt z r) := Measurable.of_discrete

/-- the key formula for one event -/
lemma key_formula (hrate : ∀ i, 0 < rate i) (z : ℕ × ℕ)
    (hz : 0 < lz rate z 0 ∨ 0 < lz rate z 1)
    (ψ : (ℝ≥0∞ × (ℕ × ℕ)) × Ω' → ℝ≥0∞) (hψ : Measurable ψ) :
    ∫⁻ x, ψ (fs rate z x, theta rate z x) ∂(muD ρ) =
      (if 0 < lz rate z 0 then ∫⁻ y0, ENNReal.ofReal (Real.exp (-(lz rate z 1 *
          (hld (lz rate z 0) y0.1).toReal))) *
          ∫⁻ x, ψ ((hld (lz rate z 0) y0.1, nxt z 0 y0.2), x) ∂(muD ρ) ∂(nuR ρ 0) else 0) +
      (if 0 < lz rate z 1 then ∫⁻ y1, ENNReal.ofReal (Real.exp (-(lz rate z 0 *
          (hld (lz rate z 1) y1.1).toReal))) *
          ∫⁻ x, ψ ((hld (lz rate z 1) y1.1, nxt z 1 y1.2), x) ∂(muD ρ) ∂(nuR ρ 1) else 0) := by
  classical
  set l0 := lz rate z 0
  set l1 := lz rate z 1
  have hl0 : 0 ≤ l0 := lz_nonneg rate hrate z 0
  have hl1 : 0 ≤ l1 := lz_nonneg rate hrate z 1
  -- the two pieces
  set Ψ1 : (ℝ≥0∞ × (ℕ × ℕ)) → (ℝ × (ℕ × ℕ)) → ℝ≥0∞ :=
    fun a y => ∫⁻ x, ψ (a, Function.update x (1, 0) y) ∂(muD ρ) with hΨ1
  set Ψ0 : (ℝ≥0∞ × (ℕ × ℕ)) → (ℝ × (ℕ × ℕ)) → ℝ≥0∞ :=
    fun a y => ∫⁻ x, ψ (a, Function.update x (0, 0) y) ∂(muD ρ) with hΨ0
  have hmΨ1 : Measurable (fun q : (ℝ≥0∞ × (ℕ × ℕ)) × (ℝ × (ℕ × ℕ)) => Ψ1 q.1 q.2) := by
    have : Measurable (fun q : ((ℝ≥0∞ × (ℕ × ℕ)) × (ℝ × (ℕ × ℕ))) × Ω' =>
        ψ (q.1.1, Function.update q.2 (1, 0) q.1.2)) :=
      hψ.comp (measurable_fst.fst.prodMk (measurable_update'.comp (measurable_snd.prodMk
        measurable_fst.snd)))
    exact this.lintegral_prod_right'
  have hmΨ0 : Measurable (fun q : (ℝ≥0∞ × (ℕ × ℕ)) × (ℝ × (ℕ × ℕ)) => Ψ0 q.1 q.2) := by
    have : Measurable (fun q : ((ℝ≥0∞ × (ℕ × ℕ)) × (ℝ × (ℕ × ℕ))) × Ω' =>
        ψ (q.1.1, Function.update q.2 (0, 0) q.1.2)) :=
      hψ.comp (measurable_fst.fst.prodMk (measurable_update'.comp (measurable_snd.prodMk
        measurable_fst.snd)))
    exact this.lintegral_prod_right'
  have hinner : ∀ y0 y1 : ℝ × (ℕ × ℕ), ∫⁻ x, ψ (fs rate z (U x y0 y1), theta rate z (U x y0 y1))
      ∂(muD ρ) = (if hld l0 y0.1 ≤ hld l1 y1.1 then
        Ψ1 (hld l0 y0.1, nxt z 0 y0.2) (y1.1 - l1 * (hld l0 y0.1).toReal, y1.2) else 0) +
      (if hld l1 y1.1 < hld l0 y0.1 then
        Ψ0 (hld l1 y1.1, nxt z 1 y1.2) (y0.1 - l0 * (hld l1 y1.1).toReal, y0.2) else 0) := by
    intro y0 y1
    have hpt : ∀ x, ψ (fs rate z (U x y0 y1), theta rate z (U x y0 y1)) =
        if hld l0 y0.1 ≤ hld l1 y1.1 then ψ ((hld l0 y0.1, nxt z 0 y0.2), Function.update
          (shiftRow 0 x) (1, 0) (y1.1 - l1 * (hld l0 y0.1).toReal, y1.2))
        else ψ ((hld l1 y1.1, nxt z 1 y1.2), Function.update (shiftRow 1 x) (0, 0)
          (y0.1 - l0 * (hld l1 y1.1).toReal, y0.2)) := by
      intro x
      rw [fs_theta_U rate hrate z hz x y0 y1]
      split_ifs <;> rfl
    simp_rw [hpt]
    by_cases hc : hld l0 y0.1 ≤ hld l1 y1.1
    · simp only [hc, if_true, not_lt.2 hc, if_false, add_zero]
      exact shift_rep ρ 0 1 (by decide) _ (hψ.comp measurable_prodMk_left) _
    · simp only [hc, if_false, not_le.1 hc, if_true, zero_add]
      exact shift_rep ρ 1 0 (by decide) _ (hψ.comp measurable_prodMk_left) _
  rw [rep2 ρ (fun x => ψ (fs rate z x, theta rate z x))
    (hψ.comp ((measurable_fs rate z).prodMk (measurable_theta rate z)))]
  simp_rw [hinner]
  have hmc1 : MeasurableSet {q : (ℝ × (ℕ × ℕ)) × (ℝ × (ℕ × ℕ)) | hld l0 q.1.1 ≤ hld l1 q.2.1} :=
    measurableSet_le ((measurable_hld l0).comp measurable_fst.fst)
      ((measurable_hld l1).comp measurable_snd.fst)
  have hmc2 : MeasurableSet {q : (ℝ × (ℕ × ℕ)) × (ℝ × (ℕ × ℕ)) | hld l1 q.2.1 < hld l0 q.1.1} :=
    measurableSet_lt ((measurable_hld l1).comp measurable_snd.fst)
      ((measurable_hld l0).comp measurable_fst.fst)
  have hT1 : Measurable (fun q : (ℝ × (ℕ × ℕ)) × (ℝ × (ℕ × ℕ)) =>
      if hld l0 q.1.1 ≤ hld l1 q.2.1 then
        Ψ1 (hld l0 q.1.1, nxt z 0 q.1.2) (q.2.1 - l1 * (hld l0 q.1.1).toReal, q.2.2) else 0) := by
    refine Measurable.ite hmc1 ?_ measurable_const
    exact hmΨ1.comp ((((measurable_hld l0).comp measurable_fst.fst).prodMk
      ((measurable_nxt z 0).comp measurable_fst.snd)).prodMk
      ((measurable_snd.fst.sub (measurable_const.mul
        (ENNReal.measurable_toReal.comp ((measurable_hld l0).comp measurable_fst.fst)))).prodMk
        measurable_snd.snd))
  have hT2 : Measurable (fun q : (ℝ × (ℕ × ℕ)) × (ℝ × (ℕ × ℕ)) =>
      if hld l1 q.2.1 < hld l0 q.1.1 then
        Ψ0 (hld l1 q.2.1, nxt z 1 q.2.2) (q.1.1 - l0 * (hld l1 q.2.1).toReal, q.1.2) else 0) := by
    refine Measurable.ite hmc2 ?_ measurable_const
    exact hmΨ0.comp ((((measurable_hld l1).comp measurable_snd.fst).prodMk
      ((measurable_nxt z 1).comp measurable_snd.snd)).prodMk
      ((measurable_fst.fst.sub (measurable_const.mul
        (ENNReal.measurable_toReal.comp ((measurable_hld l1).comp measurable_snd.fst)))).prodMk
        measurable_fst.snd))
  rw [show (fun y0 : ℝ × (ℕ × ℕ) => ∫⁻ y1, ((if hld l0 y0.1 ≤ hld l1 y1.1 then
        Ψ1 (hld l0 y0.1, nxt z 0 y0.2) (y1.1 - l1 * (hld l0 y0.1).toReal, y1.2) else 0) +
      (if hld l1 y1.1 < hld l0 y0.1 then
        Ψ0 (hld l1 y1.1, nxt z 1 y1.2) (y0.1 - l0 * (hld l1 y1.1).toReal, y0.2) else 0))
        ∂(nuR ρ 1)) = fun y0 => (∫⁻ y1, (if hld l0 y0.1 ≤ hld l1 y1.1 then
        Ψ1 (hld l0 y0.1, nxt z 0 y0.2) (y1.1 - l1 * (hld l0 y0.1).toReal, y1.2) else 0)
          ∂(nuR ρ 1)) + ∫⁻ y1, (if hld l1 y1.1 < hld l0 y0.1 then
        Ψ0 (hld l1 y1.1, nxt z 1 y1.2) (y0.1 - l0 * (hld l1 y1.1).toReal, y0.2) else 0)
          ∂(nuR ρ 1) from by
    funext y0
    exact lintegral_add_left (hT1.comp measurable_prodMk_left) _]
  rw [lintegral_add_left (hT1.lintegral_prod_right')]
  congr 1
  · -- winner 0
    split_ifs with h0
    · have := gl ρ 0 1 l0 l1 h0 hl1 (fun q => Ψ1 (hld l0 q.1.1, nxt z 0 q.1.2) q.2)
        (hmΨ1.comp ((((measurable_hld l0).comp measurable_fst.fst).prodMk
          ((measurable_nxt z 0).comp measurable_fst.snd)).prodMk measurable_snd)) true
      simp only [if_true] at this
      rw [this]
      congr 1; funext y0
      congr 1
      exact back_rep ρ (1, 0) _ (hψ.comp measurable_prodMk_left)
    · have hl0' : l0 = 0 := le_antisymm (not_lt.1 h0) hl0
      have hl1' : 0 < l1 := hz.resolve_left h0
      apply lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun y0 => ?_)
      apply lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun y1 => ?_)
      simp only [hl0', hld_zero, top_le_iff, Pi.zero_apply]
      rw [if_neg (hld_ne_top hl1')]
  · -- winner 1
    rw [lintegral_lintegral_swap (hT2.aemeasurable)]
    split_ifs with h1
    · have := gl ρ 1 0 l1 l0 h1 hl0 (fun q => Ψ0 (hld l1 q.1.1, nxt z 1 q.1.2) q.2)
        (hmΨ0.comp ((((measurable_hld l1).comp measurable_fst.fst).prodMk
          ((measurable_nxt z 1).comp measurable_fst.snd)).prodMk measurable_snd)) false
      simp only [Bool.false_eq_true, if_false] at this
      rw [this]
      congr 1; funext y1
      congr 1
      exact back_rep ρ (0, 0) _ (hψ.comp measurable_prodMk_left)
    · have hl1' : l1 = 0 := le_antisymm (not_lt.1 h1) hl1
      apply lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun y1 => ?_)
      apply lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun y0 => ?_)
      simp only [hl1', hld_zero, Pi.zero_apply, not_top_lt, if_false]

lemma frozen_fs_theta (hrate : ∀ i, 0 < rate i) (z : ℕ × ℕ)
    (hz : ¬(0 < lz rate z 0 ∨ 0 < lz rate z 1)) (x : Ω') :
    fs rate z x = (⊤, z) ∧ theta rate z x = x := by
  push Not at hz
  have h0 : lz rate z 0 = 0 := le_antisymm hz.1 (lz_nonneg rate hrate z 0)
  have h1 : lz rate z 1 = 0 := le_antisymm hz.2 (lz_nonneg rate hrate z 1)
  have hS1 : St rate z x 1 = { St rate z x 0 with time := ⊤ } := by
    show twoTypeKurtzStep _ _ _ _ = _
    rw [step_eq, if_pos]
    rw [holdS_St0, holdS_St0, h0, h1, hld_zero, hld_zero]; simp
  constructor
  · simp only [fs, hS1]; rfl
  · funext p
    simp only [theta, hS1]
    have : (St rate z x 0).cnt p.1 = 0 := rfl
    simp only [this, show ((0 : ℕ) = 1) = False from by decide, if_false]
    split_ifs with hp
    · rcases p with ⟨r, i⟩; simp only at hp; subst hp; rfl
    · rfl

/-- one-step independence: the shifted driver is a fresh copy independent of the first step -/
theorem one_step (hrate : ∀ i, 0 < rate i) (z : ℕ × ℕ)
    (ψ : (ℝ≥0∞ × (ℕ × ℕ)) × Ω' → ℝ≥0∞) (hψ : Measurable ψ) :
    ∫⁻ x, ψ (fs rate z x, theta rate z x) ∂(muD ρ) =
      ∫⁻ x, ∫⁻ x', ψ (fs rate z x, x') ∂(muD ρ) ∂(muD ρ) := by
  by_cases hz : 0 < lz rate z 0 ∨ 0 < lz rate z 1
  · have hΨ : Measurable (fun a : ℝ≥0∞ × (ℕ × ℕ) => ∫⁻ x', ψ (a, x') ∂(muD ρ)) :=
      hψ.lintegral_prod_right'
    have h2 := key_formula rate ρ hrate z hz (fun q => ∫⁻ x', ψ (q.1, x') ∂(muD ρ))
      (hΨ.comp measurable_fst)
    simp only [lintegral_const, measure_univ, mul_one] at h2
    rw [key_formula rate ρ hrate z hz ψ hψ, h2]
  · simp only [(frozen_fs_theta rate hrate z hz _).1, (frozen_fs_theta rate hrate z hz _).2]
    rw [lintegral_const, measure_univ, mul_one]

lemma law_fs_gen (hrate : ∀ i, 0 < rate i) (z : ℕ × ℕ) (hz : 0 < lz rate z 0 ∨ 0 < lz rate z 1)
    (φ : ℝ≥0∞ × (ℕ × ℕ) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x, φ (fs rate z x) ∂(muD ρ) =
      (if 0 < lz rate z 0 then ∫⁻ y0, ENNReal.ofReal (Real.exp (-(lz rate z 1 *
          (hld (lz rate z 0) y0.1).toReal))) * φ (hld (lz rate z 0) y0.1, nxt z 0 y0.2)
          ∂(nuR ρ 0) else 0) +
      (if 0 < lz rate z 1 then ∫⁻ y1, ENNReal.ofReal (Real.exp (-(lz rate z 0 *
          (hld (lz rate z 1) y1.1).toReal))) * φ (hld (lz rate z 1) y1.1, nxt z 1 y1.2)
          ∂(nuR ρ 1) else 0) := by
  have := key_formula rate ρ hrate z hz (fun q => φ q.1) (hφ.comp measurable_fst)
  simp only [lintegral_const, measure_univ, mul_one] at this
  exact this

/-- the one-dimensional integral behind the competing clocks -/
lemma comp_1d (lr lo : ℝ) (hr : 0 < lr) (ho : 0 ≤ lo) (x : ℝ) :
    ∫⁻ e, (if lr * max x 0 < e then ENNReal.ofReal (Real.exp (-(lo * (e / lr)))) else 0)
      ∂(expMeasure 1) = ENNReal.ofReal (Real.exp (-((lr + lo) * max x 0)) * (lr / (lr + lo))) := by
  set c := lr * max x 0
  have hc : 0 ≤ c := mul_nonneg hr.le (le_max_right _ _)
  set β := lo / lr
  have hβ : 0 ≤ β := div_nonneg ho hr.le
  have := ml_lt_1d c hc (fun e => ENNReal.ofReal (Real.exp (-(β * (e + c)))))
    (by fun_prop)
  have heq : (fun e => if c < e then ENNReal.ofReal (Real.exp (-(lo * (e / lr)))) else 0) =
      fun e => if c < e then ENNReal.ofReal (Real.exp (-(β * (e - c + c)))) else 0 := by
    funext e; congr 3; simp only [sub_add_cancel, β]; field_simp
  rw [heq, this]
  have h2 : (fun e : ℝ => ENNReal.ofReal (Real.exp (-(β * (e + c))))) =
      fun e => ENNReal.ofReal (Real.exp (-(β * c))) * ENNReal.ofReal (Real.exp (-(β * e))) := by
    funext e; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  rw [h2, lintegral_const_mul _ (by fun_prop), laplace_exp β hβ, ← ENNReal.ofReal_mul
    (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← mul_assoc, ← Real.exp_add]
  have h3 : 1 / (1 + β) = lr / (lr + lo) := by simp only [β]; field_simp
  rw [h3]
  congr 2
  simp only [c, β]; field_simp; ring

lemma term_1d (r : Fin 2) (lr lo : ℝ) (hr : 0 < lr) (ho : 0 ≤ lo) (x : ℝ) (z : ℕ × ℕ)
    (g : ℕ × ℕ → ℝ≥0∞) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-(lo * (hld lr y.1).toReal))) *
        (if ENNReal.ofReal x < hld lr y.1 then g (nxt z r y.2) else 0) ∂(nuR ρ r) =
      ENNReal.ofReal (Real.exp (-((lr + lo) * max x 0)) * (lr / (lr + lo))) *
        ∫⁻ k, g (nxt z r k) ∂(ρ r) := by
  rw [← comp_1d lr lo hr ho x]
  have hg : Measurable (fun k => g (nxt z r k)) := Measurable.of_discrete
  rw [← lintegral_prod_mul (μ := expMeasure 1) (ν := ρ r) ?_ hg.aemeasurable]
  · unfold nuR
    apply lintegral_congr_ae
    filter_upwards [nu_ae_fst ρ r _ ae_pos_expMeasure] with y hy
    have hh : hld lr y.1 = ENNReal.ofReal (y.1 / lr) := by simp [hld, hr]
    rw [hh, ENNReal.toReal_ofReal (div_nonneg hy.le hr.le)]
    have hx : ENNReal.ofReal x = ENNReal.ofReal (max x 0) := by
      rcases le_total x 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
      · rw [max_eq_left h]
    have hiff : ENNReal.ofReal (max x 0) < ENNReal.ofReal (y.1 / lr) ↔ lr * max x 0 < y.1 := by
      rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right _ _), lt_div_iff₀ hr, mul_comm]
    rw [hx]
    by_cases hc : lr * max x 0 < y.1
    · rw [if_pos (hiff.2 hc), if_pos hc]
    · rw [if_neg (fun h => hc (hiff.1 h)), if_neg hc]; simp
  · refine Measurable.aemeasurable ?_
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
    fun_prop

/-- law of the first step: exponential holding time, independent jump -/
theorem law_fs (hrate : ∀ i, 0 < rate i) (z : ℕ × ℕ) (hz : 0 < lz rate z 0 ∨ 0 < lz rate z 1)
    (x : ℝ) (g : ℕ × ℕ → ℝ≥0∞) :
    ∫⁻ w, (if ENNReal.ofReal x < (fs rate z w).1 then g (fs rate z w).2 else 0) ∂(muD ρ) =
      ENNReal.ofReal (Real.exp (-((lz rate z 0 + lz rate z 1) * max x 0))) *
        ∑ r : Fin 2, ENNReal.ofReal (lz rate z r / (lz rate z 0 + lz rate z 1)) *
          ∫⁻ k, g (nxt z r k) ∂(ρ r) := by
  set l0 := lz rate z 0
  set l1 := lz rate z 1
  have hl0 : 0 ≤ l0 := lz_nonneg rate hrate z 0
  have hl1 : 0 ≤ l1 := lz_nonneg rate hrate z 1
  rw [law_fs_gen rate ρ hrate z hz (fun a => if ENNReal.ofReal x < a.1 then g a.2 else 0)
    (Measurable.ite (measurableSet_lt measurable_const measurable_fst) (Measurable.of_discrete.comp
      measurable_snd) measurable_const)]
  simp only [Fin.sum_univ_two]
  set E := Real.exp (-((l0 + l1) * max x 0))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  rw [mul_add]
  congr 1
  · split_ifs with h0
    · rw [term_1d ρ 0 l0 l1 h0 hl1 x z g, ENNReal.ofReal_mul hE, mul_assoc]
    · rw [le_antisymm (not_lt.1 h0) hl0]; simp
  · split_ifs with h1
    · rw [term_1d ρ 1 l1 l0 h1 hl0 x z g, add_comm l1 l0, ENNReal.ofReal_mul hE, mul_assoc]
    · rw [le_antisymm (not_lt.1 h1) hl1]; simp

end key

end K2a
end EthierKurtz
end PartE2

section PartF
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace Finset
open scoped NNReal ENNReal Topology BigOperators

namespace EthierKurtz
namespace K2a

variable (rate : Fin 2 → ℝ)

lemma measurable_Fch : Measurable (Fch rate) := by
  apply measurable_from_prod_countable_right
  intro z
  exact (MS_St rate z 1).2.1.prodMk (measurable_theta rate z)

lemma measurable_chain (z₀ : ℕ × ℕ) (n : ℕ) : Measurable (fun w : Ω' => (chain rate n (z₀, w)).2) := by
  have : Measurable (chain rate n) := (measurable_Fch rate).iterate n
  exact (this.comp (measurable_const.prodMk measurable_id)).snd

lemma measurable_upd (n : ℕ) : Measurable (fun q : Hist × (ℝ≥0∞ × (ℕ × ℕ)) => upd n q.1 q.2) := by
  apply measurable_pi_lambda
  intro i
  simp only [upd]
  split_ifs
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (((measurable_pi_apply n).comp measurable_fst).fst.add measurable_snd.fst).prodMk
      measurable_snd.snd
  · exact measurable_const.prodMk measurable_snd.snd

/-- measurability of functions with a discrete dependence on the current population -/
lemma measurable_dep (F : (ℕ × ℕ) → Hist × Ω' → ℝ≥0∞) (hF : ∀ z, Measurable (F z)) (n : ℕ) :
    Measurable (fun q : Hist × Ω' => F (q.1 n).2 q) := by
  have : Measurable (fun p : (ℕ × ℕ) × (Hist × Ω') => F p.1 p.2) :=
    measurable_from_prod_countable_right hF
  exact this.comp (((measurable_pi_apply n).comp measurable_fst).snd.prodMk measurable_id)

lemma hist_zero (z₀ : ℕ × ℕ) (w : Ω') :
    hist rate z₀ 0 w = fun i => if i ≤ 0 then ((0 : ℝ≥0∞), z₀) else (⊤, z₀) := by
  funext i; simp only [hist]; split_ifs with h
  · obtain rfl : i = 0 := by omega
    rfl
  · rfl

section regen
variable (ρ : Fin 2 → Measure (ℕ × ℕ)) [hρ : ∀ i, IsProbabilityMeasure (ρ i)]

theorem regen (hrate : ∀ i, 0 < rate i) (z₀ : ℕ × ℕ) (n : ℕ) :
    ∀ F : Hist × Ω' → ℝ≥0∞, Measurable F →
      ∫⁻ w, F (hist rate z₀ n w, (chain rate n (z₀, w)).2) ∂(muD ρ) =
        ∫⁻ w, ∫⁻ w', F (hist rate z₀ n w, w') ∂(muD ρ) ∂(muD ρ) := by
  induction n with
  | zero =>
    intro F hF
    simp only [hist_zero]
    rw [lintegral_const, measure_univ, mul_one]
    rfl
  | succ n ih =>
    intro F hF
    have hupd := measurable_upd n
    -- rewrite the (n+1)-st objects through the n-th ones
    have h1 : ∀ w, (hist rate z₀ (n + 1) w, (chain rate (n + 1) (z₀, w)).2) =
        (upd n (hist rate z₀ n w) (fs rate (hist rate z₀ n w n).2 (chain rate n (z₀, w)).2),
          theta rate (hist rate z₀ n w n).2 (chain rate n (z₀, w)).2) := by
      intro w
      rw [hist_succ, chain_succ, hist_n]
      rfl
    simp_rw [h1]
    -- measurability of the two auxiliary integrands
    set Ft : Hist × Ω' → ℝ≥0∞ := fun q =>
      F (upd n q.1 (fs rate (q.1 n).2 q.2), theta rate (q.1 n).2 q.2) with hFt
    have hmFt : Measurable Ft := by
      refine measurable_dep (fun z q => F (upd n q.1 (fs rate z q.2), theta rate z q.2)) ?_ n
      intro z
      exact hF.comp ((hupd.comp (measurable_fst.prodMk ((measurable_fs rate z).comp
        measurable_snd))).prodMk ((measurable_theta rate z).comp measurable_snd))
    set K : Hist × Ω' → ℝ≥0∞ := fun q =>
      ∫⁻ w'', F (upd n q.1 (fs rate (q.1 n).2 q.2), w'') ∂(muD ρ) with hK
    have hmK : Measurable K := by
      refine measurable_dep (fun z q => ∫⁻ w'', F (upd n q.1 (fs rate z q.2), w'') ∂(muD ρ)) ?_ n
      intro z
      have : Measurable (fun p : (Hist × Ω') × Ω' => F (upd n p.1.1 (fs rate z p.1.2), p.2)) :=
        hF.comp ((hupd.comp (measurable_fst.fst.prodMk ((measurable_fs rate z).comp
          measurable_fst.snd))).prodMk measurable_snd)
      exact this.lintegral_prod_right'
    have hL := ih Ft hmFt
    have hR := ih K hmK
    simp only [hFt, hK] at hL hR
    rw [hL]
    simp_rw [hist_succ]
    rw [hR]
    congr 1; funext w
    exact one_step rate ρ hrate _ (fun q => F (upd n (hist rate z₀ n w) q.1, q.2))
      (hF.comp ((hupd.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))

theorem regen_measure (hrate : ∀ i, 0 < rate i) (z₀ : ℕ × ℕ) (n : ℕ) :
    (muD ρ).map (fun w => (hist rate z₀ n w, (chain rate n (z₀, w)).2)) =
      ((muD ρ).map (hist rate z₀ n)).prod (muD ρ) := by
  have hm : Measurable (fun w => (hist rate z₀ n w, (chain rate n (z₀, w)).2)) :=
    (measurable_hist rate z₀ n).prodMk (measurable_chain rate z₀ n)
  ext S hS
  rw [Measure.map_apply hm hS, Measure.prod_apply hS,
    lintegral_map (measurable_measure_prodMk_left hS) (measurable_hist rate z₀ n)]
  have := regen rate ρ hrate z₀ n (S.indicator 1) (measurable_one.indicator hS)
  rw [← lintegral_indicator_one (hm hS)]
  convert this using 1
  · apply lintegral_congr; intro w; rfl
  · apply lintegral_congr; intro w
    rw [← lintegral_indicator_one (measurable_prodMk_left hS)]
    rfl

end regen

end K2a
end EthierKurtz
end PartF

section PartG2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace Finset
open scoped NNReal ENNReal Topology BigOperators

namespace EthierKurtz
namespace K2a

variable (rate : Fin 2 → ℝ)

section G2
variable (ρ : Fin 2 → Measure (ℕ × ℕ)) [hρ : ∀ i, IsProbabilityMeasure (ρ i)]

lemma map_restrict_fs (hrate : ∀ i, 0 < rate i) (z : ℕ × ℕ)
    (hz : 0 < lz rate z 0 ∨ 0 < lz rate z 1) (x : ℝ) :
    ((muD ρ).restrict {w | ENNReal.ofReal x < (fs rate z w).1}).map (fun w => (fs rate z w).2) =
      ENNReal.ofReal (Real.exp (-((lz rate z 0 + lz rate z 1) * max x 0))) •
        ((ENNReal.ofReal (lz rate z 0 / (lz rate z 0 + lz rate z 1)) • (ρ 0).map (nxt z 0)) +
         (ENNReal.ofReal (lz rate z 1 / (lz rate z 0 + lz rate z 1)) • (ρ 1).map (nxt z 1))) := by
  have hmE : MeasurableSet {w | ENNReal.ofReal x < (fs rate z w).1} :=
    measurableSet_lt measurable_const (measurable_fs rate z).fst
  have hm2 : Measurable (fun w => (fs rate z w).2) := (measurable_fs rate z).snd
  ext S hS
  rw [Measure.map_apply hm2 hS, Measure.restrict_apply (hm2 hS)]
  have h := law_fs rate ρ hrate z hz x (S.indicator 1)
  simp only [Fin.sum_univ_two] at h
  rw [Measure.smul_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply (measurable_nxt z 0) hS, Measure.map_apply (measurable_nxt z 1) hS]
  have hk : ∀ r, ∫⁻ k, S.indicator 1 (nxt z r k) ∂(ρ r) = ρ r (nxt z r ⁻¹' S) := by
    intro r
    rw [← lintegral_indicator_one ((measurable_nxt z r) hS)]
    rfl
  rw [hk 0, hk 1] at h
  simp only [smul_eq_mul]
  rw [← h, ← lintegral_indicator_one ((hm2 hS).inter hmE)]
  apply lintegral_congr; intro w
  simp only [Set.indicator, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Pi.one_apply]
  split_ifs <;> simp_all

/-- real form of the first-step law -/
lemma jump_law (hrate : ∀ i, 0 < rate i) (z : ℕ × ℕ)
    (hz : 0 < lz rate z 0 ∨ 0 < lz rate z 1) (x : ℝ) (φ : ℕ × ℕ → ℝ) (C : ℝ)
    (hφ : ∀ y, |φ y| ≤ C) :
    ∫ w, (if ENNReal.ofReal x < (fs rate z w).1 then φ (fs rate z w).2 else 0) ∂(muD ρ) =
      Real.exp (-((lz rate z 0 + lz rate z 1) * max x 0)) *
        ∑ r : Fin 2, (lz rate z r / (lz rate z 0 + lz rate z 1)) * ∫ k, φ (nxt z r k) ∂(ρ r) := by
  set l0 := lz rate z 0
  set l1 := lz rate z 1
  have hl0 : 0 ≤ l0 := lz_nonneg rate hrate z 0
  have hl1 : 0 ≤ l1 := lz_nonneg rate hrate z 1
  have hmE : MeasurableSet {w | ENNReal.ofReal x < (fs rate z w).1} :=
    measurableSet_lt measurable_const (measurable_fs rate z).fst
  have hm2 : Measurable (fun w => (fs rate z w).2) := (measurable_fs rate z).snd
  have hφm : Measurable φ := Measurable.of_discrete
  have hint : ∀ (ν : Measure (ℕ × ℕ)) [IsFiniteMeasure ν], Integrable φ ν := fun ν _ =>
    Integrable.of_bound hφm.aestronglyMeasurable C (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hφ y)
  have h1 : ∫ w, (if ENNReal.ofReal x < (fs rate z w).1 then φ (fs rate z w).2 else 0) ∂(muD ρ) =
      ∫ w in {w | ENNReal.ofReal x < (fs rate z w).1}, φ (fs rate z w).2 ∂(muD ρ) := by
    rw [← integral_indicator hmE]
    congr 1; funext w; simp only [Set.indicator, Set.mem_ofPred_eq]
  rw [h1, ← integral_map hm2.aemeasurable hφm.aestronglyMeasurable, map_restrict_fs rate ρ hrate z hz x,
    integral_smul_measure, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_map (measurable_nxt z 0).aemeasurable hφm.aestronglyMeasurable,
    integral_map (measurable_nxt z 1).aemeasurable hφm.aestronglyMeasurable]
  · simp only [Fin.sum_univ_two, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  · exact (hint _).smul_measure ENNReal.ofReal_ne_top
  · exact (hint _).smul_measure ENNReal.ofReal_ne_top

lemma ae_fs_pos (z : ℕ × ℕ) (hrate : ∀ i, 0 < rate i) :
    ∀ᵐ w ∂(muD ρ), 0 < (fs rate z w).1 := by
  filter_upwards [ae_gaps_pos ρ] with w hw
  exact time_one_pos rate (gs w) (ks w) hrate (fun r i => hw (r, i)) z

lemma ev_shift (τ : ℝ) (hτ : 0 ≤ τ) (Δ : ℝ≥0∞) (hΔ : 0 < Δ) (x : ℝ) :
    ENNReal.ofReal x < ENNReal.ofReal τ + Δ ↔ ENNReal.ofReal (x - τ) < Δ := by
  rcases le_or_gt x τ with h | h
  · rw [ENNReal.ofReal_of_nonpos (show x - τ ≤ 0 by linarith)]
    refine iff_of_true ?_ hΔ
    calc ENNReal.ofReal x ≤ ENNReal.ofReal τ := ENNReal.ofReal_le_ofReal h
      _ < ENNReal.ofReal τ + Δ := ENNReal.lt_add_right ENNReal.ofReal_ne_top hΔ.ne'
  · rw [show x = τ + (x - τ) by ring, ENNReal.ofReal_add hτ (by linarith), add_sub_cancel_left]
    exact ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top

lemma ev_shift' (τ : ℝ) (hτ : 0 ≤ τ) (Δ : ℝ≥0∞) (x : ℝ) (hx : τ ≤ x) :
    ENNReal.ofReal x < ENNReal.ofReal τ + Δ ↔ ENNReal.ofReal (x - τ) < Δ := by
  rw [show x = τ + (x - τ) by ring, ENNReal.ofReal_add hτ (by linarith), add_sub_cancel_left]
  exact ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top

lemma ii_of_bdd (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (h : ∀ u, |g u| ≤ C) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun hg.aestronglyMeasurable ?_
  refine Eventually.of_forall fun u => ?_
  simp only [Real.norm_eq_abs]
  exact (h u).trans (le_abs_self C)

/-- the exponential integral used in the martingale identity -/
lemma ftc_exp (lam : ℝ) (hlam : 0 < lam) (τ s t : ℝ) (hst : s ≤ t) :
    ∫ u in Set.Ioc s t, (if τ ≤ u then Real.exp (-(lam * (u - τ))) else 0) =
      (Real.exp (-(lam * max (s - τ) 0)) - Real.exp (-(lam * max (t - τ) 0))) / lam := by
  rw [← intervalIntegral.integral_of_le hst]
  set F : ℝ → ℝ := fun u => -Real.exp (-(lam * max (u - τ) 0)) / lam
  have hF : ∀ u, F u = -Real.exp (-(lam * max (u - τ) 0)) / lam := fun u => rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst (f := F)]
  · simp only [hF]; ring
  · refine Continuous.continuousOn ?_
    simp only [F]; fun_prop
  · intro u _
    rcases le_or_gt τ u with hu | hu
    · simp only [hu, if_true]
      have h1 : HasDerivAt (fun v => -(lam * (v - τ))) (-(lam * 1)) u :=
        (((hasDerivAt_id u).sub_const τ).const_mul lam).neg
      have hd : HasDerivAt (fun v => -Real.exp (-(lam * (v - τ))) / lam)
          (Real.exp (-(lam * (u - τ)))) u := by
        refine (h1.exp.neg.div_const lam).congr_deriv ?_
        field_simp
      refine hd.hasDerivWithinAt.congr (fun v hv => ?_) ?_
      · simp only [F]; rw [max_eq_left (by simp only [Set.mem_Ioi] at hv; linarith)]
      · simp only [F]; rw [max_eq_left (by linarith)]
    · simp only [not_le.2 hu, if_false]
      have : F =ᶠ[𝓝 u] fun _ => -1 / lam := by
        filter_upwards [Iio_mem_nhds hu] with v hv
        simp only [F]; rw [max_eq_right (by simp only [Set.mem_Iio] at hv; linarith)]; simp
      exact (hasDerivAt_const u (-1 / lam)).congr_of_eventuallyEq this |>.hasDerivWithinAt
  · refine ii_of_bdd _ ?_ 1 (fun u => ?_) s t
    · exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
    · split_ifs with h
      · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        have := mul_nonneg hlam.le (sub_nonneg.2 h); linarith
      · simp

variable (f : ℕ × ℕ → ℝ) (s t : ℝ)

/-- one increment of the truncated martingale, as a function of the state before the event
(time `T`, population `z`) and the first-step data `d` -/
noncomputable def aF (T : ℝ≥0∞) (z : ℕ × ℕ) (d : ℝ≥0∞ × (ℕ × ℕ)) : ℝ :=
  (f d.2 - f z) * ((if T + d.1 ≤ ENNReal.ofReal t then 1 else 0) -
      (if T + d.1 ≤ ENNReal.ofReal s then 1 else 0)) -
    ∫ u in Set.Ioc s t, (if T ≤ ENNReal.ofReal u ∧ ENNReal.ofReal u < T + d.1 then
      twoTypeGenerator rate ρ f z else 0)

lemma gen_eq (z : ℕ × ℕ) (Cf : ℝ) (hf : ∀ y, |f y| ≤ Cf) :
    twoTypeGenerator rate ρ f z =
      ∑ r : Fin 2, lz rate z r * ∫ k, (f (nxt z r k) - f z) ∂(ρ r) := by
  simp [twoTypeGenerator, lz, nxt, twoTypeKurtzCoord, Fin.sum_univ_two, mul_assoc]

lemma gen_zero (hrate : ∀ i, 0 < rate i) (z : ℕ × ℕ) (Cf : ℝ) (hf : ∀ y, |f y| ≤ Cf)
    (hz : ¬(0 < lz rate z 0 ∨ 0 < lz rate z 1)) : twoTypeGenerator rate ρ f z = 0 := by
  push Not at hz
  have h0 : lz rate z 0 = 0 := le_antisymm hz.1 (lz_nonneg rate hrate z 0)
  have h1 : lz rate z 1 = 0 := le_antisymm hz.2 (lz_nonneg rate hrate z 1)
  rw [gen_eq rate ρ f z Cf hf, Fin.sum_univ_two, h0, h1]; simp

theorem onestep_mp (hrate : ∀ i, 0 < rate i) (Cf : ℝ) (hf : ∀ y, |f y| ≤ Cf) (hs : 0 ≤ s)
    (hst : s ≤ t) (T : ℝ≥0∞) (z : ℕ × ℕ) :
    ∫ w, aF rate ρ f s t T z (fs rate z w) ∂(muD ρ) = 0 := by
  set G := twoTypeGenerator rate ρ f z with hG
  by_cases hz : 0 < lz rate z 0 ∨ 0 < lz rate z 1
  swap
  · have hG0 : G = 0 := gen_zero rate ρ f hrate z Cf hf hz
    have : ∀ w, aF rate ρ f s t T z (fs rate z w) = 0 := by
      intro w
      rw [(frozen_fs_theta rate hrate z hz w).1]
      simp [aF, ← hG, hG0]
    simp [this]
  by_cases hT : T = ⊤
  · have : ∀ w, aF rate ρ f s t T z (fs rate z w) = 0 := by
      intro w; simp [aF, hT]
    simp [this]
  set τ := T.toReal
  have hτ0 : 0 ≤ τ := ENNReal.toReal_nonneg
  have hTτ : T = ENNReal.ofReal τ := (ENNReal.ofReal_toReal hT).symm
  have hl0 : 0 ≤ lz rate z 0 := lz_nonneg rate hrate z 0
  have hl1 : 0 ≤ lz rate z 1 := lz_nonneg rate hrate z 1
  have hlam : 0 < lz rate z 0 + lz rate z 1 := by rcases hz with h | h <;> linarith
  set φ : ℕ × ℕ → ℝ := fun y => f y - f z
  have hφ : ∀ y, |φ y| ≤ 2 * Cf := by
    intro y; simp only [φ]
    have := hf y; have := hf z
    calc |f y - f z| ≤ |f y| + |f z| := abs_sub _ _
      _ ≤ 2 * Cf := by linarith
  -- the jump part
  have hjump : ∀ᵐ w ∂(muD ρ), (f (fs rate z w).2 - f z) *
      ((if T + (fs rate z w).1 ≤ ENNReal.ofReal t then 1 else 0) -
        (if T + (fs rate z w).1 ≤ ENNReal.ofReal s then 1 else 0)) =
      (if ENNReal.ofReal (s - τ) < (fs rate z w).1 then φ (fs rate z w).2 else 0) -
      (if ENNReal.ofReal (t - τ) < (fs rate z w).1 then φ (fs rate z w).2 else 0) := by
    filter_upwards [ae_fs_pos rate ρ z hrate] with w hw
    have es := ev_shift τ hτ0 _ hw s
    have et := ev_shift τ hτ0 _ hw t
    rw [← hTτ] at es et
    simp only [φ, ← not_lt, es, et]
    by_cases h1 : ENNReal.ofReal (s - τ) < (fs rate z w).1 <;>
    by_cases h2 : ENNReal.ofReal (t - τ) < (fs rate z w).1 <;>
    simp only [h1, h2, if_true, if_false, not_true_eq_false, not_false_eq_true] <;> ring
  -- the time-integral part
  set g : Ω' → ℝ → ℝ := fun w u =>
    if T ≤ ENNReal.ofReal u ∧ ENNReal.ofReal u < T + (fs rate z w).1 then G else 0
  have hgm : Measurable (Function.uncurry g) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_le measurable_const (ENNReal.measurable_ofReal.comp measurable_snd)).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        (measurable_const.add ((measurable_fs rate z).fst.comp measurable_fst)))
  have hgint : Integrable (Function.uncurry g) ((muD ρ).prod (volume.restrict (Set.Ioc s t))) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable |G| (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, g]; split_ifs <;> simp
  have hswap := integral_integral_swap hgint
  have hinner : ∀ u ∈ Set.Ioc s t, ∫ w, g w u ∂(muD ρ) =
      G * (if τ ≤ u then Real.exp (-((lz rate z 0 + lz rate z 1) * (u - τ))) else 0) := by
    intro u hu
    have hu0 : 0 ≤ u := hs.trans hu.1.le
    by_cases hτu : τ ≤ u
    · simp only [hτu, if_true, g]
      have hc : ∀ w, (T ≤ ENNReal.ofReal u ∧ ENNReal.ofReal u < T + (fs rate z w).1) ↔
          ENNReal.ofReal (u - τ) < (fs rate z w).1 := by
        intro w
        rw [hTτ, ENNReal.ofReal_le_ofReal_iff hu0, ev_shift' τ hτ0 _ u hτu]
        simp [hτu]
      simp_rw [hc]
      rw [jump_law rate ρ hrate z hz (u - τ) (fun _ => G) |G| (fun _ => le_rfl)]
      simp only [integral_const, measure_univ, Measure.real, ENNReal.toReal_one, one_smul,
        Fin.sum_univ_two]
      rw [max_eq_left (by linarith)]
      field_simp
    · simp only [hτu, if_false, mul_zero, g]
      have : ∀ w, ¬(T ≤ ENNReal.ofReal u ∧ ENNReal.ofReal u < T + (fs rate z w).1) := by
        intro w h
        rw [hTτ, ENNReal.ofReal_le_ofReal_iff hu0] at h
        exact hτu h.1
      simp [this]
  -- assemble
  have hJint : ∀ x : ℝ, Integrable (fun w =>
      if ENNReal.ofReal x < (fs rate z w).1 then φ (fs rate z w).2 else 0) (muD ρ) := by
    intro x
    refine Integrable.of_bound ?_ (2 * Cf) (Eventually.of_forall fun w => ?_)
    · exact (Measurable.ite (measurableSet_lt measurable_const (measurable_fs rate z).fst)
        ((show Measurable φ from Measurable.of_discrete).comp (measurable_fs rate z).snd)
        measurable_const).aestronglyMeasurable
    · split_ifs
      · rw [Real.norm_eq_abs]; exact hφ _
      · simp; have := hφ z; linarith [abs_nonneg (φ z)]
  have hgi : Integrable (fun w => ∫ u in Set.Ioc s t, g w u) (muD ρ) := hgint.integral_prod_left
  have hae : (fun w => aF rate ρ f s t T z (fs rate z w)) =ᵐ[muD ρ] fun w =>
      ((if ENNReal.ofReal (s - τ) < (fs rate z w).1 then φ (fs rate z w).2 else 0) -
       (if ENNReal.ofReal (t - τ) < (fs rate z w).1 then φ (fs rate z w).2 else 0)) -
      ∫ u in Set.Ioc s t, g w u := by
    filter_upwards [hjump] with w hw
    simp only [aF]
    rw [hw]
  have hJ : Integrable (fun w =>
      (if ENNReal.ofReal (s - τ) < (fs rate z w).1 then φ (fs rate z w).2 else 0) -
       (if ENNReal.ofReal (t - τ) < (fs rate z w).1 then φ (fs rate z w).2 else 0)) (muD ρ) :=
    (hJint _).sub (hJint _)
  rw [integral_congr_ae hae, integral_sub hJ hgi,
    integral_sub (hJint _) (hJint _), hswap,
    setIntegral_congr_fun measurableSet_Ioc hinner, integral_const_mul,
    ftc_exp (lz rate z 0 + lz rate z 1) hlam τ s t hst,
    jump_law rate ρ hrate z hz (s - τ) φ (2 * Cf) hφ, jump_law rate ρ hrate z hz (t - τ) φ (2 * Cf) hφ,
    hG, gen_eq rate ρ f z Cf hf]
  simp only [Fin.sum_univ_two, φ]
  generalize ∫ k, (f (nxt z 0 k) - f z) ∂(ρ 0) = I0
  generalize ∫ k, (f (nxt z 1 k) - f z) ∂(ρ 1) = I1
  generalize Real.exp (-((lz rate z 0 + lz rate z 1) * max (s - τ) 0)) = Es
  generalize Real.exp (-((lz rate z 0 + lz rate z 1) * max (t - τ) 0)) = Et
  field_simp
  ring

end G2

end K2a
end EthierKurtz
end PartG2

section PartG3
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace Finset
open scoped NNReal ENNReal Topology BigOperators

namespace EthierKurtz
namespace K2a

/-- population read off a history at time `u`, using the first `n` events -/
noncomputable def Yr : ℕ → Hist → ℝ≥0∞ → ℕ × ℕ
  | 0, h, _ => (h 0).2
  | n + 1, h, u => if (h (n + 1)).1 ≤ u then (h (n + 1)).2 else Yr n h u

lemma Yr_congr (n : ℕ) (h h' : Hist) (hh : ∀ j ≤ n, h j = h' j) (u : ℝ≥0∞) :
    Yr n h u = Yr n h' u := by
  induction n with
  | zero => simp [Yr, hh 0 le_rfl]
  | succ n ih =>
    simp only [Yr, hh (n + 1) le_rfl]
    rw [ih (fun j hj => hh j (by omega))]

lemma Yr_top (n : ℕ) (h : Hist) (u : ℝ≥0∞) (hu : (h n).1 ≤ u) : Yr n h u = (h n).2 := by
  cases n with
  | zero => rfl
  | succ n => simp [Yr, hu]

lemma measurable_Yr (n : ℕ) : Measurable (fun p : Hist × ℝ≥0∞ => Yr n p.1 p.2) := by
  induction n with
  | zero => exact ((measurable_pi_apply 0).comp measurable_fst).snd
  | succ n ih =>
    simp only [Yr]
    exact Measurable.ite (measurableSet_le ((measurable_pi_apply (n + 1)).comp measurable_fst).fst
      measurable_snd) ((measurable_pi_apply (n + 1)).comp measurable_fst).snd ih

lemma Yr_eq (n : ℕ) (h : Hist) (T : ℕ → ℝ≥0∞) (z : ℕ → ℕ × ℕ) (hT : Monotone T)
    (hh : ∀ i ≤ n, h i = (T i, z i)) (u : ℝ≥0∞) (j : ℕ) (hj : j ≤ n) (h1 : T j ≤ u)
    (h2 : u < T (j + 1)) : Yr n h u = z j := by
  induction n with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp [Yr, hh 0 le_rfl]
  | succ n ih =>
    simp only [Yr, hh (n + 1) le_rfl]
    rcases Nat.lt_or_ge j (n + 1) with hjn | hjn
    · have : ¬ T (n + 1) ≤ u := fun hc => absurd (lt_of_lt_of_le h2 (hT (by omega))) (not_lt.2 hc)
      rw [if_neg this]
      exact ih (fun i hi => hh i (by omega)) (by omega)
    · obtain rfl : j = n + 1 := by omega
      rw [if_pos h1]

variable (f G : ℕ × ℕ → ℝ) (s t : ℝ)

noncomputable def Mtil (n : ℕ) (h : Hist) : ℝ :=
  f (Yr n h (ENNReal.ofReal t)) - f (Yr n h (ENNReal.ofReal s)) -
    ∫ u in Set.Ioc s t, (if ENNReal.ofReal u < (h n).1 then G (Yr n h (ENNReal.ofReal u)) else 0)

lemma measurable_Mtil_integrand (n : ℕ) : Measurable (fun p : Hist × ℝ =>
    if ENNReal.ofReal p.2 < (p.1 n).1 then G (Yr n p.1 (ENNReal.ofReal p.2)) else 0) := by
  refine Measurable.ite (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
    ((measurable_pi_apply n).comp measurable_fst).fst) ?_ measurable_const
  exact (Measurable.of_discrete (f := G)).comp
    ((measurable_Yr n).comp (measurable_fst.prodMk (ENNReal.measurable_ofReal.comp measurable_snd)))

lemma measurable_Mtil (n : ℕ) : Measurable (Mtil f G s t n) := by
  have hY : ∀ v : ℝ≥0∞, Measurable (fun h : Hist => Yr n h v) := fun v =>
    (measurable_Yr n).comp (measurable_id.prodMk measurable_const)
  refine (((Measurable.of_discrete (f := f)).comp (hY _)).sub
    ((Measurable.of_discrete (f := f)).comp (hY _))).sub ?_
  exact ((measurable_Mtil_integrand G n).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc s t))).measurable

lemma Mtil_bound (n : ℕ) (Cf CG : ℝ) (hf : ∀ y, |f y| ≤ Cf) (hG : ∀ y, |G y| ≤ CG)
    (hst : s ≤ t) (h : Hist) : |Mtil f G s t n h| ≤ 2 * Cf + CG * (t - s) := by
  unfold Mtil
  have h1 := hf (Yr n h (ENNReal.ofReal t))
  have h2 := hf (Yr n h (ENNReal.ofReal s))
  have h3 : |∫ u in Set.Ioc s t, (if ENNReal.ofReal u < (h n).1 then G (Yr n h (ENNReal.ofReal u))
      else 0)| ≤ CG * (t - s) := by
    rw [← intervalIntegral.integral_of_le hst]
    have hCG : 0 ≤ CG := (abs_nonneg _).trans (hG (0, 0))
    calc _ ≤ CG * |t - s| := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun u => if ENNReal.ofReal u < (h n).1 then G (Yr n h (ENNReal.ofReal u)) else 0)
          (fun u _ => by
          rw [Real.norm_eq_abs]; split_ifs
          · exact hG _
          · simpa using hCG)
      _ = CG * (t - s) := by rw [abs_of_nonneg (by linarith)]
  calc _ ≤ |f (Yr n h (ENNReal.ofReal t)) - f (Yr n h (ENNReal.ofReal s))| + CG * (t - s) :=
        (abs_sub _ _).trans (by linarith)
    _ ≤ |f (Yr n h (ENNReal.ofReal t))| + |f (Yr n h (ENNReal.ofReal s))| + CG * (t - s) := by
        linarith [abs_sub (f (Yr n h (ENNReal.ofReal t))) (f (Yr n h (ENNReal.ofReal s)))]
    _ ≤ _ := by linarith

lemma upd_le (n : ℕ) (h : Hist) (d : ℝ≥0∞ × (ℕ × ℕ)) (j : ℕ) (hj : j ≤ n) : upd n h d j = h j := by
  simp [upd, hj]

lemma Yr_upd (n : ℕ) (h : Hist) (d : ℝ≥0∞ × (ℕ × ℕ)) (u : ℝ≥0∞) :
    Yr (n + 1) (upd n h d) u = if (h n).1 + d.1 ≤ u then d.2 else Yr n h u := by
  simp only [Yr]
  rw [Yr_congr n (upd n h d) h (fun j hj => upd_le n h d j hj)]
  simp [upd]

section tele
variable (rate : Fin 2 → ℝ) (ρ : Fin 2 → Measure (ℕ × ℕ)) [hρ : ∀ i, IsProbabilityMeasure (ρ i)]

lemma tele (n : ℕ) (CG : ℝ) (hG : ∀ y, |twoTypeGenerator rate ρ f y| ≤ CG) (hs : 0 ≤ s)
    (hst : s ≤ t) (h : Hist) (d : ℝ≥0∞ × (ℕ × ℕ)) :
    Mtil f (twoTypeGenerator rate ρ f) s t (n + 1) (upd n h d) -
      Mtil f (twoTypeGenerator rate ρ f) s t n h = aF rate ρ f s t (h n).1 (h n).2 d := by
  set Gf := twoTypeGenerator rate ρ f
  have hn1 : (upd n h d (n + 1)).1 = (h n).1 + d.1 := by simp [upd]
  have hY : ∀ v, (h n).1 ≤ v → Yr n h v = (h n).2 := fun v hv => Yr_top n h v hv
  have hCG : 0 ≤ CG := (abs_nonneg _).trans (hG (0, 0))
  have hint : ∀ (F : ℝ → ℝ), Measurable F → (∀ u, |F u| ≤ CG) → IntegrableOn F (Set.Ioc s t) := by
    intro F hF hb
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 (ii_of_bdd F hF CG hb s t)
  have hYm : Measurable (fun u : ℝ => Yr n h (ENNReal.ofReal u)) :=
    (measurable_Yr n).comp (measurable_const.prodMk ENNReal.measurable_ofReal)
  have hY'm : Measurable (fun u : ℝ => Yr (n + 1) (upd n h d) (ENNReal.ofReal u)) :=
    (measurable_Yr (n + 1)).comp (measurable_const.prodMk ENNReal.measurable_ofReal)
  have hb : ∀ (c : Prop) [Decidable c] (y : ℕ × ℕ), |(if c then Gf y else 0)| ≤ CG := by
    intro c _ y; split_ifs
    · exact hG y
    · simpa using hCG
  have i1 := hint (fun u => if ENNReal.ofReal u < (upd n h d (n + 1)).1 then
    Gf (Yr (n + 1) (upd n h d) (ENNReal.ofReal u)) else 0) (Measurable.ite (measurableSet_lt
      ENNReal.measurable_ofReal measurable_const) ((Measurable.of_discrete (f := Gf)).comp hY'm)
      measurable_const) (fun u => hb _ _)
  have i2 := hint (fun u => if ENNReal.ofReal u < (h n).1 then
    Gf (Yr n h (ENNReal.ofReal u)) else 0) (Measurable.ite (measurableSet_lt
      ENNReal.measurable_ofReal measurable_const) ((Measurable.of_discrete (f := Gf)).comp hYm)
      measurable_const) (fun u => hb _ _)
  unfold Mtil aF
  have key : ∀ a b c d' e : ℝ, a - b - c - (d' - e - (c - (c - e + (c - c)))) = 0 → True :=
    fun _ _ _ _ _ _ => trivial
  clear key
  have hI : (∫ u in Set.Ioc s t, (if ENNReal.ofReal u < (upd n h d (n + 1)).1 then
      Gf (Yr (n + 1) (upd n h d) (ENNReal.ofReal u)) else 0)) -
      (∫ u in Set.Ioc s t, (if ENNReal.ofReal u < (h n).1 then Gf (Yr n h (ENNReal.ofReal u))
        else 0)) =
      ∫ u in Set.Ioc s t, (if (h n).1 ≤ ENNReal.ofReal u ∧ ENNReal.ofReal u < (h n).1 + d.1 then Gf (h n).2
        else 0) := by
    rw [← integral_sub i1 i2]
    congr 1; funext u
    rw [hn1, Yr_upd]
    by_cases h1 : ENNReal.ofReal u < (h n).1
    · have h2 : ENNReal.ofReal u < (h n).1 + d.1 := lt_of_lt_of_le h1 le_self_add
      have h3 : ¬ (h n).1 + d.1 ≤ ENNReal.ofReal u := not_le.2 h2
      have h4 : ¬ (h n).1 ≤ ENNReal.ofReal u := not_le.2 h1
      simp [h1, h2, h3, h4]
    · have h4 : (h n).1 ≤ ENNReal.ofReal u := not_lt.1 h1
      by_cases h2 : ENNReal.ofReal u < (h n).1 + d.1
      · simp [h1, h2, not_le.2 h2, h4, hY _ h4]
      · simp [h1, h2, h4]
  have hft : f (Yr (n + 1) (upd n h d) (ENNReal.ofReal t)) - f (Yr n h (ENNReal.ofReal t)) =
      (f d.2 - f (h n).2) * (if (h n).1 + d.1 ≤ ENNReal.ofReal t then 1 else 0) := by
    rw [Yr_upd]
    split_ifs with hc
    · rw [hY _ (le_trans le_self_add hc)]; ring
    · ring
  have hfs : f (Yr (n + 1) (upd n h d) (ENNReal.ofReal s)) - f (Yr n h (ENNReal.ofReal s)) =
      (f d.2 - f (h n).2) * (if (h n).1 + d.1 ≤ ENNReal.ofReal s then 1 else 0) := by
    rw [Yr_upd]
    split_ifs with hc
    · rw [hY _ (le_trans le_self_add hc)]; ring
    · ring
  rw [← hI]
  linear_combination hft - hfs

end tele

end K2a
end EthierKurtz
end PartG3

section PartG4
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace Finset
open scoped NNReal ENNReal Topology BigOperators

namespace EthierKurtz
namespace K2a

variable (rate : Fin 2 → ℝ) (z₀ : ℕ × ℕ)

lemma hist_le (n : ℕ) (w : Ω') (i : ℕ) (hi : i ≤ n) :
    hist rate z₀ n w i = ((St rate z₀ w i).time, (St rate z₀ w i).pop) := by
  simp [hist, hi]

lemma Z_eq_Yr (w : Ω') (hNE : w ∈ NEset rate z₀) (n : ℕ) (u : ℝ≥0)
    (hu : (u : ℝ≥0∞) < (St rate z₀ w (n + 1)).time) :
    twoTypeKurtzPath z₀ rate (gs w) (ks w) u = Yr n (hist rate z₀ n w) u := by
  have hNE' : ∀ u : ℝ≥0, ∃ j, (u : ℝ≥0∞) < (twoTypeKurtzState z₀ rate (gs w) (ks w) j).time := hNE
  obtain ⟨j, h1, h2⟩ := exists_bracket _ rfl hNE' u
  rw [path_eq_of rate (gs w) (ks w) z₀ hNE' u j h1 h2]
  have hmono := time_mono rate (gs w) (ks w) z₀
  have hj : j ≤ n := by
    by_contra hc
    have : (St rate z₀ w (n + 1)).time ≤ (St rate z₀ w j).time := hmono (by omega)
    exact absurd (lt_of_lt_of_le hu (this.trans h1)) (lt_irrefl _)
  exact (Yr_eq n (hist rate z₀ n w) (fun j => (St rate z₀ w j).time)
    (fun j => (St rate z₀ w j).pop) hmono (fun i hi => hist_le rate z₀ n w i hi) u j hj h1 h2).symm

lemma meas_dep' {β : Type*} [MeasurableSpace β] (F : ℕ × ℕ → Hist × Ω' → β)
    (hF : ∀ z, Measurable (F z)) (n : ℕ) : Measurable (fun q : Hist × Ω' => F (q.1 n).2 q) := by
  have : Measurable (fun p : (ℕ × ℕ) × (Hist × Ω') => F p.1 p.2) :=
    measurable_from_prod_countable_right hF
  exact this.comp (((measurable_pi_apply n).comp measurable_fst).snd.prodMk measurable_id)

section mp
variable (ρ : Fin 2 → Measure (ℕ × ℕ)) [hρ : ∀ i, IsProbabilityMeasure (ρ i)]
variable (f : ℕ × ℕ → ℝ)

lemma Mt_eq_D (s t : ℝ≥0) (hst : s ≤ t) (w : Ω') (hNE : w ∈ NEset rate z₀) (n : ℕ)
    (hn : (t : ℝ≥0∞) < (St rate z₀ w n).time) :
    Mtil f (twoTypeGenerator rate ρ f) s t n (hist rate z₀ n w) =
      f (twoTypeKurtzPath z₀ rate (gs w) (ks w) t) - f (twoTypeKurtzPath z₀ rate (gs w) (ks w) s) -
      ∫ u in (s : ℝ)..(t : ℝ), twoTypeGenerator rate ρ f
        (twoTypeKurtzPath z₀ rate (gs w) (ks w) u.toNNReal) := by
  have hmono := time_mono rate (gs w) (ks w) z₀
  have hn1 : (St rate z₀ w n).time ≤ (St rate z₀ w (n + 1)).time := hmono (Nat.le_succ n)
  have key : ∀ u : ℝ≥0, u ≤ t → twoTypeKurtzPath z₀ rate (gs w) (ks w) u =
      Yr n (hist rate z₀ n w) u := fun u hu =>
    Z_eq_Yr rate z₀ w hNE n u (lt_of_le_of_lt (by exact_mod_cast hu) (lt_of_lt_of_le hn hn1))
  unfold Mtil
  rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, key t le_rfl, key s hst,
    intervalIntegral.integral_of_le (by exact_mod_cast hst)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  have hu0 : 0 ≤ u := le_trans (NNReal.coe_nonneg s) hu.1.le
  have hut : u.toNNReal ≤ t := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]; exact hu.2
  have hlt : ENNReal.ofReal u < (hist rate z₀ n w n).1 := by
    rw [hist_n]
    exact lt_of_le_of_lt ((ENNReal.ofReal_le_ofReal hu.2).trans_eq ENNReal.ofReal_coe_nnreal) hn
  simp only [hlt, if_true]
  rw [key _ hut]
  rfl

lemma aF_zero (s t : ℝ) (hst : s ≤ t) (T : ℝ≥0∞) (z : ℕ × ℕ) (d : ℝ≥0∞ × (ℕ × ℕ))
    (h : T + d.1 ≤ ENNReal.ofReal s) : aF rate ρ f s t T z d = 0 := by
  have h' : T + d.1 ≤ ENNReal.ofReal t := h.trans (ENNReal.ofReal_le_ofReal hst)
  unfold aF
  rw [if_pos h, if_pos h', sub_self, mul_zero, zero_sub, neg_eq_zero]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u hu
  have : ¬ (ENNReal.ofReal u < T + d.1) := by
    intro hc
    have := lt_of_lt_of_le hc h
    rw [ENNReal.ofReal_lt_ofReal_iff'] at this
    linarith [hu.1, this.1]
  simp [this]

lemma measurable_aF (s t : ℝ) : Measurable (fun q : ℝ≥0∞ × (ℕ × ℕ) × (ℝ≥0∞ × (ℕ × ℕ)) =>
    aF rate ρ f s t q.1 q.2.1 q.2.2) := by
  unfold aF
  have hfm : Measurable f := Measurable.of_discrete
  refine (((hfm.comp measurable_snd.snd.snd).sub (hfm.comp measurable_snd.fst)).mul
    ((Measurable.ite (measurableSet_le (measurable_fst.add measurable_snd.snd.fst) measurable_const)
      measurable_const measurable_const).sub
     (Measurable.ite (measurableSet_le (measurable_fst.add measurable_snd.snd.fst) measurable_const)
      measurable_const measurable_const))).sub ?_
  have hi : Measurable (fun p : (ℝ≥0∞ × (ℕ × ℕ) × (ℝ≥0∞ × (ℕ × ℕ))) × ℝ =>
      if p.1.1 ≤ ENNReal.ofReal p.2 ∧ ENNReal.ofReal p.2 < p.1.1 + p.1.2.2.1 then
        twoTypeGenerator rate ρ f p.1.2.1 else 0) := by
    refine Measurable.ite ?_ ((Measurable.of_discrete (f := twoTypeGenerator rate ρ f)).comp
      measurable_fst.snd.fst) measurable_const
    exact (measurableSet_le measurable_fst.fst (ENNReal.measurable_ofReal.comp measurable_snd)).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        (measurable_fst.fst.add measurable_fst.snd.snd.fst))
  exact (hi.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc s t))).measurable

lemma aF_bound (s t : ℝ) (hst : s ≤ t) (Cf CG : ℝ) (hf : ∀ y, |f y| ≤ Cf)
    (hG : ∀ y, |twoTypeGenerator rate ρ f y| ≤ CG) (T : ℝ≥0∞) (z : ℕ × ℕ)
    (d : ℝ≥0∞ × (ℕ × ℕ)) : |aF rate ρ f s t T z d| ≤ 2 * Cf + CG * (t - s) := by
  unfold aF
  have hCG : 0 ≤ CG := (abs_nonneg _).trans (hG (0, 0))
  have h1 : |(f d.2 - f z) * ((if T + d.1 ≤ ENNReal.ofReal t then (1 : ℝ) else 0) -
      (if T + d.1 ≤ ENNReal.ofReal s then 1 else 0))| ≤ 2 * Cf := by
    rw [abs_mul]
    have ha : |f d.2 - f z| ≤ 2 * Cf := by
      have := hf d.2; have := hf z
      calc |f d.2 - f z| ≤ |f d.2| + |f z| := abs_sub _ _
        _ ≤ 2 * Cf := by linarith
    have hb : |(if T + d.1 ≤ ENNReal.ofReal t then (1 : ℝ) else 0) -
        (if T + d.1 ≤ ENNReal.ofReal s then 1 else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    calc _ ≤ 2 * Cf * 1 := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
      _ = 2 * Cf := mul_one _
  have h2 : |∫ u in Set.Ioc s t, (if T ≤ ENNReal.ofReal u ∧ ENNReal.ofReal u < T + d.1 then
      twoTypeGenerator rate ρ f z else 0)| ≤ CG * (t - s) := by
    rw [← intervalIntegral.integral_of_le hst]
    calc _ ≤ CG * |t - s| := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun u => if T ≤ ENNReal.ofReal u ∧ ENNReal.ofReal u < T + d.1 then
            twoTypeGenerator rate ρ f z else 0)
          (fun u _ => by
            rw [Real.norm_eq_abs]; split_ifs
            · exact hG _
            · simpa using hCG)
      _ = CG * (t - s) := by rw [abs_of_nonneg (by linarith)]
  calc _ ≤ _ + _ := abs_sub _ _
    _ ≤ _ := add_le_add h1 h2

theorem expect_zero (hrate : ∀ i, 0 < rate i) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (Cf CG : ℝ) (hf : ∀ y, |f y| ≤ Cf) (hG : ∀ y, |twoTypeGenerator rate ρ f y| ≤ CG)
    (n : ℕ) (Hn : Hist → ℝ) (hHm : Measurable Hn) (CH : ℝ) (hHb : ∀ h, |Hn h| ≤ CH) :
    ∫ w, aF rate ρ f s t (hist rate z₀ n w n).1 (hist rate z₀ n w n).2
      (fs rate (hist rate z₀ n w n).2 (chain rate n (z₀, w)).2) * Hn (hist rate z₀ n w)
      ∂(muD ρ) = 0 := by
  set Ψ : Hist × Ω' → ℝ := fun q =>
    aF rate ρ f s t (q.1 n).1 (q.1 n).2 (fs rate (q.1 n).2 q.2) * Hn q.1 with hΨ
  have hΨm : Measurable Ψ := by
    have hdep : ∀ z : ℕ × ℕ, Measurable (fun q : Hist × Ω' =>
        aF rate ρ f s t (q.1 n).1 z (fs rate z q.2) * Hn q.1) := by
      intro z
      have h1 : Measurable (fun q : Hist × Ω' => ((q.1 n).1, z, fs rate z q.2)) :=
        (((measurable_pi_apply n).comp measurable_fst).fst).prodMk (measurable_const.prodMk
          ((measurable_fs rate z).comp measurable_snd))
      have h2 := (measurable_aF rate ρ f s t).comp h1
      exact h2.mul (hHm.comp measurable_fst)
    exact meas_dep' _ hdep n
  have hm : Measurable (fun w => (hist rate z₀ n w, (chain rate n (z₀, w)).2)) :=
    (measurable_hist rate z₀ n).prodMk (measurable_chain rate z₀ n)
  have : IsProbabilityMeasure ((muD ρ).map (hist rate z₀ n)) :=
    Measure.isProbabilityMeasure_map (measurable_hist rate z₀ n).aemeasurable
  have hCH : 0 ≤ CH := (abs_nonneg _).trans (hHb (fun _ => (0, (0, 0))))
  have hint : Integrable Ψ (((muD ρ).map (hist rate z₀ n)).prod (muD ρ)) := by
    refine Integrable.of_bound hΨm.aestronglyMeasurable ((2 * Cf + CG * (t - s)) * CH)
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (aF_bound rate ρ f s t hst Cf CG hf hG _ _ _) (hHb _) (abs_nonneg _)
      ((abs_nonneg _).trans (aF_bound rate ρ f s t hst Cf CG hf hG 0 (0, 0) (0, (0, 0))))
  have : (fun w => aF rate ρ f s t (hist rate z₀ n w n).1 (hist rate z₀ n w n).2
      (fs rate (hist rate z₀ n w n).2 (chain rate n (z₀, w)).2) * Hn (hist rate z₀ n w)) =
      Ψ ∘ (fun w => (hist rate z₀ n w, (chain rate n (z₀, w)).2)) := rfl
  have hΨa : AEStronglyMeasurable Ψ ((muD ρ).map (fun w => (hist rate z₀ n w,
      (chain rate n (z₀, w)).2))) := hΨm.aestronglyMeasurable
  show ∫ w, Ψ (hist rate z₀ n w, (chain rate n (z₀, w)).2) ∂(muD ρ) = 0
  rw [← integral_map hm.aemeasurable hΨa, regen_measure rate ρ hrate z₀ n,
    integral_prod _ hint]
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun h => ?_
  simp only [hΨ, Pi.zero_apply]
  rw [integral_mul_const, onestep_mp rate ρ f s t hrate Cf hf hs hst, zero_mul]

end mp

end K2a
end EthierKurtz
end PartG4

section PartG5
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace Finset
open scoped NNReal ENNReal Topology BigOperators

namespace EthierKurtz
namespace K2a

lemma box_of_finite (f : ℕ × ℕ → ℝ) (hfin : (Function.support f).Finite) :
    ∃ N : ℕ, ∀ y : ℕ × ℕ, (N < y.1 ∨ N < y.2) → f y = 0 := by
  refine ⟨hfin.toFinset.sup (fun y => max y.1 y.2), fun y hy => ?_⟩
  by_contra hne
  have hmem : y ∈ hfin.toFinset := by simpa using hne
  have := Finset.le_sup (f := fun y : ℕ × ℕ => max y.1 y.2) hmem
  rcases hy with h | h <;> omega

lemma bdd_of_box (g : ℕ × ℕ → ℝ) (N : ℕ) (hg : ∀ y : ℕ × ℕ, (N < y.1 ∨ N < y.2) → g y = 0) :
    ∃ C, ∀ y, |g y| ≤ C := by
  refine ⟨∑ y ∈ range (N + 1) ×ˢ range (N + 1), |g y|, fun y => ?_⟩
  by_cases hy : N < y.1 ∨ N < y.2
  · rw [hg y hy, abs_zero]; exact sum_nonneg fun _ _ => abs_nonneg _
  · push Not at hy
    have : y ∈ range (N + 1) ×ˢ range (N + 1) := by
      simp only [mem_product, mem_range]; omega
    exact single_le_sum (f := fun y => |g y|) (fun _ _ => abs_nonneg _) this

variable (rate : Fin 2 → ℝ) (ρ : Fin 2 → Measure (ℕ × ℕ)) [hρ : ∀ i, IsProbabilityMeasure (ρ i)]

lemma gen_bdd (f : ℕ × ℕ → ℝ) (hfin : (Function.support f).Finite) :
    (∃ Cf, ∀ y, |f y| ≤ Cf) ∧ ∃ CG, ∀ y, |twoTypeGenerator rate ρ f y| ≤ CG := by
  obtain ⟨N, hN⟩ := box_of_finite f hfin
  obtain ⟨Cf, hCf⟩ := bdd_of_box f N hN
  refine ⟨⟨Cf, hCf⟩, bdd_of_box _ (N + 1) fun y hy => ?_⟩
  rw [gen_eq rate ρ f y Cf hCf]
  have hy0 : f y = 0 := hN y (by omega)
  have : ∀ r k, f (nxt y r k) = 0 := by
    intro r k
    apply hN
    unfold nxt
    split_ifs <;> simp only <;> omega
  simp [this, hy0]

lemma Mt_zero (f G : ℕ × ℕ → ℝ) (s t : ℝ) (z₀ : ℕ × ℕ) (w : Ω') :
    Mtil f G s t 0 (hist rate z₀ 0 w) = 0 := by
  rw [hist_zero]
  unfold Mtil
  simp [Yr]

lemma T_succ (z₀ : ℕ × ℕ) (n : ℕ) (w : Ω') :
    (hist rate z₀ n w n).1 + (fs rate (hist rate z₀ n w n).2 (chain rate n (z₀, w)).2).1 =
      (St rate z₀ w (n + 1)).time := by
  rw [hist_n, (St_succ_chain rate z₀ w n).2]
  rfl

theorem mp_Omega (hrate : ∀ i, 0 < rate i)
    (hmean : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)) (ρ i)) (z₀ : ℕ × ℕ)
    (f : ℕ × ℕ → ℝ) (hfin : (Function.support f).Finite) (s t : ℝ≥0) (hst : s ≤ t)
    (k : ℕ) (r : Fin k → ℝ≥0) (hr : ∀ i, r i ≤ s) (h : Fin k → (ℕ × ℕ) → ℝ)
    (hh : ∀ i, Measurable (h i) ∧ ∃ C : ℝ, ∀ x, |h i x| ≤ C) :
    Integrable (fun w => f (twoTypeKurtzPath z₀ rate (gs w) (ks w) t) -
      f (twoTypeKurtzPath z₀ rate (gs w) (ks w) s) - ∫ u in (s : ℝ)..(t : ℝ),
        twoTypeGenerator rate ρ f (twoTypeKurtzPath z₀ rate (gs w) (ks w) u.toNNReal)) (muD ρ) ∧
    ∫ w, (f (twoTypeKurtzPath z₀ rate (gs w) (ks w) t) -
      f (twoTypeKurtzPath z₀ rate (gs w) (ks w) s) - ∫ u in (s : ℝ)..(t : ℝ),
        twoTypeGenerator rate ρ f (twoTypeKurtzPath z₀ rate (gs w) (ks w) u.toNNReal)) *
      ∏ i, h i (twoTypeKurtzPath z₀ rate (gs w) (ks w) (r i)) ∂(muD ρ) = 0 := by
  set Gf := twoTypeGenerator rate ρ f
  set Z : ℝ≥0 → Ω' → ℕ × ℕ := fun u w => twoTypeKurtzPath z₀ rate (gs w) (ks w) u with hZ
  set D : Ω' → ℝ := fun w => f (Z t w) - f (Z s w) - ∫ u in (s : ℝ)..(t : ℝ), Gf (Z u.toNNReal w)
    with hD
  obtain ⟨⟨Cf, hCf⟩, ⟨CG, hCG⟩⟩ := gen_bdd rate ρ f hfin
  choose C hC using fun i => (hh i).2
  have hC0 : ∀ i, 0 ≤ C i := fun i => (abs_nonneg _).trans (hC i (0, 0))
  set CH := ∏ i, C i
  have hstR : (s : ℝ) ≤ t := by exact_mod_cast hst
  set B := 2 * Cf + CG * ((t : ℝ) - s)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (Mtil_bound f Gf s t 0 Cf CG hCf hCG hstR
    (fun _ => (0, (0, 0))))
  have hCH0 : 0 ≤ CH := prod_nonneg fun i _ => hC0 i
  -- the history factor
  set H : Ω' → ℝ := fun w => ∏ i, h i (Z (r i) w) with hH
  have hZm : ∀ u, Measurable (Z u) := fun u =>
    (measurable_path rate z₀).comp (measurable_const.prodMk measurable_id)
  have hHm : Measurable H := Finset.measurable_prod _ fun i _ => (hh i).1.comp (hZm (r i))
  have hprod_bd : ∀ (x : Fin k → ℕ × ℕ), |∏ i, h i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hC i _)
  have hHb : ∀ w, |H w| ≤ CH := fun w => hprod_bd (fun i => Z (r i) w)
  set Hn : ℕ → Hist → ℝ := fun n hs => ∏ i, h i (Yr n hs (r i)) with hHn
  have hHnm : ∀ n, Measurable (Hn n) := fun n => Finset.measurable_prod _ fun i _ =>
    (hh i).1.comp ((measurable_Yr n).comp (measurable_id.prodMk measurable_const))
  have hHnb : ∀ n hs, |Hn n hs| ≤ CH := fun n hs => hprod_bd (fun i => Yr n hs (r i))
  -- the truncated martingale
  set Mt : ℕ → Ω' → ℝ := fun n w => Mtil f Gf s t n (hist rate z₀ n w) with hMt
  have hMtm : ∀ n, Measurable (Mt n) := fun n =>
    (measurable_Mtil f Gf s t n).comp (measurable_hist rate z₀ n)
  have hMtb : ∀ n w, |Mt n w| ≤ B := fun n w => Mtil_bound f Gf s t n Cf CG hCf hCG hstR _
  have hFint : ∀ n, Integrable (fun w => Mt n w * H w) (muD ρ) := by
    intro n
    refine Integrable.of_bound ((hMtm n).mul hHm).aestronglyMeasurable (B * CH)
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hMtb n w) (hHb w) (abs_nonneg _) hB0
  have hNE := ae_nonexplosion ρ rate hrate hmean z₀
  -- increments vanish
  have hstep : ∀ n, ∫ w, Mt (n + 1) w * H w ∂(muD ρ) = ∫ w, Mt n w * H w ∂(muD ρ) := by
    intro n
    rw [← sub_eq_zero, ← integral_sub (hFint _) (hFint _)]
    rw [← expect_zero rate z₀ ρ f hrate s t (NNReal.coe_nonneg s) hstR Cf CG hCf hCG n (Hn n)
      (hHnm n) CH (hHnb n)]
    apply integral_congr_ae
    filter_upwards [hNE] with w hw
    have hdiff : Mt (n + 1) w - Mt n w = aF rate ρ f s t (hist rate z₀ n w n).1
        (hist rate z₀ n w n).2 (fs rate (hist rate z₀ n w n).2 (chain rate n (z₀, w)).2) := by
      simp only [hMt]
      rw [hist_succ]
      exact tele f s t rate ρ n CG hCG (NNReal.coe_nonneg s) hstR _ _
    show (Mt (n + 1) w * H w - Mt n w * H w) = _
    rw [← sub_mul, hdiff]
    by_cases ha : aF rate ρ f s t (hist rate z₀ n w n).1 (hist rate z₀ n w n).2
        (fs rate (hist rate z₀ n w n).2 (chain rate n (z₀, w)).2) = 0
    · rw [ha, zero_mul, zero_mul]
    · congr 1
      have hlt : ENNReal.ofReal (s : ℝ) < (St rate z₀ w (n + 1)).time := by
        rw [← T_succ]
        by_contra hc
        exact ha (aF_zero rate ρ f s t hstR _ _ _ (not_lt.1 hc))
      rw [ENNReal.ofReal_coe_nnreal] at hlt
      simp only [hH, hHn]
      apply prod_congr rfl
      intro i _
      show h i (twoTypeKurtzPath z₀ rate (gs w) (ks w) (r i)) = _
      rw [Z_eq_Yr rate z₀ w hw n (r i) (lt_of_le_of_lt (by exact_mod_cast hr i) hlt)]
  have hzero : ∀ n, ∫ w, Mt n w * H w ∂(muD ρ) = 0 := by
    intro n
    induction n with
    | zero => simp [hMt, Mt_zero]
    | succ n ih => rw [hstep n, ih]
  -- convergence
  have hlim : ∀ᵐ w ∂(muD ρ), ∀ᶠ n in atTop, Mt n w = D w := by
    filter_upwards [hNE] with w hw
    obtain ⟨N, hN⟩ := hw t
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have hmono := time_mono rate (gs w) (ks w) z₀
    exact Mt_eq_D rate z₀ ρ f s t hst w hw n (lt_of_lt_of_le hN (hmono hn))
  have hDm : AEStronglyMeasurable D (muD ρ) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := Mt)
      (fun n => (hMtm n).aestronglyMeasurable) ?_
    filter_upwards [hlim] with w hw
    exact tendsto_const_nhds.congr' (hw.mono fun n hn => hn.symm)
  have hDb : ∀ᵐ w ∂(muD ρ), |D w| ≤ B := by
    filter_upwards [hlim] with w hw
    obtain ⟨n, hn⟩ := hw.exists
    rw [← hn]; exact hMtb n w
  refine ⟨Integrable.of_bound hDm B (hDb.mono fun w hw => by rwa [Real.norm_eq_abs]), ?_⟩
  have hT := tendsto_integral_of_dominated_convergence (fun _ => B * CH)
    (F := fun n w => Mt n w * H w) (f := fun w => D w * H w)
    (fun n => (hFint n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hMtb n w) (hHb w) (abs_nonneg _) hB0)
    (by
      filter_upwards [hlim] with w hw
      exact tendsto_const_nhds.congr' (hw.mono fun n hn => by show D w * H w = Mt n w * H w; rw [hn]))
  simp only [hzero] at hT
  exact (tendsto_nhds_unique tendsto_const_nhds hT).symm

end K2a
end EthierKurtz
end PartG5

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators ContDiff

open EthierKurtz

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rate : Fin 2 → ℝ) (hrate : ∀ i, 0 < rate i)
    (ρ : Fin 2 → Measure (ℕ × ℕ)) [∀ i, IsProbabilityMeasure (ρ i)]
    (hmean : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)) (ρ i))
    (D : Ω → (Fin 2 × ℕ → ℝ × (ℕ × ℕ))) (hD : Measurable D)
    (hlaw : Measure.map D P =
      Measure.infinitePi (fun p : Fin 2 × ℕ => (expMeasure 1).prod (ρ p.1)))
    (hpos : ∀ w p, 0 < (D w p).1) (z₀ : ℕ × ℕ) :
    IsTwoTypeBranching rate ρ P (fun t w =>
      twoTypeKurtzPath z₀ rate (fun r i => (D w (r, i)).1) (fun r i => (D w (r, i)).2) t) ∧
    ∀ w, twoTypeKurtzPath z₀ rate (fun r i => (D w (r, i)).1) (fun r i => (D w (r, i)).2) 0
      = z₀ ∧
    ∀ᵐ w ∂P, ∀ u : ℝ≥0, ∃ j, (u : ℝ≥0∞) < (twoTypeKurtzState z₀ rate
      (fun r i => (D w (r, i)).1) (fun r i => (D w (r, i)).2) j).time := by
  have hmap : P.map D = K2a.muD ρ := hlaw
  refine ⟨⟨?_, ?_, ?_⟩, fun w => ⟨?_, ?_⟩⟩
  · exact (K2a.measurable_path rate z₀).comp (measurable_fst.prodMk (hD.comp measurable_snd))
  · intro w
    exact K2a.path_cadlag rate (K2a.gs (D w)) (K2a.ks (D w)) z₀
  · intro f hfin s t hst
    show Integrable _ P ∧ _
    obtain ⟨hI, -⟩ := K2a.mp_Omega rate ρ hrate hmean z₀ f hfin s t hst 0 Fin.elim0
      (fun i => i.elim0) Fin.elim0 (fun i => i.elim0)
    rw [← hmap] at hI
    refine ⟨hI.comp_measurable hD, ?_⟩
    intro k r hr h hh
    obtain ⟨hI', hZ⟩ := K2a.mp_Omega rate ρ hrate hmean z₀ f hfin s t hst k r hr h hh
    have hHm : Measurable (fun x : K2a.Ω' => ∏ i, h i
        (twoTypeKurtzPath z₀ rate (K2a.gs x) (K2a.ks x) (r i))) :=
      Finset.measurable_prod _ fun i _ => (hh i).1.comp
        ((K2a.measurable_path rate z₀).comp (measurable_const.prodMk measurable_id))
    have hA : AEStronglyMeasurable (fun x : K2a.Ω' =>
        (f (twoTypeKurtzPath z₀ rate (K2a.gs x) (K2a.ks x) t) -
          f (twoTypeKurtzPath z₀ rate (K2a.gs x) (K2a.ks x) s) - ∫ u in (s : ℝ)..(t : ℝ),
          twoTypeGenerator rate ρ f (twoTypeKurtzPath z₀ rate (K2a.gs x) (K2a.ks x) u.toNNReal)) *
        ∏ i, h i (twoTypeKurtzPath z₀ rate (K2a.gs x) (K2a.ks x) (r i))) (P.map D) := by
      rw [hmap]; exact hI'.aestronglyMeasurable.mul hHm.aestronglyMeasurable
    have := integral_map hD.aemeasurable hA
    rw [hmap, hZ] at this
    exact this.symm
  · exact K2a.path_zero rate (K2a.gs (D w)) (K2a.ks (D w)) hrate (fun r i => hpos w (r, i)) z₀
  · have h := K2a.ae_nonexplosion ρ rate hrate hmean z₀
    rw [← hmap] at h
    exact ae_of_ae_map (p := fun x : K2a.Ω' => ∀ u : ℝ≥0, ∃ j, (u : ℝ≥0∞) <
      (twoTypeKurtzState z₀ rate (K2a.gs x) (K2a.ks x) j).time) hD.aemeasurable h

