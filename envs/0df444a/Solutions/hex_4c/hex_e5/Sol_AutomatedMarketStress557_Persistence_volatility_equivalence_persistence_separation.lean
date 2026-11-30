-- Prove2me | solution 1 for AutomatedMarketStress557.Persistence.volatility_equivalence_persistence_separation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:30:00.56226+00:00
-- url     : https://prove2.me/submissions/6ec64235-6aa3-4801-ad4d-f2c669372dd3

import Mathlib
import Definitions.hex_55.hex_1e.Def_AutomatedMarketStress557_Persistence_episodeLength

-- ===== module Defs =====
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

namespace AutomatedMarketStress557.Persistence

/-- Canonical path driven by a deterministic initial value `d` and news sequence `x`. -/
def cpath (β s d : ℝ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun t => returns β s (fun _ : ℕ → ℝ => d) (fun n (y : ℕ → ℝ) => y n) t x

/-- Shift of a sequence. -/
def shiftSeq (n : ℕ) (x : ℕ → ℝ) : ℕ → ℝ := fun i => x (n + i)

/-- Canonical iid product law. -/
def canonμ (ν : Measure ℝ) : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => ν)

/-- Geometric law on {1,2,...} ⊆ ℕ∞ with continuation probability `p`. -/
def geomLaw (p : ℝ) : Measure ℕ∞ :=
  Measure.sum (fun k : ℕ => ENNReal.ofReal ((1 - p) * p ^ k) • Measure.dirac (((k + 1 : ℕ) : ℕ∞)))

/-- `E` depends only on the coordinates `< n`. -/
def DepFirst (n : ℕ) (E : Set (ℕ → ℝ)) : Prop :=
  ∀ x y : ℕ → ℝ, (∀ i, i < n → x i = y i) → x ∈ E → y ∈ E

/-- The run length started in stress at time 0 with initial sign -1, as a function of the
news after the entry. -/
def runLen (β s c : ℝ) (y : ℕ → ℝ) : ℕ∞ :=
  nextTime (fun k => 1 ≤ k ∧ ¬ cpath β s (-1) y k < -c) 0

end AutomatedMarketStress557.Persistence
end

-- ===== module PathA =====
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

namespace AutomatedMarketStress557.Persistence

/-! ## nextTime -/

theorem pa_le_nextTime_iff (S : ℕ → Prop) (b a : ℕ∞) :
    a ≤ nextTime S b ↔ ∀ n : ℕ, b ≤ n → S n → a ≤ n := by
  unfold nextTime
  rw [le_sInf_iff]
  constructor
  · intro h n hb hS; exact h _ ⟨n, rfl, hb, hS⟩
  · rintro h _ ⟨n, rfl, hb, hS⟩; exact h n hb hS

theorem pa_cases (x : ℕ∞) : x = ⊤ ∨ ∃ n : ℕ, x = n := by
  induction x using ENat.recTopCoe with
  | top => exact Or.inl rfl
  | coe n => exact Or.inr ⟨n, rfl⟩

theorem nextTime_eq_top_iff (S : ℕ → Prop) (b : ℕ∞) :
    nextTime S b = ⊤ ↔ ∀ n : ℕ, b ≤ n → ¬ S n := by
  rw [← top_le_iff, pa_le_nextTime_iff]
  refine forall_congr' fun n => ?_
  simp

theorem pa_nextTime_top (S : ℕ → Prop) : nextTime S ⊤ = ⊤ :=
  (nextTime_eq_top_iff S ⊤).2 fun n h => absurd h (by simp)

theorem nextTime_eq_coe_iff (S : ℕ → Prop) (b : ℕ∞) (n : ℕ) :
    nextTime S b = n ↔ b ≤ n ∧ S n ∧ ∀ m : ℕ, b ≤ m → m < n → ¬ S m := by
  constructor
  · intro h
    have h1 := (pa_le_nextTime_iff S b n).1 h.ge
    have h2 : ¬ ((n : ℕ∞) + 1 ≤ nextTime S b) := by
      rw [h]; exact (ENat.add_one_le_iff (ENat.coe_ne_top n)).not.mpr (lt_irrefl _)
    rw [pa_le_nextTime_iff] at h2
    simp only [not_forall, not_le] at h2
    obtain ⟨m, hbm, hSm, hm⟩ := h2
    have hmn : m < n + 1 := by exact_mod_cast hm
    have hnm : n ≤ m := by exact_mod_cast h1 m hbm hSm
    have : m = n := by omega
    subst this
    refine ⟨hbm, hSm, fun m' hb' hm' hS' => ?_⟩
    have : m ≤ m' := by exact_mod_cast h1 m' hb' hS'
    omega
  · rintro ⟨hb, hS, hmin⟩
    apply le_antisymm
    · unfold nextTime; exact sInf_le ⟨n, rfl, hb, hS⟩
    · rw [pa_le_nextTime_iff]
      intro m hbm hSm
      by_contra hlt
      have : m < n := by
        have : ¬ (n ≤ m) := fun h' => hlt (by exact_mod_cast h')
        omega
      exact hmin m hbm this hSm

theorem coe_lt_nextTime_iff (S : ℕ → Prop) (b : ℕ∞) (k : ℕ) :
    (k : ℕ∞) < nextTime S b ↔ ∀ n : ℕ, b ≤ n → n ≤ k → ¬ S n := by
  rw [← ENat.add_one_le_iff (ENat.coe_ne_top k), pa_le_nextTime_iff]
  refine forall_congr' fun n => ?_
  constructor
  · intro h hb hk hS
    have : k + 1 ≤ n := by exact_mod_cast h hb hS
    omega
  · intro h hb hS
    by_contra hc
    have : ¬ (k + 1 ≤ n) := fun h' => hc (by exact_mod_cast h')
    exact h hb (by omega) hS

theorem le_nextTime (S : ℕ → Prop) (b : ℕ∞) : b ≤ nextTime S b :=
  (pa_le_nextTime_iff S b b).2 fun _ hb _ => hb

theorem nextTime_add (S : ℕ → Prop) (e : ℕ) (b : ℕ∞) :
    nextTime S ((e : ℕ∞) + b) = (e : ℕ∞) + nextTime (fun k => S (e + k)) b := by
  induction b using ENat.recTopCoe with
  | top => rw [add_top, pa_nextTime_top, pa_nextTime_top, add_top]
  | coe b =>
    rcases pa_cases (nextTime (fun k => S (e + k)) b) with h | ⟨k, h⟩
    · rw [h, add_top]
      rw [nextTime_eq_top_iff] at h ⊢
      intro n hn hS
      have hn' : e + b ≤ n := by exact_mod_cast hn
      exact h (n - e) (by exact_mod_cast (by omega : b ≤ n - e))
        (by rwa [show e + (n - e) = n by omega])
    · rw [h]
      rw [nextTime_eq_coe_iff] at h
      obtain ⟨hb, hS, hmin⟩ := h
      have hb' : b ≤ k := by exact_mod_cast hb
      rw [show ((e : ℕ∞) + (k : ℕ∞)) = ((e + k : ℕ) : ℕ∞) by push_cast; rfl,
        show ((e : ℕ∞) + (b : ℕ∞)) = ((e + b : ℕ) : ℕ∞) by push_cast; rfl,
        nextTime_eq_coe_iff]
      refine ⟨by exact_mod_cast (by omega : e + b ≤ e + k), hS, fun m hm hmk hSm => ?_⟩
      have hm' : e + b ≤ m := by exact_mod_cast hm
      exact hmin (m - e) (by exact_mod_cast (by omega : b ≤ m - e)) (by omega)
        (by rwa [show e + (m - e) = m by omega])

theorem nextTime_congr_of_eq_coe (S S' : ℕ → Prop) (b : ℕ∞) (n : ℕ)
    (h : nextTime S b = n) (hS : ∀ t, t ≤ n → (S t ↔ S' t)) : nextTime S' b = n := by
  rw [nextTime_eq_coe_iff] at h ⊢
  obtain ⟨hb, hSn, hmin⟩ := h
  exact ⟨hb, (hS n le_rfl).1 hSn, fun m hbm hmn hS'm => hmin m hbm hmn ((hS m hmn.le).2 hS'm)⟩

/-! ## Episodes, pathwise -/

theorem pa_entry_zero (r : ℕ → ℝ) (c : ℝ) :
    episodeEntry r c 0 = nextTime (stressed r c) 1 := rfl

theorem pa_entry_succ (r : ℕ → ℝ) (c : ℝ) (j : ℕ) :
    episodeEntry r c (j + 1) = nextTime (stressed r c) (episodeExit r c j + 1) := rfl

theorem pa_exit_def (r : ℕ → ℝ) (c : ℝ) (j : ℕ) :
    episodeExit r c j = nextTime (fun t => ¬ stressed r c t) (episodeEntry r c j) := rfl

theorem pa_length_def (r : ℕ → ℝ) (c : ℝ) (j : ℕ) :
    episodeLength r c j = if episodeEntry r c j = ⊤ then ⊤ else
      nextTime (fun k => ¬ stressed r c ((episodeEntry r c j).toNat + k)) 0 := rfl

theorem pa_stressed_entry (r : ℕ → ℝ) (c : ℝ) (j m : ℕ) (h : episodeEntry r c j = m) :
    stressed r c m := by
  cases j with
  | zero => rw [pa_entry_zero] at h; exact ((nextTime_eq_coe_iff _ _ _).1 h).2.1
  | succ j => rw [pa_entry_succ] at h; exact ((nextTime_eq_coe_iff _ _ _).1 h).2.1

theorem episodeExit_eq_add (r : ℕ → ℝ) (c : ℝ) (j : ℕ) :
    episodeExit r c j = episodeEntry r c j + episodeLength r c j := by
  rcases pa_cases (episodeEntry r c j) with h | ⟨m, h⟩
  · rw [pa_exit_def, pa_length_def, h, pa_nextTime_top]; simp
  · rw [pa_exit_def, pa_length_def, h, if_neg (ENat.coe_ne_top m), ENat.toNat_coe]
    have := nextTime_add (fun t => ¬ stressed r c t) m 0
    rw [add_zero] at this
    exact this

theorem one_le_episodeEntry (r : ℕ → ℝ) (c : ℝ) (j : ℕ) : 1 ≤ episodeEntry r c j := by
  cases j with
  | zero => rw [pa_entry_zero]; exact le_nextTime _ _
  | succ j => rw [pa_entry_succ]; exact le_trans le_add_self (le_nextTime _ _)

theorem one_le_episodeLength (r : ℕ → ℝ) (c : ℝ) (j : ℕ) (h : episodeEntry r c j ≠ ⊤) :
    1 ≤ episodeLength r c j := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, episodeEntry r c j = m := (pa_cases _).resolve_left h
  rw [pa_length_def, if_neg h, hm, ENat.toNat_coe]
  have hS := pa_stressed_entry r c j m hm
  have h0 : ((0 : ℕ) : ℕ∞) < nextTime (fun k => ¬ stressed r c (m + k)) 0 :=
    (coe_lt_nextTime_iff _ _ 0).2 (fun n _ hn => by
      have : n = 0 := by omega
      subst this; simpa using hS)
  have := (ENat.add_one_le_iff (ENat.coe_ne_top 0)).2 h0
  simpa using this

theorem pa_stressed_congr (r r' : ℕ → ℝ) (c : ℝ) (h : ∀ t, 1 ≤ t → r t = r' t) :
    stressed r c = stressed r' c := by
  funext t
  apply propext
  by_cases ht : 1 ≤ t
  · simp [stressed, ht, h t ht]
  · simp [stressed, ht]

/-- Episodes only depend on the path at positive times. -/
theorem episode_congr (r r' : ℕ → ℝ) (c : ℝ) (h : ∀ t, 1 ≤ t → r t = r' t) (j : ℕ) :
    episodeEntry r c j = episodeEntry r' c j ∧ episodeExit r c j = episodeExit r' c j ∧
      episodeLength r c j = episodeLength r' c j := by
  have hS := pa_stressed_congr r r' c h
  have hE : ∀ j, episodeEntry r c j = episodeEntry r' c j := by
    intro j
    induction j with
    | zero => rw [pa_entry_zero, pa_entry_zero, hS]
    | succ j ih => rw [pa_entry_succ, pa_entry_succ, pa_exit_def, pa_exit_def, ih, hS]
  refine ⟨hE j, ?_, ?_⟩
  · rw [pa_exit_def, pa_exit_def, hE j, hS]
  · rw [pa_length_def, pa_length_def, hE j, hS]

/-- After the first exit `e`, the later episodes are the episodes of the shifted path. -/
theorem episode_shift (r : ℕ → ℝ) (c : ℝ) (e : ℕ) (he : episodeExit r c 0 = e) (j : ℕ) :
    episodeEntry r c (j + 1) = (e : ℕ∞) + episodeEntry (fun t => r (e + t)) c j ∧
    episodeExit r c (j + 1) = (e : ℕ∞) + episodeExit (fun t => r (e + t)) c j ∧
    episodeLength r c (j + 1) = episodeLength (fun t => r (e + t)) c j := by
  have hSe : ¬ stressed r c e := by
    rw [pa_exit_def] at he
    exact ((nextTime_eq_coe_iff _ _ _).1 he).2.1
  have hS' : (fun k => stressed r c (e + k)) = stressed (fun t => r (e + t)) c := by
    funext t
    apply propext
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp only [add_zero]
      constructor
      · intro h; exact absurd h hSe
      · intro h; exact absurd h.1 (by norm_num)
    · simp only [stressed]
      constructor
      · rintro ⟨_, h⟩; exact ⟨ht, h⟩
      · rintro ⟨_, h⟩; exact ⟨by omega, h⟩
  have hnS' : (fun k => ¬ stressed r c (e + k)) = fun t => ¬ stressed (fun t => r (e + t)) c t := by
    funext t; exact congrArg Not (congrFun hS' t)
  have hX : ∀ j, episodeEntry r c (j + 1) = (e : ℕ∞) + episodeEntry (fun t => r (e + t)) c j →
      episodeExit r c (j + 1) = (e : ℕ∞) + episodeExit (fun t => r (e + t)) c j := by
    intro j hj
    rw [pa_exit_def, hj, nextTime_add, pa_exit_def]
    exact congrArg (fun S => (e : ℕ∞) + nextTime S _) hnS'
  have hE : ∀ j, episodeEntry r c (j + 1) = (e : ℕ∞) + episodeEntry (fun t => r (e + t)) c j := by
    intro j
    induction j with
    | zero =>
      rw [pa_entry_succ, he, nextTime_add, pa_entry_zero]
      exact congrArg (fun S => (e : ℕ∞) + nextTime S _) hS'
    | succ j ih =>
      rw [pa_entry_succ, hX j ih, add_assoc, nextTime_add, pa_entry_succ (fun t => r (e + t))]
      exact congrArg (fun S => (e : ℕ∞) + nextTime S _) hS'
  refine ⟨hE j, hX j (hE j), ?_⟩
  rw [pa_length_def, pa_length_def, hE j]
  rcases pa_cases (episodeEntry (fun t => r (e + t)) c j) with h | ⟨m, h⟩
  · rw [h, add_top]; simp
  · rw [h, show ((e : ℕ∞) + (m : ℕ∞)) = ((e + m : ℕ) : ℕ∞) by push_cast; rfl,
      if_neg (ENat.coe_ne_top _), if_neg (ENat.coe_ne_top _), ENat.toNat_coe, ENat.toNat_coe]
    congr 1
    funext k
    rw [show e + m + k = e + (m + k) by omega]
    exact congrFun hnS' (m + k)

/-- Prefix agreement up to the first exit. -/
theorem episode0_prefix (r r' : ℕ → ℝ) (c : ℝ) (N : ℕ) (h : ∀ t, t ≤ N → r t = r' t)
    (he : episodeExit r c 0 = N) :
    episodeEntry r' c 0 = episodeEntry r c 0 ∧ episodeExit r' c 0 = N ∧
      episodeLength r' c 0 = episodeLength r c 0 := by
  have hS : ∀ t, t ≤ N → (stressed r c t ↔ stressed r' c t) := fun t ht => by
    simp only [stressed, h t ht]
  have he0 := he
  rw [pa_exit_def] at he
  rcases pa_cases (episodeEntry r c 0) with h0 | ⟨m, hm⟩
  · rw [h0, pa_nextTime_top] at he; exact absurd he (ENat.top_ne_coe N)
  have hmN : m ≤ N := by
    have := le_nextTime (fun t => ¬ stressed r c t) (episodeEntry r c 0)
    rw [he, hm] at this; exact_mod_cast this
  have hm' : episodeEntry r' c 0 = m := by
    rw [pa_entry_zero] at hm ⊢
    exact nextTime_congr_of_eq_coe _ _ _ _ hm (fun t ht => hS t (ht.trans hmN))
  have hx' : episodeExit r' c 0 = N := by
    rw [pa_exit_def, hm']; rw [hm] at he
    exact nextTime_congr_of_eq_coe _ _ _ _ he (fun t ht => not_congr (hS t ht))
  refine ⟨hm'.trans hm.symm, hx', ?_⟩
  have e1 := episodeExit_eq_add r c 0
  have e2 := episodeExit_eq_add r' c 0
  rw [he0, hm] at e1
  rw [hx', hm'] at e2
  exact ENat.add_right_injective_of_ne_top (ENat.coe_ne_top m) (e2.symm.trans e1)

theorem entry0_prefix (r r' : ℕ → ℝ) (c : ℝ) (N : ℕ) (h : ∀ t, t ≤ N → r t = r' t) :
    (episodeEntry r c 0 = N ↔ episodeEntry r' c 0 = N) ∧
    ((N : ℕ∞) < episodeEntry r c 0 ↔ (N : ℕ∞) < episodeEntry r' c 0) := by
  have hS : ∀ t, t ≤ N → (stressed r c t ↔ stressed r' c t) := fun t ht => by
    simp only [stressed, h t ht]
  constructor
  · rw [pa_entry_zero, pa_entry_zero]
    constructor
    · intro h0; exact nextTime_congr_of_eq_coe _ _ _ _ h0 (fun t ht => hS t ht)
    · intro h0; exact nextTime_congr_of_eq_coe _ _ _ _ h0 (fun t ht => (hS t ht).symm)
  · rw [pa_entry_zero, pa_entry_zero, coe_lt_nextTime_iff, coe_lt_nextTime_iff]
    exact forall_congr' fun n => imp_congr_right fun _ =>
      imp_congr_right fun hn => not_congr (hS n hn)

/-- Characterization of the first-entry search. -/
theorem coe_lt_entry0_iff (r : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    (k : ℕ∞) < episodeEntry r c 0 ↔ ∀ t : ℕ, 1 ≤ t → t ≤ k → ¬ r t < -c := by
  rw [pa_entry_zero, coe_lt_nextTime_iff]
  refine forall_congr' fun t => ?_
  constructor
  · intro h h1 hk hr
    exact h (by exact_mod_cast h1) hk ⟨h1, hr⟩
  · intro h h1 hk hs
    exact h hs.1 hk hs.2

/-- The first run length, read from the entry. -/
theorem length0_of_entry (r : ℕ → ℝ) (c : ℝ) (m : ℕ) (hm : episodeEntry r c 0 = m) :
    episodeLength r c 0 = nextTime (fun k => 1 ≤ k ∧ ¬ r (m + k) < -c) 0 := by
  rw [pa_length_def, if_neg (by rw [hm]; exact ENat.coe_ne_top m), hm, ENat.toNat_coe]
  have hS := pa_stressed_entry r c 0 m hm
  congr 1
  funext k
  apply propext
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [add_zero]
    constructor
    · intro h; exact absurd hS h
    · intro h; exact absurd h.1 (by norm_num)
  · simp only [stressed]
    constructor
    · intro h; exact ⟨hk, fun h' => h ⟨by omega, h'⟩⟩
    · rintro ⟨_, h⟩ ⟨_, h'⟩; exact h h'

/-! ## Measurability of episodes -/

theorem pa_meas_nextTime {α : Type*} [MeasurableSpace α] (S : ℕ → α → Prop)
    (hS : ∀ t, Measurable (S t)) (f : α → ℕ∞) (hf : Measurable f) :
    Measurable (fun a => nextTime (fun t => S t a) (f a)) := by
  rw [ENat.measurable_iff]
  intro n
  have : (fun a => nextTime (fun t => S t a) (f a)) ⁻¹' {(n : ℕ∞)} =
      {a | f a ≤ n ∧ S n a ∧ ∀ m : ℕ, f a ≤ m → m < n → ¬ S m a} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
    exact nextTime_eq_coe_iff _ _ _
  rw [this]
  have hfle : ∀ m : ℕ, Measurable (fun a => f a ≤ (m : ℕ∞)) := fun m =>
    measurableSet_setOfPred.1 (hf (MeasurableSet.of_discrete (s := {x : ℕ∞ | x ≤ m})))
  exact measurableSet_setOfPred.2 ((hfle n).and ((hS n).and
    (Measurable.forall fun m => (hfle m).imp (measurable_const.imp (hS m).not))))

theorem pa_meas_stressed {α : Type*} [MeasurableSpace α] (r : α → ℕ → ℝ)
    (hr : ∀ t, Measurable (fun a => r a t)) (c : ℝ) (t : ℕ) :
    Measurable (fun a => stressed (r a) c t) := by
  unfold stressed
  exact measurable_const.and (measurableSet_setOfPred.1 (measurableSet_lt (hr t) measurable_const))

theorem pa_meas_dep {α : Type*} [MeasurableSpace α] (g : α → ℕ∞) (hg : Measurable g)
    (F : ℕ∞ → α → ℕ∞) (hF : ∀ v, Measurable (F v)) : Measurable (fun a => F (g a) a) := by
  apply measurable_to_countable'
  intro x
  have : (fun a => F (g a) a) ⁻¹' {x} = ⋃ v : ℕ∞, g ⁻¹' {v} ∩ (F v) ⁻¹' {x} := by
    ext a; simp
  rw [this]
  exact MeasurableSet.iUnion fun v =>
    (hg (measurableSet_singleton v)).inter (hF v (measurableSet_singleton x))

theorem measurable_episodeEntry {α : Type*} [MeasurableSpace α] (r : α → ℕ → ℝ)
    (hr : ∀ t, Measurable (fun a => r a t)) (c : ℝ) (j : ℕ) :
    Measurable (fun a => episodeEntry (r a) c j) := by
  induction j with
  | zero =>
    exact pa_meas_nextTime (fun t a => stressed (r a) c t) (pa_meas_stressed r hr c)
      (fun _ => 1) measurable_const
  | succ j ih =>
    exact pa_meas_nextTime (fun t a => stressed (r a) c t) (pa_meas_stressed r hr c) _
      ((Measurable.of_discrete (f := fun x : ℕ∞ => x + 1)).comp
        (pa_meas_nextTime (fun t a => ¬ stressed (r a) c t)
          (fun t => (pa_meas_stressed r hr c t).not) _ ih))

theorem measurable_episodeExit {α : Type*} [MeasurableSpace α] (r : α → ℕ → ℝ)
    (hr : ∀ t, Measurable (fun a => r a t)) (c : ℝ) (j : ℕ) :
    Measurable (fun a => episodeExit (r a) c j) :=
  pa_meas_nextTime (fun t a => ¬ stressed (r a) c t)
    (fun t => (pa_meas_stressed r hr c t).not) _ (measurable_episodeEntry r hr c j)

theorem measurable_episodeLength {α : Type*} [MeasurableSpace α] (r : α → ℕ → ℝ)
    (hr : ∀ t, Measurable (fun a => r a t)) (c : ℝ) (j : ℕ) :
    Measurable (fun a => episodeLength (r a) c j) := by
  refine pa_meas_dep (fun a => episodeEntry (r a) c j) (measurable_episodeEntry r hr c j)
    (fun v a => if v = ⊤ then ⊤ else
      nextTime (fun k => ¬ stressed (r a) c (v.toNat + k)) 0) (fun v => ?_)
  by_cases hv : v = ⊤
  · have : (fun a => if v = ⊤ then (⊤ : ℕ∞) else
        nextTime (fun k => ¬ stressed (r a) c (v.toNat + k)) 0) = fun _ => ⊤ :=
      funext fun a => if_pos hv
    rw [this]; exact measurable_const
  · have : (fun a => if v = ⊤ then (⊤ : ℕ∞) else
        nextTime (fun k => ¬ stressed (r a) c (v.toNat + k)) 0) =
        fun a => nextTime (fun k => ¬ stressed (r a) c (v.toNat + k)) 0 :=
      funext fun a => if_neg hv
    rw [this]
    exact pa_meas_nextTime (fun k a => ¬ stressed (r a) c (v.toNat + k))
      (fun k => (pa_meas_stressed r hr c _).not) (fun _ => 0) measurable_const

end AutomatedMarketStress557.Persistence
end

-- ===== module PathB =====
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

namespace AutomatedMarketStress557.Persistence

/-! ## Canonical path -/

theorem cpath_zero (β s d : ℝ) (x : ℕ → ℝ) : cpath β s d x 0 = d := rfl

theorem cpath_succ (β s d : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    cpath β s d x (t + 1) = β * sign (cpath β s d x t) + s * x t := rfl

theorem cpath_shift (β s d : ℝ) (x : ℕ → ℝ) (e t : ℕ) :
    cpath β s d x (e + t) = cpath β s (cpath β s d x e) (shiftSeq e x) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc, cpath_succ, cpath_succ, ih]
    rfl

theorem cpath_sign (β s d d' : ℝ) (x : ℕ → ℝ) (hd : sign d = sign d') (t : ℕ) (ht : 1 ≤ t) :
    cpath β s d x t = cpath β s d' x t := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  induction t with
  | zero => rw [cpath_succ, cpath_succ, cpath_zero, cpath_zero, hd]
  | succ t ih => rw [cpath_succ, cpath_succ β s d', ih (by omega)]

theorem cpath_prefix (β s d : ℝ) (x y : ℕ → ℝ) (N : ℕ) (h : ∀ i, i < N → x i = y i)
    (t : ℕ) (ht : t ≤ N) : cpath β s d x t = cpath β s d y t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [cpath_succ, cpath_succ, ih (by omega), h t (by omega)]

theorem returns_eq_cpath {Ω : Type*} (β s : ℝ) (d₀ : Ω → ℝ) (ξ : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    returns β s d₀ ξ t ω = cpath β s (d₀ ω) (fun n => ξ n ω) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show β * sign (returns β s d₀ ξ t ω) + s * ξ t ω = _
    rw [ih, cpath_succ]

theorem sign_eq_or (x : ℝ) : sign x = -1 ∨ sign x = 1 := by
  unfold sign; split_ifs <;> simp

theorem sign_of_neg {x : ℝ} (hx : x < 0) : sign x = -1 := by
  unfold sign; simp [hx]

theorem measurable_sign : Measurable sign := by
  unfold sign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    measurable_const

theorem pb_run (β s c : ℝ) (hs : 0 < s) (hc : 0 ≤ c) (y : ℕ → ℝ) (k : ℕ) :
    (∀ n, 1 ≤ n → n ≤ k → cpath β s (-1) y n < -c) ↔ ∀ i, i < k → y i < (β - c) / s := by
  induction k with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _ n h1 h2; omega
  | succ k ih =>
    constructor
    · intro h i hi
      have hk : ∀ n, 1 ≤ n → n ≤ k → cpath β s (-1) y n < -c :=
        fun n h1 h2 => h n h1 (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih.mp hk i hi
      · have hsg : sign (cpath β s (-1) y i) = -1 := by
          rcases Nat.eq_zero_or_pos i with h0 | h0
          · subst h0; rw [cpath_zero]; exact sign_of_neg (by norm_num)
          · exact sign_of_neg (by linarith [hk i h0 le_rfl])
        have := h (i + 1) (by omega) le_rfl
        rw [cpath_succ, hsg] at this
        rw [lt_div_iff₀ hs]
        linarith
    · intro h n h1 h2
      rcases Nat.lt_or_ge n (k + 1) with hn | hn
      · exact ih.mpr (fun i hi => h i (by omega)) n h1 (by omega)
      · have hn' : n = k + 1 := by omega
        subst hn'
        have hk := ih.mpr (fun i hi => h i (by omega))
        have hsg : sign (cpath β s (-1) y k) = -1 := by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · subst h0; rw [cpath_zero]; exact sign_of_neg (by norm_num)
          · exact sign_of_neg (by linarith [hk k h0 le_rfl])
        have hy := h k (by omega)
        rw [lt_div_iff₀ hs] at hy
        rw [cpath_succ, hsg]
        linarith

/-- After entering stress (sign -1), the run continues while the news stays below
`(β - c)/s`. -/
theorem runLen_coe_lt_iff (β s c : ℝ) (hs : 0 < s) (hc : 0 ≤ c) (y : ℕ → ℝ) (k : ℕ) :
    (k : ℕ∞) < runLen β s c y ↔ ∀ i, i < k → y i < (β - c) / s := by
  rw [runLen, coe_lt_nextTime_iff, ← pb_run β s c hs hc y k]
  constructor
  · intro h n hn hnk
    have := h n bot_le hnk
    by_contra hh
    exact this ⟨hn, hh⟩
  · intro h n _ hnk hS
    exact hS.2 (h n hS.1 hnk)

theorem one_le_runLen (β s c : ℝ) (y : ℕ → ℝ) : 1 ≤ runLen β s c y := by
  have h : ((0 : ℕ) : ℕ∞) < runLen β s c y := by
    rw [runLen, coe_lt_nextTime_iff]
    intro n _ hn hS
    have : n = 0 := by omega
    subst this
    exact absurd hS.1 (by norm_num)
  exact Order.one_le_iff_pos.mpr (by simpa using h)

/-- On entry at `m`, the first run length is `runLen` of the shifted news. -/
theorem length0_eq_runLen (β s c d : ℝ) (hc : 0 ≤ c) (x : ℕ → ℝ) (m : ℕ)
    (hm : episodeEntry (cpath β s d x) c 0 = m) :
    episodeLength (cpath β s d x) c 0 = runLen β s c (shiftSeq m x) := by
  rw [length0_of_entry _ c m hm, runLen]
  have hst : cpath β s d x m < -c := by
    have h1 : nextTime (stressed (cpath β s d x) c) 1 = m := hm
    rw [nextTime_eq_coe_iff] at h1
    exact h1.2.1.2
  have hsg : sign (cpath β s d x m) = sign (-1) := by
    rw [sign_of_neg (by linarith), sign_of_neg (by norm_num)]
  congr 1
  funext k
  apply propext
  constructor
  · rintro ⟨hk, h⟩
    refine ⟨hk, ?_⟩
    rwa [cpath_shift, cpath_sign β s _ (-1) _ hsg k hk] at h
  · rintro ⟨hk, h⟩
    refine ⟨hk, ?_⟩
    rwa [cpath_shift, cpath_sign β s _ (-1) _ hsg k hk]

/-! ## Measurability -/

theorem measurable_cpath (β s d : ℝ) (t : ℕ) : Measurable (fun x : ℕ → ℝ => cpath β s d x t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    simp only [cpath_succ]
    exact (measurable_const.mul (measurable_sign.comp ih)).add
      (measurable_const.mul (measurable_pi_apply t))

theorem measurable_cpath_pair (β s : ℝ) (t : ℕ) :
    Measurable (fun z : ℝ × (ℕ → ℝ) => cpath β s z.1 z.2 t) := by
  induction t with
  | zero => exact measurable_fst
  | succ t ih =>
    simp only [cpath_succ]
    exact (measurable_const.mul (measurable_sign.comp ih)).add
      (measurable_const.mul ((measurable_pi_apply t).comp measurable_snd))

theorem pb_mS (β s c : ℝ) (n : ℕ) :
    MeasurableSet {y : ℕ → ℝ | 1 ≤ n ∧ ¬ cpath β s (-1) y n < -c} := by
  by_cases h : 1 ≤ n
  · simp only [h, true_and, not_lt]
    exact measurableSet_le measurable_const (measurable_cpath _ _ _ _)
  · simp [h]

theorem measurable_runLen (β s c : ℝ) : Measurable (runLen β s c) := by
  rw [ENat.measurable_iff]
  intro n
  have : runLen β s c ⁻¹' {(n : ℕ∞)} = {y | 1 ≤ n ∧ ¬ cpath β s (-1) y n < -c} ∩
      ⋂ m ∈ Finset.range n, {y | 1 ≤ m ∧ ¬ cpath β s (-1) y m < -c}ᶜ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, runLen, nextTime_eq_coe_iff,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_range, Set.mem_compl_iff]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨h1, fun m hm => h2 m bot_le hm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨bot_le, h1, fun m _ hm => h2 m hm⟩
  rw [this]
  exact (pb_mS β s c n).inter
    (MeasurableSet.biInter (Finset.countable_toSet _) fun m _ => (pb_mS β s c m).compl)

theorem measurable_shiftSeq (n : ℕ) : Measurable (shiftSeq n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (n + i)

end AutomatedMarketStress557.Persistence
end

-- ===== module Indep =====
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

namespace AutomatedMarketStress557.Persistence

instance canonμ_isProb (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (canonμ ν) := by
  unfold canonμ; infer_instance

theorem ind_measurable_shiftSeq (n : ℕ) : Measurable (shiftSeq n) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (n + i))

theorem canonμ_map_shift (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    (canonμ ν).map (shiftSeq n) = canonμ ν := by
  unfold canonμ shiftSeq
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν) (f := fun i => n + i)
    (fun a b h => by simpa using h)

/-- Strong-Markov workhorse: an event depending on the first `n` coordinates is
independent of the shifted sequence. -/
theorem indep_shift (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) (E : Set (ℕ → ℝ))
    (hE : MeasurableSet E) (hdep : DepFirst n E) (B : Set (ℕ → ℝ)) (hB : MeasurableSet B) :
    canonμ ν (E ∩ shiftSeq n ⁻¹' B) = canonμ ν E * canonμ ν B := by
  let m : ℕ → MeasurableSpace (ℕ → ℝ) := fun i => MeasurableSpace.comap (fun x => x i) inferInstance
  have h_le : ∀ i, m i ≤ MeasurableSpace.pi := fun i => (measurable_pi_apply i).comap_le
  have h_indep : iIndep m (canonμ ν) :=
    (iIndepFun_iff_iIndep _ _ _).1
      (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ (y : ℝ) => y) (fun _ => measurable_id))
  have hI := indep_iSup_of_disjoint h_le h_indep
    (S := {i | i < n}) (T := {i | n ≤ i})
    (Set.disjoint_left.2 fun i (h1 : i < n) (h2 : n ≤ i) => absurd h1 (not_lt.2 h2))
  rw [Indep_iff] at hI
  -- E is measurable for the first σ-algebra
  let π : (ℕ → ℝ) → (ℕ → ℝ) := fun x i => if i < n then x i else 0
  have hπ : Measurable[⨆ i ∈ {i | i < n}, m i] π := by
    refine @measurable_pi_lambda _ _ _ (⨆ i ∈ {i | i < n}, m i) _ π (fun i => ?_)
    by_cases hi : i < n
    · have : (fun x : ℕ → ℝ => π x i) = fun x => x i := by
        funext x; simp [π, hi]
      rw [this, measurable_iff_comap_le]
      exact le_iSup₂ (f := fun i (_ : i ∈ {i | i < n}) => m i) i hi
    · have : (fun x : ℕ → ℝ => π x i) = fun _ => 0 := by
        funext x; simp [π, hi]
      rw [this]; exact measurable_const
  have hEπ : π ⁻¹' E = E := by
    ext x
    simp only [Set.mem_preimage]
    constructor
    · intro h; exact hdep (π x) x (fun i hi => by simp [π, hi]) h
    · intro h; exact hdep x (π x) (fun i hi => by simp [π, hi]) h
  have hE1 : MeasurableSet[⨆ i ∈ {i | i < n}, m i] E := by
    rw [← hEπ]; exact hπ hE
  have hsh : Measurable[⨆ i ∈ {i | n ≤ i}, m i] (shiftSeq n) := by
    refine @measurable_pi_lambda _ _ _ (⨆ i ∈ {i | n ≤ i}, m i) _ (shiftSeq n) (fun i => ?_)
    show Measurable[⨆ i ∈ {i | n ≤ i}, m i] (fun x : ℕ → ℝ => x (n + i))
    rw [measurable_iff_comap_le]
    exact le_iSup₂ (f := fun i (_ : i ∈ {i | n ≤ i}) => m i) (n + i) (Nat.le_add_right n i)
  rw [hI E (shiftSeq n ⁻¹' B) hE1 (hsh hB)]
  congr 1
  rw [← Measure.map_apply (ind_measurable_shiftSeq n) hB, canonμ_map_shift]

theorem canonμ_coord (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) (C : Set ℝ)
    (hC : MeasurableSet C) : canonμ ν {x | x n ∈ C} = ν C := by
  have h := Measure.infinitePi_map_eval (μ := fun _ : ℕ => ν) n
  rw [Measure.ext_iff] at h
  have h2 := h C hC
  rw [Measure.map_apply (measurable_pi_apply n) hC] at h2
  exact h2

/-- Product box formula. -/
theorem canonμ_box (ν : Measure ℝ) [IsProbabilityMeasure ν] (k : ℕ) (C : ℕ → Set ℝ)
    (hC : ∀ i, MeasurableSet (C i)) :
    canonμ ν {x | ∀ i, i < k → x i ∈ C i} = ∏ i ∈ Finset.range k, ν (C i) := by
  have : {x : ℕ → ℝ | ∀ i, i < k → x i ∈ C i} = Set.pi (↑(Finset.range k)) C := by
    ext x; simp [Set.mem_pi]
  rw [this]
  unfold canonμ
  exact Measure.infinitePi_pi (μ := fun _ : ℕ => ν) (fun i _ => hC i)

/-- The joint law of the initial sign and the news sequence. -/
theorem law_pair {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (d₀ : Ω → ℝ) (ξ : ℕ → Ω → ℝ)
    (hM : Model P ν d₀ ξ) :
    HasLaw (fun ω => (d₀ ω, fun n => ξ n ω)) (fairSignLaw.prod (canonμ ν)) P := by
  obtain ⟨-, -, -, hξ, hind, hd, hdξ⟩ := hM
  have hξm : AEMeasurable (fun ω n => ξ n ω) P :=
    aemeasurable_pi_iff.2 fun n => (hξ n).aemeasurable
  have hlawξ : P.map (fun ω n => ξ n ω) = canonμ ν := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map₀' (fun n => (hξ n).aemeasurable)).1 hind]
    simp only [(hξ _).map_eq]
    rfl
  refine ⟨hd.aemeasurable.prodMk hξm, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hd.aemeasurable hξm).1 hdξ, hd.map_eq, hlawξ]

theorem fair_prod_apply (ν : Measure ℝ) [IsProbabilityMeasure ν] (E : Set (ℝ × (ℕ → ℝ)))
    (hE : MeasurableSet E) :
    (fairSignLaw.prod (canonμ ν)) E =
      (1 / 2 : ℝ≥0∞) * canonμ ν {x | ((-1 : ℝ), x) ∈ E} +
      (1 / 2 : ℝ≥0∞) * canonμ ν {x | ((1 : ℝ), x) ∈ E} := by
  rw [Measure.prod_apply hE]
  unfold fairSignLaw
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  rfl

/-- Transfer of event probabilities from the model to the canonical space. -/
theorem prob_transfer {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (d₀ : Ω → ℝ) (ξ : ℕ → Ω → ℝ)
    (hM : Model P ν d₀ ξ) (E : Set (ℝ × (ℕ → ℝ))) (hE : MeasurableSet E) :
    P {ω | (d₀ ω, fun n => ξ n ω) ∈ E} =
      (1 / 2 : ℝ≥0∞) * canonμ ν {x | ((-1 : ℝ), x) ∈ E} +
      (1 / 2 : ℝ≥0∞) * canonμ ν {x | ((1 : ℝ), x) ∈ E} := by
  have h := law_pair P ν d₀ ξ hM
  rw [← fair_prod_apply ν E hE, ← h.map_eq, Measure.map_apply₀ h.aemeasurable hE.nullMeasurableSet]
  rfl

end AutomatedMarketStress557.Persistence
end

-- ===== module Geom =====
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

namespace AutomatedMarketStress557.Persistence

open Classical in
theorem geomLaw_apply (p : ℝ) (A : Set ℕ∞) :
    geomLaw p A = ∑' k : ℕ, if (((k + 1 : ℕ) : ℕ∞) ∈ A) then ENNReal.ofReal ((1 - p) * p ^ k) else 0 := by
  unfold geomLaw
  rw [Measure.sum_apply _ (MeasurableSet.of_discrete)]
  congr 1; funext k
  rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
  by_cases h : ((k + 1 : ℕ) : ℕ∞) ∈ A
  · rw [Set.indicator_of_mem h, if_pos h]; simp
  · rw [Set.indicator_of_notMem h, if_neg h]; simp

open Classical in
theorem geo_apply_real (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (A : Set ℕ∞) :
    geomLaw p A = ENNReal.ofReal (∑' k : ℕ,
      if (((k + 1 : ℕ) : ℕ∞) ∈ A) then (1 - p) * p ^ k else 0) := by
  rw [geomLaw_apply]
  have hnn : ∀ k : ℕ, 0 ≤ (if (((k + 1 : ℕ) : ℕ∞) ∈ A) then (1 - p) * p ^ k else 0) := by
    intro k; split_ifs
    · exact mul_nonneg (by linarith) (pow_nonneg hp0 k)
    · exact le_refl _
  have hsum : Summable (fun k : ℕ => (1 - p) * p ^ k) :=
    (summable_geometric_of_lt_one hp0 hp1).mul_left _
  have hs2 : Summable (fun k : ℕ =>
      if (((k + 1 : ℕ) : ℕ∞) ∈ A) then (1 - p) * p ^ k else 0) := by
    refine Summable.of_nonneg_of_le hnn (fun k => ?_) hsum
    split_ifs
    · exact le_refl _
    · exact mul_nonneg (by linarith) (pow_nonneg hp0 k)
  rw [ENNReal.ofReal_tsum_of_nonneg hnn hs2]
  congr 1; funext k
  split_ifs <;> simp

theorem geomLaw_univ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) : geomLaw p Set.univ = 1 := by
  rw [geo_apply_real p hp0 hp1]
  simp only [Set.mem_univ, if_true]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hp0 hp1, mul_inv_cancel₀ (by linarith)]
  simp

theorem geomLaw_isProb (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) : IsProbabilityMeasure (geomLaw p) :=
  ⟨geomLaw_univ p hp0 hp1⟩

theorem geomLaw_gt (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (k : ℕ) :
    geomLaw p {l | (k : ℕ∞) < l} = ENNReal.ofReal (p ^ k) := by
  classical
  rw [geo_apply_real p hp0 hp1]
  congr 1
  have hmem : ∀ j : ℕ, (((j + 1 : ℕ) : ℕ∞) ∈ {l : ℕ∞ | (k : ℕ∞) < l}) ↔ k ≤ j := by
    intro j
    simp only [Set.mem_ofPred_eq, Nat.cast_lt]
    omega
  simp_rw [hmem]
  have hg : HasSum (fun n : ℕ => (fun j : ℕ => if k ≤ j then (1 - p) * p ^ j else 0) (n + k))
      (p ^ k - ∑ i ∈ Finset.range k, (fun j : ℕ => if k ≤ j then (1 - p) * p ^ j else 0) i) := by
    have h0 : ∑ i ∈ Finset.range k, (fun j : ℕ => if k ≤ j then (1 - p) * p ^ j else 0) i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_range] at hi
      simp only [show ¬ k ≤ i by omega, if_false]
    rw [h0, sub_zero]
    have : (fun n : ℕ => (fun j : ℕ => if k ≤ j then (1 - p) * p ^ j else 0) (n + k)) =
        fun n => ((1 - p) * p ^ k) * p ^ n := by
      funext n
      simp only [show k ≤ n + k by omega, if_true]
      ring
    rw [this]
    have h1 := (hasSum_geometric_of_lt_one hp0 hp1).mul_left ((1 - p) * p ^ k)
    have e : (1 - p) * p ^ k * (1 - p)⁻¹ = p ^ k := by
      rw [mul_comm (1 - p) (p ^ k), mul_assoc, mul_inv_cancel₀ (by linarith : (1 - p) ≠ 0), mul_one]
    rw [e] at h1; exact h1
  exact ((hasSum_nat_add_iff' k).mp hg).tsum_eq

theorem geomLaw_singleton (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (k : ℕ) :
    geomLaw p {((k + 1 : ℕ) : ℕ∞)} = ENNReal.ofReal ((1 - p) * p ^ k) := by
  classical
  rw [geomLaw_apply]
  have hmem : ∀ j : ℕ, (((j + 1 : ℕ) : ℕ∞) ∈ ({((k + 1 : ℕ) : ℕ∞)} : Set ℕ∞)) ↔ j = k := by
    intro j
    simp only [Set.mem_singleton_iff, Nat.cast_inj]
    omega
  simp_rw [hmem]
  exact tsum_ite_eq k _

theorem geomLaw_top (p : ℝ) : geomLaw p {⊤} = 0 := by
  classical
  rw [geomLaw_apply]
  simp

theorem measurable_lengthValue : Measurable lengthValue := measurable_from_top

theorem geo_lengthValue_coe (k : ℕ) : lengthValue ((k : ℕ) : ℕ∞) = (k : ℝ≥0∞) := by
  unfold lengthValue
  simp

theorem lintegral_lengthValue_geomLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∫⁻ l, lengthValue l ∂(geomLaw p) = ENNReal.ofReal (1 / (1 - p)) := by
  unfold geomLaw
  rw [lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, geo_lengthValue_coe, smul_eq_mul]
  have hnn : ∀ k : ℕ, 0 ≤ (1 - p) * p ^ k * ((k : ℝ) + 1) := fun k =>
    mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hp0 k)) (by positivity)
  have hnorm : ‖p‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hp0]; exact hp1
  have hA : HasSum (fun k : ℕ => (k : ℝ) * p ^ k + p ^ k) (p / (1 - p) ^ 2 + (1 - p)⁻¹) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add (hasSum_geometric_of_lt_one hp0 hp1)
  have hB : HasSum (fun k : ℕ => (1 - p) * p ^ k * ((k : ℝ) + 1)) (1 / (1 - p)) := by
    have h := hA.mul_left (1 - p)
    have hne : (1 - p) ≠ 0 := by linarith
    have e1 : (fun k : ℕ => (1 - p) * p ^ k * ((k : ℝ) + 1)) =
        fun i : ℕ => (1 - p) * ((i : ℝ) * p ^ i + p ^ i) := by funext k; ring
    have e2 : 1 / (1 - p) = (1 - p) * (p / (1 - p) ^ 2 + (1 - p)⁻¹) := by
      field_simp
      ring
    rw [e1, e2]; exact h
  have heq : (fun k : ℕ => ENNReal.ofReal ((1 - p) * p ^ k) * ((k + 1 : ℕ) : ℝ≥0∞)) =
      fun k : ℕ => ENNReal.ofReal ((1 - p) * p ^ k * ((k : ℝ) + 1)) := by
    funext k
    rw [ENNReal.ofReal_mul (mul_nonneg (by linarith) (pow_nonneg hp0 k))]
    congr 1
    rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg hnn hB.summable, hB.tsum_eq]

end AutomatedMarketStress557.Persistence
end

-- ===== module Law =====
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

namespace AutomatedMarketStress557.Persistence

theorem law_singleton (ν : Measure ℝ) [IsProbabilityMeasure ν] (hcont : Continuous (cdf ν))
    (a : ℝ) : ν {a} = 0 := by
  have h := (cdf ν).measure_singleton a
  rw [measure_cdf] at h
  rw [h, (Monotone.continuousWithinAt_Iio_iff_leftLim_eq (cdf ν).mono).1
    hcont.continuousAt.continuousWithinAt]
  simp

theorem law_Iio (ν : Measure ℝ) [IsProbabilityMeasure ν] (hcont : Continuous (cdf ν))
    (a : ℝ) : ν (Set.Iio a) = ENNReal.ofReal (cdf ν a) := by
  apply le_antisymm
  · rw [ofReal_cdf]; exact measure_mono Set.Iio_subset_Iic_self
  · rw [ofReal_cdf, ← Set.Iio_union_right]
    calc ν (Set.Iio a ∪ {a}) ≤ ν (Set.Iio a) + ν {a} := measure_union_le _ _
      _ = ν (Set.Iio a) := by rw [law_singleton ν hcont, add_zero]

theorem law_Ici (ν : Measure ℝ) [IsProbabilityMeasure ν] (hcont : Continuous (cdf ν))
    (a : ℝ) : ν (Set.Ici a) = 1 - ENNReal.ofReal (cdf ν a) := by
  rw [← law_Iio ν hcont, ← Set.compl_Iio, prob_compl_eq_one_sub measurableSet_Iio]

theorem law_cdf_pos (ν : Measure ℝ) (hmono : StrictMono (cdf ν)) (a : ℝ) : 0 < cdf ν a :=
  lt_of_le_of_lt (cdf_nonneg ν (a - 1)) (hmono (by linarith))

theorem law_cdf_lt_one (ν : Measure ℝ) (hmono : StrictMono (cdf ν)) (a : ℝ) : cdf ν a < 1 :=
  lt_of_lt_of_le (hmono (show a < a + 1 by linarith)) (cdf_le_one ν _)

theorem law_meas_entry (β s c d : ℝ) (j : ℕ) :
    Measurable (fun x : ℕ → ℝ => episodeEntry (cpath β s d x) c j) :=
  measurable_episodeEntry (fun x => cpath β s d x) (fun t => measurable_cpath β s d t) c j

theorem law_meas_exit (β s c d : ℝ) (j : ℕ) :
    Measurable (fun x : ℕ → ℝ => episodeExit (cpath β s d x) c j) :=
  measurable_episodeExit (fun x => cpath β s d x) (fun t => measurable_cpath β s d t) c j

theorem law_meas_len (β s c d : ℝ) (j : ℕ) :
    Measurable (fun x : ℕ → ℝ => episodeLength (cpath β s d x) c j) :=
  measurable_episodeLength (fun x => cpath β s d x) (fun t => measurable_cpath β s d t) c j

theorem law_sign_sign (z : ℝ) : sign (sign z) = sign z := by
  rcases sign_eq_or z with h | h
  · rw [h]; exact sign_of_neg (by norm_num)
  · rw [h]; unfold sign; norm_num

theorem law_add_lt_top (e : ℕ) (v : ℕ∞) : (e : ℕ∞) + v < ⊤ ↔ v < ⊤ := by
  simp [ENat.coe_lt_top]

theorem law_entry_tail (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (cdf ν)) (hmono : StrictMono (cdf ν))
    (β s c : ℝ) (hs : 0 < s) (hc : 0 ≤ c) (d : ℝ) (k : ℕ) :
    canonμ ν {x | (k : ℕ∞) < episodeEntry (cpath β s d x) c 0} ≤
      ENNReal.ofReal ((1 - min (cdf ν ((-c - β) / s)) (cdf ν ((β - c) / s))) ^ k) := by
  set q := min (cdf ν ((-c - β) / s)) (cdf ν ((β - c) / s)) with hq
  have hq0 : 0 ≤ q := le_min (cdf_nonneg _ _) (cdf_nonneg _ _)
  have hq1 : q ≤ 1 := le_trans (min_le_left _ _) (cdf_le_one _ _)
  induction k with
  | zero => simpa using prob_le_one
  | succ k ih =>
    set E : ℝ → Set (ℕ → ℝ) := fun d' =>
      {x | (k : ℕ∞) < episodeEntry (cpath β s d x) c 0 ∧ sign (cpath β s d x k) = d'} with hE
    have hEm : ∀ d', MeasurableSet (E d') := fun d' =>
      ((law_meas_entry β s c d 0) (MeasurableSet.of_discrete :
        MeasurableSet {l : ℕ∞ | (k : ℕ∞) < l})).inter
        ((measurable_sign.comp (measurable_cpath β s d k)) (measurableSet_singleton d'))
    have hEd : ∀ d', DepFirst k (E d') := by
      intro d' x y hxy hx
      have hp : ∀ t, t ≤ k → cpath β s d x t = cpath β s d y t :=
        fun t ht => cpath_prefix β s d x y k hxy t ht
      refine ⟨(entry0_prefix _ _ c k hp).2.1 hx.1, ?_⟩
      rw [← hp k le_rfl]; exact hx.2
    set B1 : Set (ℕ → ℝ) := {y | y 0 ∈ Set.Ici ((-c - β) / s)}
    set B2 : Set (ℕ → ℝ) := {y | y 0 ∈ Set.Ici ((β - c) / s)}
    have hB1 : MeasurableSet B1 := (measurable_pi_apply 0) measurableSet_Ici
    have hB2 : MeasurableSet B2 := (measurable_pi_apply 0) measurableSet_Ici
    have hsub : {x | ((k + 1 : ℕ) : ℕ∞) < episodeEntry (cpath β s d x) c 0} ⊆
        (E (-1) ∩ shiftSeq k ⁻¹' B2) ∪ (E 1 ∩ shiftSeq k ⁻¹' B1) := by
      intro x hx
      simp only [Set.mem_setOf_eq, coe_lt_entry0_iff] at hx
      have hk : (k : ℕ∞) < episodeEntry (cpath β s d x) c 0 := by
        rw [coe_lt_entry0_iff]; intro t h1 h2; exact hx t h1 (by omega)
      have hnext := hx (k + 1) (by omega) le_rfl
      rw [cpath_succ] at hnext
      have hx0 : shiftSeq k x 0 = x k := by simp [shiftSeq]
      rcases sign_eq_or (cpath β s d x k) with h | h
      · left
        refine ⟨⟨hk, h⟩, ?_⟩
        simp only [Set.mem_preimage, B2, Set.mem_setOf_eq, Set.mem_Ici, hx0]
        rw [h] at hnext
        rw [div_le_iff₀ hs]; linarith
      · right
        refine ⟨⟨hk, h⟩, ?_⟩
        simp only [Set.mem_preimage, B1, Set.mem_setOf_eq, Set.mem_Ici, hx0]
        rw [h] at hnext
        rw [div_le_iff₀ hs]; linarith
    have hμB1 : canonμ ν B1 ≤ 1 - ENNReal.ofReal q := by
      rw [canonμ_coord ν 0 _ measurableSet_Ici, law_Ici ν hcont]
      exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (min_le_left _ _)) _
    have hμB2 : canonμ ν B2 ≤ 1 - ENNReal.ofReal q := by
      rw [canonμ_coord ν 0 _ measurableSet_Ici, law_Ici ν hcont]
      exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _
    have hdisj : Disjoint (E (-1)) (E 1) := by
      rw [Set.disjoint_left]; intro x h1 h2
      have := h1.2.symm.trans h2.2; norm_num at this
    have hunion : canonμ ν (E (-1)) + canonμ ν (E 1) ≤
        canonμ ν {x | (k : ℕ∞) < episodeEntry (cpath β s d x) c 0} := by
      rw [← measure_union hdisj (hEm 1)]
      exact measure_mono (fun x hx => by rcases hx with h | h <;> exact h.1)
    calc canonμ ν {x | ((k + 1 : ℕ) : ℕ∞) < episodeEntry (cpath β s d x) c 0}
        ≤ canonμ ν ((E (-1) ∩ shiftSeq k ⁻¹' B2) ∪ (E 1 ∩ shiftSeq k ⁻¹' B1)) := measure_mono hsub
      _ ≤ canonμ ν (E (-1) ∩ shiftSeq k ⁻¹' B2) + canonμ ν (E 1 ∩ shiftSeq k ⁻¹' B1) :=
          measure_union_le _ _
      _ = canonμ ν (E (-1)) * canonμ ν B2 + canonμ ν (E 1) * canonμ ν B1 := by
          rw [indep_shift ν k _ (hEm _) (hEd _) _ hB2, indep_shift ν k _ (hEm _) (hEd _) _ hB1]
      _ ≤ canonμ ν (E (-1)) * (1 - ENNReal.ofReal q) + canonμ ν (E 1) * (1 - ENNReal.ofReal q) := by
          gcongr
      _ = (canonμ ν (E (-1)) + canonμ ν (E 1)) * (1 - ENNReal.ofReal q) := by rw [add_mul]
      _ ≤ ENNReal.ofReal ((1 - q) ^ k) * (1 - ENNReal.ofReal q) := by
          gcongr; exact hunion.trans ih
      _ = ENNReal.ofReal ((1 - q) ^ (k + 1)) := by
          rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg (by linarith) _), ENNReal.ofReal_sub _ hq0,
            ENNReal.ofReal_one]

theorem canon_entry0_finite (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (cdf ν)) (hmono : StrictMono (cdf ν))
    (β s c : ℝ) (hs : 0 < s) (hc : 0 ≤ c) (d : ℝ) :
    canonμ ν {x | episodeEntry (cpath β s d x) c 0 = ⊤} = 0 := by
  set q := min (cdf ν ((-c - β) / s)) (cdf ν ((β - c) / s)) with hq
  have hq0 : 0 < q := lt_min (law_cdf_pos ν hmono _) (law_cdf_pos ν hmono _)
  have hq1 : q ≤ 1 := le_trans (min_le_left _ _) (cdf_le_one _ _)
  have hlim : Filter.Tendsto (fun k : ℕ => ENNReal.ofReal ((1 - q) ^ k)) Filter.atTop (nhds 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - q)
      (by linarith) (by linarith))
    rwa [ENNReal.ofReal_zero] at this
  refine le_antisymm (ge_of_tendsto' hlim fun k => ?_) bot_le
  refine le_trans (measure_mono fun x hx => ?_) (law_entry_tail ν hcont hmono β s c hs hc d k)
  simp only [Set.mem_setOf_eq] at hx ⊢
  rw [hx]; exact ENat.coe_lt_top k

theorem law_runLen_gt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (cdf ν)) (β s c : ℝ) (hs : 0 < s) (hc : 0 ≤ c) (k : ℕ) :
    canonμ ν {y | (k : ℕ∞) < runLen β s c y} = ENNReal.ofReal (cdf ν ((β - c) / s) ^ k) := by
  have : {y | (k : ℕ∞) < runLen β s c y} = {y : ℕ → ℝ | ∀ i, i < k → y i ∈ Set.Iio ((β - c) / s)} := by
    ext y; simp only [Set.mem_setOf_eq, runLen_coe_lt_iff β s c hs hc, Set.mem_Iio]
  rw [this, canonμ_box ν k (fun _ => Set.Iio ((β - c) / s)) (fun _ => measurableSet_Iio),
    Finset.prod_const, Finset.card_range, law_Iio ν hcont, ENNReal.ofReal_pow (cdf_nonneg _ _)]

theorem map_runLen (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (cdf ν)) (hmono : StrictMono (cdf ν))
    (β s c : ℝ) (hs : 0 < s) (hc : 0 ≤ c) :
    (canonμ ν).map (runLen β s c) = geomLaw (cdf ν ((β - c) / s)) := by
  set p := cdf ν ((β - c) / s) with hp
  have hp0 : 0 ≤ p := cdf_nonneg _ _
  have hp1 : p < 1 := law_cdf_lt_one ν hmono _
  apply Measure.ext_of_singleton
  intro l
  rw [Measure.map_apply (measurable_runLen β s c) (measurableSet_singleton _)]
  cases l using ENat.recTopCoe with
  | top =>
    rw [geomLaw_top]
    have hlim : Filter.Tendsto (fun k : ℕ => ENNReal.ofReal (p ^ k)) Filter.atTop (nhds 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1)
      rwa [ENNReal.ofReal_zero] at this
    refine le_antisymm (ge_of_tendsto' hlim fun k => ?_) bot_le
    rw [← law_runLen_gt ν hcont β s c hs hc k]
    refine measure_mono fun y hy => ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy
    simp only [Set.mem_setOf_eq, hy]; exact ENat.coe_lt_top k
  | coe n =>
    cases n with
    | zero =>
      have h1 : runLen β s c ⁻¹' {((0 : ℕ) : ℕ∞)} = ∅ := by
        ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        intro h; have := one_le_runLen β s c y; rw [h] at this; simp at this
      rw [h1, measure_empty, geomLaw_apply]
      symm; apply ENNReal.tsum_eq_zero.2; intro k
      simp
    | succ k =>
      have h1 : runLen β s c ⁻¹' {((k + 1 : ℕ) : ℕ∞)} =
          {y | (k : ℕ∞) < runLen β s c y} \ {y | ((k + 1 : ℕ) : ℕ∞) < runLen β s c y} := by
        ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_diff, Set.mem_setOf_eq]
        cases runLen β s c y using ENat.recTopCoe with
        | top => exact ⟨fun h => absurd h (ENat.coe_ne_top _).symm,
            fun h => absurd (ENat.coe_lt_top _) h.2⟩
        | coe m => simp only [Nat.cast_inj, Nat.cast_lt]; omega
      have hsub : {y | ((k + 1 : ℕ) : ℕ∞) < runLen β s c y} ⊆ {y | (k : ℕ∞) < runLen β s c y} :=
        fun y hy => by
          simp only [Set.mem_setOf_eq] at hy ⊢
          exact lt_trans (by exact_mod_cast Nat.lt_succ_self k) hy
      have hmeas : MeasurableSet {y | ((k + 1 : ℕ) : ℕ∞) < runLen β s c y} :=
        (measurable_runLen β s c) (MeasurableSet.of_discrete :
          MeasurableSet {l : ℕ∞ | ((k + 1 : ℕ) : ℕ∞) < l})
      rw [h1, measure_diff hsub hmeas.nullMeasurableSet (measure_ne_top _ _),
        law_runLen_gt ν hcont β s c hs hc, law_runLen_gt ν hcont β s c hs hc,
        geomLaw_singleton p hp0 hp1, ← ENNReal.ofReal_sub _ (pow_nonneg hp0 _)]
      congr 1; ring

theorem law_entry_meas_eq (β s c d : ℝ) (m : ℕ) :
    MeasurableSet {x : ℕ → ℝ | episodeEntry (cpath β s d x) c 0 = m} :=
  (law_meas_entry β s c d 0) (measurableSet_singleton _)

theorem canon_len0 (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (cdf ν)) (hmono : StrictMono (cdf ν))
    (β s c : ℝ) (hs : 0 < s) (hc : 0 ≤ c) (d : ℝ) (A : Set ℕ∞) :
    canonμ ν {x | episodeEntry (cpath β s d x) c 0 < ⊤ ∧ episodeExit (cpath β s d x) c 0 < ⊤ ∧
      episodeLength (cpath β s d x) c 0 ∈ A} = geomLaw (cdf ν ((β - c) / s)) A := by
  set T : Set (ℕ → ℝ) := {y | runLen β s c y ∈ A ∧ runLen β s c y < ⊤} with hT
  have hTm : MeasurableSet T := (measurable_runLen β s c) (MeasurableSet.of_discrete :
    MeasurableSet (A ∩ {l : ℕ∞ | l < ⊤}))
  have hset : {x | episodeEntry (cpath β s d x) c 0 < ⊤ ∧ episodeExit (cpath β s d x) c 0 < ⊤ ∧
      episodeLength (cpath β s d x) c 0 ∈ A} =
      ⋃ m : ℕ, ({x | episodeEntry (cpath β s d x) c 0 = m} ∩ shiftSeq m ⁻¹' T) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, hT]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h1.ne
      have hL := length0_eq_runLen β s c d hc x m hm.symm
      rw [episodeExit_eq_add, ← hm, law_add_lt_top] at h2
      exact ⟨m, hm.symm, hL ▸ h3, hL ▸ h2⟩
    · rintro ⟨m, hm, h3, h2⟩
      have hL := length0_eq_runLen β s c d hc x m hm
      refine ⟨by rw [hm]; exact ENat.coe_lt_top m, ?_, hL ▸ h3⟩
      rw [episodeExit_eq_add, hm, law_add_lt_top, hL]; exact h2
  have hdep : ∀ m : ℕ, DepFirst m {x | episodeEntry (cpath β s d x) c 0 = m} := by
    intro m x y hxy hx
    exact (entry0_prefix _ _ c m (fun t ht => cpath_prefix β s d x y m hxy t ht)).1.1 hx
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun m : ℕ => {x | episodeEntry (cpath β s d x) c 0 = m} ∩ shiftSeq m ⁻¹' T)) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    have := hx.1.symm.trans hy.1
    exact hmn (by exact_mod_cast this)
  rw [hset, measure_iUnion hdisj (fun m => (law_entry_meas_eq β s c d m).inter
    (measurable_shiftSeq m hTm))]
  simp_rw [fun m => indep_shift ν m _ (law_entry_meas_eq β s c d m) (hdep m) T hTm]
  rw [ENNReal.tsum_mul_right]
  have hsum : ∑' m : ℕ, canonμ ν {x | episodeEntry (cpath β s d x) c 0 = m} = 1 := by
    rw [← measure_iUnion (fun m n hmn => by
        rw [Function.onFun, Set.disjoint_left]
        intro x hx hy
        exact hmn (by exact_mod_cast (show _ = _ from hx).symm.trans hy))
      (fun m => law_entry_meas_eq β s c d m)]
    have : (⋃ m : ℕ, {x : ℕ → ℝ | episodeEntry (cpath β s d x) c 0 = m}) =
        {x | episodeEntry (cpath β s d x) c 0 = ⊤}ᶜ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_compl_iff]
      constructor
      · rintro ⟨m, hm⟩; rw [hm]; exact ENat.coe_ne_top m
      · intro h; obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h; exact ⟨m, hm.symm⟩
    have hmeas : MeasurableSet {x : ℕ → ℝ | episodeEntry (cpath β s d x) c 0 = ⊤} :=
      (law_meas_entry β s c d 0) (measurableSet_singleton _)
    rw [this, prob_compl_eq_one_sub hmeas,
      canon_entry0_finite ν hcont hmono β s c hs hc d, tsub_zero]
  rw [hsum, one_mul]
  have hmap := map_runLen ν hcont hmono β s c hs hc
  have : canonμ ν T = (canonμ ν).map (runLen β s c) (A ∩ {l : ℕ∞ | l < ⊤}) := by
    rw [Measure.map_apply (measurable_runLen β s c) MeasurableSet.of_discrete]; rfl
  rw [this, hmap]
  have hAt : A ∩ {l : ℕ∞ | l < ⊤} = A \ {⊤} := by
    ext l; simp [lt_top_iff_ne_top]
  rw [hAt, measure_diff_null (geomLaw_top _)]

theorem law_split (ν : Measure ℝ) [IsProbabilityMeasure ν] (e : ℕ) (H : Set (ℕ → ℝ))
    (hH : MeasurableSet H) (hHd : DepFirst e H)
    (g : (ℕ → ℝ) → ℝ) (hg : Measurable g) (hgd : ∀ x y, (∀ i, i < e → x i = y i) → g x = g y)
    (hg1 : ∀ x, g x = -1 ∨ g x = 1)
    (T : ℝ → Set (ℕ → ℝ)) (hT : ∀ d', MeasurableSet (T d')) (K : ℝ≥0∞)
    (hK : ∀ d', d' = -1 ∨ d' = 1 → canonμ ν (T d') = K) :
    MeasurableSet {x | x ∈ H ∧ shiftSeq e x ∈ T (g x)} ∧
      canonμ ν {x | x ∈ H ∧ shiftSeq e x ∈ T (g x)} = canonμ ν H * K := by
  have hset : {x | x ∈ H ∧ shiftSeq e x ∈ T (g x)} =
      ((H ∩ g ⁻¹' {-1}) ∩ shiftSeq e ⁻¹' T (-1)) ∪ ((H ∩ g ⁻¹' {1}) ∩ shiftSeq e ⁻¹' T 1) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    rcases hg1 x with h | h <;> rw [h] <;> norm_num
  have hm : ∀ d' : ℝ, MeasurableSet (H ∩ g ⁻¹' {d'}) := fun d' => hH.inter (hg (measurableSet_singleton _))
  have hd : ∀ d' : ℝ, DepFirst e (H ∩ g ⁻¹' {d'}) := by
    intro d' x y hxy hx
    exact ⟨hHd x y hxy hx.1, by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
      rw [← hgd x y hxy]; exact hx.2⟩
  have hdisj : ∀ (U V : Set (ℕ → ℝ)), Disjoint (H ∩ g ⁻¹' {-1} ∩ U) (H ∩ g ⁻¹' {1} ∩ V) := by
    intro U V
    rw [Set.disjoint_left]
    intro x hx hy
    have h1 : g x = -1 := hx.1.2
    have h2 : g x = 1 := hy.1.2
    rw [h1] at h2; norm_num at h2
  refine ⟨hset ▸ (((hm _).inter (measurable_shiftSeq e (hT _))).union
    ((hm _).inter (measurable_shiftSeq e (hT _)))), ?_⟩
  rw [hset, measure_union (hdisj _ _) ((hm _).inter (measurable_shiftSeq e (hT _))),
    indep_shift ν e _ (hm _) (hd _) _ (hT _), indep_shift ν e _ (hm _) (hd _) _ (hT _),
    hK _ (Or.inl rfl), hK _ (Or.inr rfl), ← add_mul]
  congr 1
  rw [← measure_union (by simpa using hdisj Set.univ Set.univ) (hm _)]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  rcases hg1 x with h | h <;> simp [h] <;> tauto

theorem law_meas_S (β s c d : ℝ) (n : ℕ) (A : ℕ → Set ℕ∞) :
    MeasurableSet {x : ℕ → ℝ | ∀ i, i ≤ n → (episodeEntry (cpath β s d x) c i < ⊤ ∧
      episodeExit (cpath β s d x) c i < ⊤ ∧ episodeLength (cpath β s d x) c i ∈ A i)} := by
  have : {x : ℕ → ℝ | ∀ i, i ≤ n → (episodeEntry (cpath β s d x) c i < ⊤ ∧
      episodeExit (cpath β s d x) c i < ⊤ ∧ episodeLength (cpath β s d x) c i ∈ A i)} =
      ⋂ i ∈ Finset.range (n + 1), ((fun x => episodeEntry (cpath β s d x) c i) ⁻¹' {l | l < ⊤} ∩
        (fun x => episodeExit (cpath β s d x) c i) ⁻¹' {l | l < ⊤} ∩
        (fun x => episodeLength (cpath β s d x) c i) ⁻¹' A i) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff,
      Set.mem_preimage]
    constructor
    · intro h i hi; exact ⟨⟨(h i (by omega)).1, (h i (by omega)).2.1⟩, (h i (by omega)).2.2⟩
    · intro h i hi; exact ⟨(h i (by omega)).1.1, (h i (by omega)).1.2, (h i (by omega)).2⟩
  rw [this]
  refine Finset.measurableSet_biInter _ fun i _ => ?_
  exact (((law_meas_entry β s c d i) MeasurableSet.of_discrete).inter
    ((law_meas_exit β s c d i) MeasurableSet.of_discrete)).inter
    ((law_meas_len β s c d i) MeasurableSet.of_discrete)

/-- Pathwise regeneration after the first exit. -/
theorem law_path_shift (β s c d : ℝ) (x : ℕ → ℝ) (e : ℕ)
    (he : episodeExit (cpath β s d x) c 0 = e) (j : ℕ) :
    episodeEntry (cpath β s d x) c (j + 1) =
      (e : ℕ∞) + episodeEntry (cpath β s (sign (cpath β s d x e)) (shiftSeq e x)) c j ∧
    episodeExit (cpath β s d x) c (j + 1) =
      (e : ℕ∞) + episodeExit (cpath β s (sign (cpath β s d x e)) (shiftSeq e x)) c j ∧
    episodeLength (cpath β s d x) c (j + 1) =
      episodeLength (cpath β s (sign (cpath β s d x e)) (shiftSeq e x)) c j := by
  obtain ⟨h1, h2, h3⟩ := episode_shift (cpath β s d x) c e he j
  have hr : ∀ t, 1 ≤ t → (fun t => cpath β s d x (e + t)) t =
      cpath β s (sign (cpath β s d x e)) (shiftSeq e x) t := by
    intro t ht
    simp only
    rw [cpath_shift]
    exact cpath_sign β s _ _ _ (law_sign_sign _).symm t ht
  obtain ⟨g1, g2, g3⟩ := episode_congr _ _ c hr j
  exact ⟨h1.trans (by rw [g1]), h2.trans (by rw [g2]), h3.trans g3⟩

theorem canon_law (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (cdf ν)) (hmono : StrictMono (cdf ν))
    (β s c : ℝ) (hs : 0 < s) (hc : 0 ≤ c) (n : ℕ) (d : ℝ) (A : ℕ → Set ℕ∞) :
    canonμ ν {x | ∀ i, i ≤ n → (episodeEntry (cpath β s d x) c i < ⊤ ∧
      episodeExit (cpath β s d x) c i < ⊤ ∧ episodeLength (cpath β s d x) c i ∈ A i)} =
      ∏ i ∈ Finset.range (n + 1), geomLaw (cdf ν ((β - c) / s)) (A i) := by
  induction n generalizing d A with
  | zero =>
    rw [Finset.prod_range_one, ← canon_len0 ν hcont hmono β s c hs hc d (A 0)]
    congr 1
    ext x
    simp only [Set.mem_setOf_eq, Nat.le_zero]
    constructor
    · intro h; exact h 0 rfl
    · rintro h i rfl; exact h
  | succ n ih =>
    set H : ℕ → Set (ℕ → ℝ) := fun e => {x | episodeExit (cpath β s d x) c 0 = e ∧
      episodeEntry (cpath β s d x) c 0 < ⊤ ∧ episodeLength (cpath β s d x) c 0 ∈ A 0} with hH
    set g : ℕ → (ℕ → ℝ) → ℝ := fun e x => sign (cpath β s d x e) with hg
    set T : ℝ → Set (ℕ → ℝ) := fun d' => {y | ∀ i, i ≤ n →
      (episodeEntry (cpath β s d' y) c i < ⊤ ∧ episodeExit (cpath β s d' y) c i < ⊤ ∧
        episodeLength (cpath β s d' y) c i ∈ A (i + 1))} with hT
    have hHm : ∀ e : ℕ, MeasurableSet (H e) := fun e =>
      ((law_meas_exit β s c d 0) (measurableSet_singleton _)).inter
        (((law_meas_entry β s c d 0) MeasurableSet.of_discrete).inter
          ((law_meas_len β s c d 0) MeasurableSet.of_discrete))
    have hHd : ∀ e : ℕ, DepFirst e (H e) := by
      intro e x y hxy hx
      obtain ⟨g1, g2, g3⟩ := episode0_prefix _ _ c e
        (fun t ht => cpath_prefix β s d x y e hxy t ht) hx.1
      exact ⟨g2, g1 ▸ hx.2.1, g3 ▸ hx.2.2⟩
    have hgm : ∀ e : ℕ, Measurable (g e) := fun e => measurable_sign.comp (measurable_cpath β s d e)
    have hgd : ∀ e : ℕ, ∀ x y : ℕ → ℝ, (∀ i, i < e → x i = y i) → g e x = g e y := by
      intro e x y hxy
      simp only [hg]; rw [cpath_prefix β s d x y e hxy e le_rfl]
    have hTm : ∀ d', MeasurableSet (T d') := fun d' => law_meas_S β s c d' n _
    have hK : ∀ d', d' = -1 ∨ d' = 1 → canonμ ν (T d') =
        ∏ i ∈ Finset.range (n + 1), geomLaw (cdf ν ((β - c) / s)) (A (i + 1)) :=
      fun d' _ => ih d' (fun i => A (i + 1))
    have hsplit := fun e : ℕ => law_split ν e (H e) (hHm e) (hHd e) (g e) (hgm e) (hgd e)
      (fun x => sign_eq_or _) T hTm _ hK
    have hset : {x | ∀ i, i ≤ n + 1 → (episodeEntry (cpath β s d x) c i < ⊤ ∧
        episodeExit (cpath β s d x) c i < ⊤ ∧ episodeLength (cpath β s d x) c i ∈ A i)} =
        ⋃ e : ℕ, {x | x ∈ H e ∧ shiftSeq e x ∈ T (g e x)} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, hH, hT, hg]
      constructor
      · intro h
        obtain ⟨h1, h2, h3⟩ := h 0 (by omega)
        obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.1 h2.ne
        refine ⟨e, ⟨he.symm, h1, h3⟩, fun i hi => ?_⟩
        obtain ⟨k1, k2, k3⟩ := h (i + 1) (by omega)
        obtain ⟨p1, p2, p3⟩ := law_path_shift β s c d x e he.symm i
        rw [p1, law_add_lt_top] at k1
        rw [p2, law_add_lt_top] at k2
        rw [p3] at k3
        exact ⟨k1, k2, k3⟩
      · rintro ⟨e, ⟨he, h1, h3⟩, hrest⟩ i hi
        cases i with
        | zero => exact ⟨h1, by rw [he]; exact ENat.coe_lt_top e, h3⟩
        | succ i =>
          obtain ⟨k1, k2, k3⟩ := hrest i (by omega)
          obtain ⟨p1, p2, p3⟩ := law_path_shift β s c d x e he i
          refine ⟨?_, ?_, ?_⟩
          · rw [p1, law_add_lt_top]; exact k1
          · rw [p2, law_add_lt_top]; exact k2
          · rw [p3]; exact k3
    have hdisj : Pairwise (Function.onFun Disjoint
        (fun e : ℕ => {x | x ∈ H e ∧ shiftSeq e x ∈ T (g e x)})) := by
      intro m k hmk
      rw [Function.onFun, Set.disjoint_left]
      intro x hx hy
      exact hmk (by exact_mod_cast hx.1.1.symm.trans hy.1.1)
    rw [hset, measure_iUnion hdisj (fun e => (hsplit e).1)]
    simp_rw [fun e => (hsplit e).2]
    rw [ENNReal.tsum_mul_right]
    have hHdisj : Pairwise (Function.onFun Disjoint H) := by
      intro m k hmk
      rw [Function.onFun, Set.disjoint_left]
      intro x hx hy
      exact hmk (by exact_mod_cast hx.1.symm.trans hy.1)
    rw [← measure_iUnion hHdisj hHm]
    have hU : (⋃ e : ℕ, H e) = {x | episodeEntry (cpath β s d x) c 0 < ⊤ ∧
        episodeExit (cpath β s d x) c 0 < ⊤ ∧ episodeLength (cpath β s d x) c 0 ∈ A 0} := by
      ext x
      simp only [Set.mem_iUnion, hH, Set.mem_setOf_eq]
      constructor
      · rintro ⟨e, he, h1, h3⟩; exact ⟨h1, by rw [he]; exact ENat.coe_lt_top e, h3⟩
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.1 h2.ne
        exact ⟨e, he.symm, h1, h3⟩
    rw [hU, canon_len0 ν hcont hmono β s c hs hc d (A 0), Finset.prod_range_succ' _ (n + 1),
      mul_comm]

end AutomatedMarketStress557.Persistence
end

-- ===== module Marginal =====
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

namespace AutomatedMarketStress557.Persistence

theorem mar_atom {ν : Measure ℝ} [IsProbabilityMeasure ν] (hcont : Continuous (cdf ν)) (a : ℝ) :
    ν {a} = 0 := by
  rw [← measure_cdf ν, StieltjesFunction.measure_singleton]
  have : Function.leftLim (cdf ν) a = cdf ν a :=
    leftLim_eq_of_tendsto ((hcont.tendsto a).mono_left nhdsWithin_le_nhds)
  simp [this]

theorem mar_Iic {ν : Measure ℝ} [IsProbabilityMeasure ν] (a : ℝ) :
    ν (Set.Iic a) = ENNReal.ofReal (cdf ν a) := by
  rw [cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem mar_Iio {ν : Measure ℝ} [IsProbabilityMeasure ν] (hcont : Continuous (cdf ν)) (a : ℝ) :
    ν (Set.Iio a) = ENNReal.ofReal (cdf ν a) := by
  rw [measure_congr (Iio_ae_eq_Iic' (mar_atom hcont a)), mar_Iic]

theorem mar_Ici {ν : Measure ℝ} [IsProbabilityMeasure ν] (hcont : Continuous (cdf ν)) (a : ℝ) :
    ν (Set.Ici a) = ENNReal.ofReal (1 - cdf ν a) := by
  rw [← Set.compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, mar_Iio hcont,
    ENNReal.ofReal_sub _ (cdf_nonneg ν a), ENNReal.ofReal_one]

theorem mar_pre_Iic (s : ℝ) (hs : 0 < s) (b x : ℝ) :
    (fun u : ℝ => b + s * u) ⁻¹' Set.Iic x = Set.Iic ((x - b) / s) := by
  ext u
  simp only [Set.mem_preimage, Set.mem_Iic]
  rw [le_div_iff₀ hs]
  constructor <;> intro h <;> linarith

theorem mar_pre_Iio (s : ℝ) (hs : 0 < s) (b x : ℝ) :
    (fun u : ℝ => b + s * u) ⁻¹' Set.Iio x = Set.Iio ((x - b) / s) := by
  ext u
  simp only [Set.mem_preimage, Set.mem_Iio]
  rw [lt_div_iff₀ hs]
  constructor <;> intro h <;> linarith

theorem mar_pre_sign1 (s : ℝ) (hs : 0 < s) (b : ℝ) :
    (fun u : ℝ => b + s * u) ⁻¹' {v | sign v = 1} = Set.Ici (-b / s) := by
  ext u
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ici, sign]
  rw [div_le_iff₀ hs]
  split_ifs with h
  · constructor
    · intro h'; norm_num at h'
    · intro h'; linarith
  · constructor
    · intro _; linarith [not_lt.mp h]
    · intro _; rfl

theorem mar_pre_zero (s : ℝ) (hs : 0 < s) (b : ℝ) :
    (fun u : ℝ => b + s * u) ⁻¹' {0} ⊆ {-b / s} := by
  intro u hu
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hu ⊢
  field_simp
  linarith

theorem mar_fair_isProb : IsProbabilityMeasure fairSignLaw :=
  ⟨by simp [fairSignLaw, ENNReal.inv_two_add_inv_two]⟩

theorem mar_mix_apply (ν : Measure ℝ) (β s : ℝ) (C : Set ℝ) (hC : MeasurableSet C) :
    marginalMixture ν β s C =
      (1 / 2 : ℝ≥0∞) * ν ((fun u : ℝ => β + s * u) ⁻¹' C) +
      (1 / 2 : ℝ≥0∞) * ν ((fun u : ℝ => -β + s * u) ⁻¹' C) := by
  simp only [marginalMixture, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [Measure.map_apply (by fun_prop) hC, Measure.map_apply (by fun_prop) hC]

theorem mar_half_toReal (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((1 / 2 : ℝ≥0∞) * ENNReal.ofReal a + (1 / 2 : ℝ≥0∞) * ENNReal.ofReal b).toReal =
      (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b := by
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  norm_num

/-- One-step decomposition, per deterministic initial value. -/
theorem mar_step (ν : Measure ℝ) [IsProbabilityMeasure ν] (β s d d' : ℝ) (k : ℕ) (C : Set ℝ)
    (hC : MeasurableSet C) :
    canonμ ν {x | sign (cpath β s d x k) = d' ∧ cpath β s d x (k + 1) ∈ C} =
      canonμ ν {x | sign (cpath β s d x k) = d'} * ν ((fun u : ℝ => β * d' + s * u) ⁻¹' C) := by
  have hE : MeasurableSet {x : ℕ → ℝ | sign (cpath β s d x k) = d'} :=
    (measurable_sign.comp (measurable_cpath β s d k)) (measurableSet_singleton d')
  have hdep : DepFirst k {x : ℕ → ℝ | sign (cpath β s d x k) = d'} := by
    intro x y hxy hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [← cpath_prefix β s d x y k hxy k le_rfl]
    exact hx
  have hC' : MeasurableSet ((fun u : ℝ => β * d' + s * u) ⁻¹' C) :=
    (measurable_const.add (measurable_const.mul measurable_id)) hC
  have hB : MeasurableSet {y : ℕ → ℝ | y 0 ∈ (fun u : ℝ => β * d' + s * u) ⁻¹' C} :=
    (measurable_pi_apply 0) hC'
  have hset : {x | sign (cpath β s d x k) = d' ∧ cpath β s d x (k + 1) ∈ C} =
      {x | sign (cpath β s d x k) = d'} ∩
        shiftSeq k ⁻¹' {y : ℕ → ℝ | y 0 ∈ (fun u : ℝ => β * d' + s * u) ⁻¹' C} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, cpath_succ, shiftSeq,
      add_zero]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1]
      exact h2
  rw [hset, indep_shift ν k _ hE hdep _ hB, canonμ_coord ν 0 _ hC']

theorem mar_Qstep (ν : Measure ℝ) [IsProbabilityMeasure ν] (β s d' : ℝ) (k : ℕ) (C : Set ℝ)
    (hC : MeasurableSet C) :
    (fairSignLaw.prod (canonμ ν))
        {z | sign (cpath β s z.1 z.2 k) = d' ∧ cpath β s z.1 z.2 (k + 1) ∈ C} =
      (fairSignLaw.prod (canonμ ν)) {z | sign (cpath β s z.1 z.2 k) = d'} *
        ν ((fun u : ℝ => β * d' + s * u) ⁻¹' C) := by
  have h1 : MeasurableSet {z : ℝ × (ℕ → ℝ) | sign (cpath β s z.1 z.2 k) = d'} :=
    (measurable_sign.comp (measurable_cpath_pair β s k)) (measurableSet_singleton d')
  have h2 : MeasurableSet {z : ℝ × (ℕ → ℝ) | cpath β s z.1 z.2 (k + 1) ∈ C} :=
    (measurable_cpath_pair β s (k + 1)) hC
  rw [fair_prod_apply ν {z : ℝ × (ℕ → ℝ) | sign (cpath β s z.1 z.2 k) = d' ∧
    cpath β s z.1 z.2 (k + 1) ∈ C} (h1.inter h2), fair_prod_apply ν _ h1]
  simp only [Set.mem_ofPred_eq]
  rw [mar_step ν β s (-1) d' k C hC, mar_step ν β s 1 d' k C hC]
  ring

theorem mar_decomp (ν : Measure ℝ) [IsProbabilityMeasure ν] (β s : ℝ) (k : ℕ) (C : Set ℝ)
    (hC : MeasurableSet C) :
    (fairSignLaw.prod (canonμ ν)) {z | cpath β s z.1 z.2 (k + 1) ∈ C} =
      (fairSignLaw.prod (canonμ ν)) {z | sign (cpath β s z.1 z.2 k) = -1} *
          ν ((fun u : ℝ => β * (-1) + s * u) ⁻¹' C) +
      (fairSignLaw.prod (canonμ ν)) {z | sign (cpath β s z.1 z.2 k) = 1} *
          ν ((fun u : ℝ => β * 1 + s * u) ⁻¹' C) := by
  have h1 : MeasurableSet {z : ℝ × (ℕ → ℝ) | sign (cpath β s z.1 z.2 k) = 1} :=
    (measurable_sign.comp (measurable_cpath_pair β s k)) (measurableSet_singleton 1)
  rw [← measure_inter_add_sdiff {z : ℝ × (ℕ → ℝ) | cpath β s z.1 z.2 (k + 1) ∈ C} h1, add_comm]
  have e1 : {z : ℝ × (ℕ → ℝ) | cpath β s z.1 z.2 (k + 1) ∈ C} ∩
      {z | sign (cpath β s z.1 z.2 k) = 1} =
      {z | sign (cpath β s z.1 z.2 k) = 1 ∧ cpath β s z.1 z.2 (k + 1) ∈ C} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  have e2 : {z : ℝ × (ℕ → ℝ) | cpath β s z.1 z.2 (k + 1) ∈ C} \
      {z | sign (cpath β s z.1 z.2 k) = 1} =
      {z | sign (cpath β s z.1 z.2 k) = -1 ∧ cpath β s z.1 z.2 (k + 1) ∈ C} := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
    rcases sign_eq_or (cpath β s z.1 z.2 k) with h | h <;> rw [h] <;> norm_num
  rw [e1, e2, mar_Qstep ν β s (-1) k C hC, mar_Qstep ν β s 1 k C hC]

theorem mar_fair (ν : Measure ℝ) [IsProbabilityMeasure ν] (hcont : Continuous (cdf ν))
    (hsym : ∀ x : ℝ, cdf ν (-x) = 1 - cdf ν x) (β s : ℝ) (hs : 0 < s) (k : ℕ) :
    (fairSignLaw.prod (canonμ ν)) {z | sign (cpath β s z.1 z.2 k) = 1} = 1 / 2 ∧
    (fairSignLaw.prod (canonμ ν)) {z | sign (cpath β s z.1 z.2 k) = -1} = 1 / 2 := by
  have := mar_fair_isProb
  have hneg : ∀ k : ℕ, (fairSignLaw.prod (canonμ ν)) {z | sign (cpath β s z.1 z.2 k) = 1} = 1 / 2 →
      (fairSignLaw.prod (canonμ ν)) {z | sign (cpath β s z.1 z.2 k) = -1} = 1 / 2 := by
    intro k hk
    have h1 : MeasurableSet {z : ℝ × (ℕ → ℝ) | sign (cpath β s z.1 z.2 k) = 1} :=
      (measurable_sign.comp (measurable_cpath_pair β s k)) (measurableSet_singleton 1)
    have : {z : ℝ × (ℕ → ℝ) | sign (cpath β s z.1 z.2 k) = -1} =
        {z | sign (cpath β s z.1 z.2 k) = 1}ᶜ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      rcases sign_eq_or (cpath β s z.1 z.2 k) with h | h <;> rw [h] <;> norm_num
    rw [this, prob_compl_eq_one_sub h1, hk, one_div, ENNReal.one_sub_inv_two]
  suffices h : (fairSignLaw.prod (canonμ ν)) {z | sign (cpath β s z.1 z.2 k) = 1} = 1 / 2 from
    ⟨h, hneg k h⟩
  induction k with
  | zero =>
    have hm : MeasurableSet {z : ℝ × (ℕ → ℝ) | sign (cpath β s z.1 z.2 0) = 1} :=
      (measurable_sign.comp (measurable_cpath_pair β s 0)) (measurableSet_singleton 1)
    rw [fair_prod_apply ν _ hm]
    simp only [Set.mem_ofPred_eq, cpath_zero]
    have a1 : sign (-1 : ℝ) = -1 := by norm_num [sign]
    have a2 : sign (1 : ℝ) = 1 := by norm_num [sign]
    rw [a1, a2]
    norm_num
  | succ k ih =>
    have hS : MeasurableSet {v : ℝ | sign v = 1} := measurable_sign (measurableSet_singleton 1)
    rw [show {z : ℝ × (ℕ → ℝ) | sign (cpath β s z.1 z.2 (k + 1)) = 1} =
        {z | cpath β s z.1 z.2 (k + 1) ∈ {v : ℝ | sign v = 1}} from rfl,
      mar_decomp ν β s k _ hS, ih, hneg k ih, mar_pre_sign1 s hs, mar_pre_sign1 s hs,
      mar_Ici hcont, mar_Ici hcont]
    have e1 : -(β * -1) / s = β / s := by ring
    have e2 : -(β * 1) / s = -(β / s) := by ring
    rw [e1, e2, hsym, sub_sub_cancel, ← mul_add,
      ← ENNReal.ofReal_add (by linarith [cdf_le_one ν (β / s)]) (cdf_nonneg ν _)]
    norm_num

theorem mar_law (ν : Measure ℝ) [IsProbabilityMeasure ν] (hcont : Continuous (cdf ν))
    (hsym : ∀ x : ℝ, cdf ν (-x) = 1 - cdf ν x) (β s : ℝ) (hs : 0 < s) (k : ℕ) :
    (fairSignLaw.prod (canonμ ν)).map (fun z : ℝ × (ℕ → ℝ) => cpath β s z.1 z.2 (k + 1)) =
      marginalMixture ν β s := by
  ext C hC
  rw [Measure.map_apply (measurable_cpath_pair β s (k + 1)) hC, mar_mix_apply ν β s C hC]
  rw [show (fun z : ℝ × (ℕ → ℝ) => cpath β s z.1 z.2 (k + 1)) ⁻¹' C =
      {z | cpath β s z.1 z.2 (k + 1) ∈ C} from rfl, mar_decomp ν β s k C hC,
    (mar_fair ν hcont hsym β s hs k).1, (mar_fair ν hcont hsym β s hs k).2]
  simp only [mul_one, mul_neg]
  ring

theorem mar_mix_neg (ν : Measure ℝ) (β s : ℝ) :
    marginalMixture ν (-β) s = marginalMixture ν β s := by
  simp only [marginalMixture, neg_neg]
  rw [add_comm]

theorem mar_int_mix (ν : Measure ℝ) [IsProbabilityMeasure ν] (β s : ℝ) (f : ℝ → ℝ)
    (hf : Measurable f) (h1 : Integrable (fun u => f (β + s * u)) ν)
    (h2 : Integrable (fun u => f (-β + s * u)) ν) :
    ∫ x, f x ∂(marginalMixture ν β s) =
      (1 / 2 : ℝ) * ∫ u, f (β + s * u) ∂ν + (1 / 2 : ℝ) * ∫ u, f (-β + s * u) ∂ν := by
  have m1 : Measurable (fun u : ℝ => β + s * u) := by fun_prop
  have m2 : Measurable (fun u : ℝ => -β + s * u) := by fun_prop
  have i1 : Integrable f (Measure.map (fun u : ℝ => β + s * u) ν) :=
    (integrable_map_measure hf.aestronglyMeasurable m1.aemeasurable).2 h1
  have i2 : Integrable f (Measure.map (fun u : ℝ => -β + s * u) ν) :=
    (integrable_map_measure hf.aestronglyMeasurable m2.aemeasurable).2 h2
  unfold marginalMixture
  rw [integral_add_measure (i1.smul_measure (by finiteness)) (i2.smul_measure (by finiteness)),
    integral_smul_measure, integral_smul_measure, integral_map m1.aemeasurable hf.aestronglyMeasurable,
    integral_map m2.aemeasurable hf.aestronglyMeasurable]
  simp [smul_eq_mul]

theorem mar_int_lin (ν : Measure ℝ) [IsProbabilityMeasure ν] (s b : ℝ)
    (hi : Integrable (fun u : ℝ => u) ν) :
    ∫ u, (b + s * u) ∂ν = b + s * ∫ u, u ∂ν := by
  rw [integral_add (integrable_const b) (hi.const_mul s), integral_const_mul, integral_const]
  simp

theorem mar_int_sq (ν : Measure ℝ) [IsProbabilityMeasure ν] (s b : ℝ)
    (hi : Integrable (fun u : ℝ => u) ν) (hi2 : Integrable (fun u : ℝ => u ^ 2) ν) :
    ∫ u, (b + s * u) ^ 2 ∂ν = b ^ 2 + 2 * b * s * ∫ u, u ∂ν + s ^ 2 * ∫ u, u ^ 2 ∂ν := by
  have e : (fun u : ℝ => (b + s * u) ^ 2) = fun u => b ^ 2 + ((2 * b * s) * u + s ^ 2 * u ^ 2) := by
    funext u; ring
  have h3 : Integrable (fun u : ℝ => 2 * b * s * u + s ^ 2 * u ^ 2) ν :=
    (hi.const_mul _).add (hi2.const_mul _)
  rw [e, integral_add (integrable_const _) h3,
    integral_add (hi.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
    integral_const]
  simp only [probReal_univ, one_smul]
  ring

theorem mar_intg_sq (ν : Measure ℝ) [IsProbabilityMeasure ν] (s b : ℝ)
    (hi : Integrable (fun u : ℝ => u) ν) (hi2 : Integrable (fun u : ℝ => u ^ 2) ν) :
    Integrable (fun u : ℝ => (b + s * u) ^ 2) ν := by
  have := (integrable_const (b ^ 2)).add ((hi.const_mul (2 * b * s)).add (hi2.const_mul (s ^ 2)))
  refine this.congr (Eventually.of_forall fun u => ?_)
  simp only [Pi.add_apply]
  ring

theorem mar_var_mix (ν : Measure ℝ) [IsProbabilityMeasure ν] (β s : ℝ)
    (hid : MemLp (id : ℝ → ℝ) 2 ν) (hmix : MemLp (id : ℝ → ℝ) 2 (marginalMixture ν β s))
    [IsProbabilityMeasure (marginalMixture ν β s)] :
    variance id (marginalMixture ν β s) = β ^ 2 + s ^ 2 * variance id ν := by
  have hi : Integrable (fun u : ℝ => u) ν := hid.integrable one_le_two
  have hi2 : Integrable (fun u : ℝ => u ^ 2) ν := hid.integrable_sq
  have hl : ∀ b : ℝ, Integrable (fun u : ℝ => b + s * u) ν :=
    fun b => (integrable_const b).add (hi.const_mul s)
  rw [variance_eq_sub hmix, variance_eq_sub hid]
  simp only [Pi.pow_apply, id_eq]
  rw [mar_int_mix ν β s (fun x => x ^ 2) (by fun_prop) (mar_intg_sq ν s β hi hi2)
      (mar_intg_sq ν s (-β) hi hi2),
    mar_int_mix ν β s (fun x => x) measurable_id (hl β) (hl (-β))]
  rw [mar_int_sq ν s β hi hi2, mar_int_sq ν s (-β) hi hi2, mar_int_lin ν s β hi,
    mar_int_lin ν s (-β) hi]
  ring

theorem part1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (d₀ : Ω → ℝ) (ξ : ℕ → Ω → ℝ) (hM : Model P ν d₀ ξ)
    (s : ℝ) (hs : 0 < s) :
    (∀ (β : ℝ) (t : ℕ), 1 ≤ t →
      HasLaw (returns β s d₀ ξ t) (marginalMixture ν β s) P ∧
      (∀ x : ℝ, cdf (Measure.map (returns β s d₀ ξ t) P) x =
        (1 / 2 : ℝ) * cdf ν ((x - β) / s) +
        (1 / 2 : ℝ) * cdf ν ((x + β) / s)) ∧
      Measure.map (returns β s d₀ ξ t) P = Measure.map (returns (-β) s d₀ ξ t) P ∧
      Measure.map (returns β s d₀ ξ t) P = Measure.map (returns |β| s d₀ ξ t) P ∧
      (MemLp (ξ 0) 2 P → MemLp (returns β s d₀ ξ t) 2 P ∧
        variance (returns β s d₀ ξ t) P = β ^ 2 + s ^ 2 * variance (ξ 0) P) ∧
      P {ω | returns β s d₀ ξ t ω = 0} = 0 ∧
      (∀ c : ℝ, 0 ≤ c →
        P.real {ω | returns β s d₀ ξ t ω < -c} =
          (1 / 2 : ℝ) * (cdf ν ((-c - β) / s) + cdf ν ((β - c) / s)) ∧
        P.real {ω | returns β s d₀ ξ t ω < -c} =
          P.real {ω | returns (-β) s d₀ ξ t ω < -c})) := by
  obtain ⟨hcont, hmono, hsym, hξ, hind, hd0, hindep⟩ := hM
  have hΦ := law_pair P ν d₀ ξ ⟨hcont, hmono, hsym, hξ, hind, hd0, hindep⟩
  have hret : ∀ (β : ℝ) (t : ℕ), returns β s d₀ ξ t =
      (fun z : ℝ × (ℕ → ℝ) => cpath β s z.1 z.2 t) ∘ (fun ω => (d₀ ω, fun n => ξ n ω)) :=
    fun β t => funext fun ω => returns_eq_cpath β s d₀ ξ t ω
  have hlaw : ∀ (β : ℝ) (k : ℕ),
      HasLaw (returns β s d₀ ξ (k + 1)) (marginalMixture ν β s) P := by
    intro β k
    rw [hret]
    exact HasLaw.comp ⟨(measurable_cpath_pair β s (k + 1)).aemeasurable,
      mar_law ν hcont hsym β s hs k⟩ hΦ
  have haem : ∀ (β : ℝ) (k : ℕ), AEMeasurable (returns β s d₀ ξ k) P := by
    intro β k
    rw [hret]
    exact (measurable_cpath_pair β s k).comp_aemeasurable hΦ.aemeasurable
  intro β t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hL := hlaw β k
  have hprob : IsProbabilityMeasure (marginalMixture ν β s) := by
    have := Measure.isProbabilityMeasure_map (μ := P) hL.aemeasurable
    rwa [hL.map_eq] at this
  refine ⟨hL, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have := Measure.isProbabilityMeasure_map (μ := P) hL.aemeasurable
    rw [cdf_eq_real, hL.map_eq, measureReal_def, mar_mix_apply ν β s _ measurableSet_Iic,
      mar_pre_Iic s hs, mar_pre_Iic s hs, mar_Iic, mar_Iic,
      mar_half_toReal _ _ (cdf_nonneg _ _) (cdf_nonneg _ _), sub_neg_eq_add]
  · rw [hL.map_eq, (hlaw (-β) k).map_eq, mar_mix_neg]
  · rcases abs_choice β with h | h <;> rw [h]
    rw [hL.map_eq, (hlaw (-β) k).map_eq, mar_mix_neg]
  · intro h0
    have hidν : MemLp (id : ℝ → ℝ) 2 ν := by
      have := (memLp_map_measure_iff aestronglyMeasurable_id (hξ 0).aemeasurable).2 h0
      rwa [(hξ 0).map_eq] at this
    have hξk : MemLp (ξ k) 2 P := by
      have := (memLp_map_measure_iff (μ := P) (f := ξ k) (g := (id : ℝ → ℝ))
        aestronglyMeasurable_id (hξ k).aemeasurable).1 (by rw [(hξ k).map_eq]; exact hidν)
      exact this
    have hsg : MemLp (fun ω => β * sign (returns β s d₀ ξ k ω)) 2 P := by
      refine MemLp.of_bound (((measurable_const.mul measurable_sign).comp_aemeasurable
        (haem β k)).aestronglyMeasurable) |β| (Eventually.of_forall fun ω => ?_)
      rcases sign_eq_or (returns β s d₀ ξ k ω) with h | h <;> simp [h]
    have hr : MemLp (returns β s d₀ ξ (k + 1)) 2 P := hsg.add (hξk.const_mul s)
    refine ⟨hr, ?_⟩
    have hmix : MemLp (id : ℝ → ℝ) 2 (marginalMixture ν β s) := by
      have := (memLp_map_measure_iff aestronglyMeasurable_id hL.aemeasurable).2 hr
      rwa [hL.map_eq] at this
    rw [hL.variance_eq, (hξ 0).variance_eq, mar_var_mix ν β s hidν hmix]
  · rw [hL.measure_eq (p := fun x => x = 0) (measurableSet_singleton 0)]
    change marginalMixture ν β s {0} = 0
    rw [mar_mix_apply ν β s _ (measurableSet_singleton 0),
      measure_mono_null (mar_pre_zero s hs β) (mar_atom hcont _),
      measure_mono_null (mar_pre_zero s hs (-β)) (mar_atom hcont _)]
    simp
  · intro c hc
    constructor
    · rw [hL.measureReal_eq (p := fun x => x < -c) measurableSet_Iio, measureReal_def]
      change (marginalMixture ν β s (Set.Iio (-c))).toReal = _
      rw [mar_mix_apply ν β s _ measurableSet_Iio, mar_pre_Iio s hs, mar_pre_Iio s hs,
        mar_Iio hcont, mar_Iio hcont, mar_half_toReal _ _ (cdf_nonneg _ _) (cdf_nonneg _ _),
        show -c - -β = β - c by ring]
      ring
    · rw [hL.measureReal_eq (p := fun x => x < -c) measurableSet_Iio,
        (hlaw (-β) k).measureReal_eq (p := fun x => x < -c) measurableSet_Iio, mar_mix_neg]


end AutomatedMarketStress557.Persistence
end

-- ===== module Episodes =====
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

namespace AutomatedMarketStress557.Persistence

theorem epi_mset_le {α : Type*} [MeasurableSpace α] (f g h : ℕ → α → ℕ∞)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) (hh : ∀ i, Measurable (h i))
    (n : ℕ) (A B C : ℕ → Set ℕ∞) :
    MeasurableSet {a | ∀ i, i ≤ n → (f i a ∈ A i ∧ g i a ∈ B i ∧ h i a ∈ C i)} := by
  have : {a | ∀ i, i ≤ n → (f i a ∈ A i ∧ g i a ∈ B i ∧ h i a ∈ C i)} =
      ⋂ i ∈ Finset.range (n + 1), (f i ⁻¹' A i ∩ (g i ⁻¹' B i ∩ h i ⁻¹' C i)) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff,
      Set.mem_preimage, Nat.lt_succ_iff]
  rw [this]
  exact Finset.measurableSet_biInter _ (fun i _ =>
    (hf i MeasurableSet.of_discrete).inter
      ((hg i MeasurableSet.of_discrete).inter (hh i MeasurableSet.of_discrete)))

theorem epi_mset_S {α : Type*} [MeasurableSpace α] (h : ℕ → α → ℕ∞)
    (hh : ∀ i, Measurable (h i)) (S : Finset ℕ) (C : ℕ → Set ℕ∞) :
    MeasurableSet {a | ∀ i ∈ S, h i a ∈ C i} := by
  have : {a | ∀ i ∈ S, h i a ∈ C i} = ⋂ i ∈ S, h i ⁻¹' C i := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
  rw [this]
  exact Finset.measurableSet_biInter _ (fun i _ => hh i MeasurableSet.of_discrete)

theorem epi_canon_S (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hcont : Continuous (cdf ν)) (hmono : StrictMono (cdf ν))
    (β s c : ℝ) (hs : 0 < s) (hc : 0 ≤ c) (d : ℝ) (S : Finset ℕ) (sets : ℕ → Set ℕ∞) :
    canonμ ν {x | ∀ i ∈ S, episodeLength (cpath β s d x) c i ∈ sets i} =
      ∏ i ∈ S, geomLaw (cdf ν ((β - c) / s)) (sets i) := by
  classical
  set p := cdf ν ((β - c) / s) with hp
  have hp0 : 0 ≤ p := cdf_nonneg ν _
  have hp1 : p < 1 := lt_of_lt_of_le (hmono (lt_add_one _)) (cdf_le_one ν _)
  set n := S.sup id with hn
  have hr : ∀ t, Measurable (fun x => cpath β s d x t) := measurable_cpath β s d
  have hE := measurable_episodeEntry (fun x t => cpath β s d x t) hr c
  have hX := measurable_episodeExit (fun x t => cpath β s d x t) hr c
  have hL := measurable_episodeLength (fun x t => cpath β s d x t) hr c
  set Fin : Set (ℕ → ℝ) := {x | ∀ i, i ≤ n → (episodeEntry (cpath β s d x) c i ∈ {l : ℕ∞ | l < ⊤} ∧
      episodeExit (cpath β s d x) c i ∈ {l : ℕ∞ | l < ⊤} ∧
      episodeLength (cpath β s d x) c i ∈ (Set.univ : Set ℕ∞))} with hFin
  have hFinM : MeasurableSet Fin :=
    epi_mset_le (fun i x => episodeEntry (cpath β s d x) c i)
      (fun i x => episodeExit (cpath β s d x) c i) (fun i x => episodeLength (cpath β s d x) c i)
      hE hX hL n _ _ _
  have hFin1 : canonμ ν Fin = 1 := by
    have hl := canon_law ν hcont hmono β s c hs hc n d (fun _ => Set.univ)
    rw [hFin]
    simp only [Set.mem_ofPred_eq]
    rw [hl, Finset.prod_const, geomLaw_univ (cdf ν ((β - c) / s)) hp0 hp1, one_pow]
  have hFinc : canonμ ν Finᶜ = 0 := (prob_compl_eq_zero_iff hFinM).2 hFin1
  rw [← measure_inter_conull hFinc]
  have hset : {x | ∀ i ∈ S, episodeLength (cpath β s d x) c i ∈ sets i} ∩ Fin =
      {x | ∀ i, i ≤ n → (episodeEntry (cpath β s d x) c i < ⊤ ∧
        episodeExit (cpath β s d x) c i < ⊤ ∧
        episodeLength (cpath β s d x) c i ∈ (fun i => if i ∈ S then sets i else Set.univ) i)} := by
    ext x
    simp only [hFin, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, and_true]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      refine ⟨(h2 i hi).1, (h2 i hi).2, ?_⟩
      split_ifs with hiS
      · exact h1 i hiS
      · trivial
    · intro h
      refine ⟨fun i hiS => ?_, fun i hi => ⟨(h i hi).1, (h i hi).2.1⟩⟩
      have hi : i ≤ n := Finset.le_sup (f := id) hiS
      have := (h i hi).2.2
      rwa [if_pos hiS] at this
  rw [hset, canon_law ν hcont hmono β s c hs hc n d]
  have hg : ∀ i, geomLaw (cdf ν ((β - c) / s)) (if i ∈ S then sets i else Set.univ) =
      if i ∈ S then geomLaw (cdf ν ((β - c) / s)) (sets i) else 1 := by
    intro i
    by_cases h : i ∈ S
    · simp only [h, if_true]
    · simp only [h, if_false]
      exact geomLaw_univ p hp0 hp1
  simp_rw [hg]
  rw [Finset.prod_ite_mem]
  congr 1
  exact Finset.inter_eq_right.mpr (fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))

theorem part2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (d₀ : Ω → ℝ) (ξ : ℕ → Ω → ℝ) (hM : Model P ν d₀ ξ)
    (s : ℝ) (hs : 0 < s) :
    (∀ β c : ℝ, 0 ≤ c →
      0 < cdf ν ((c - β) / s) ∧ cdf ν ((c - β) / s) < 1 ∧
      (∀ᵐ ω ∂P, ∀ j : ℕ,
        episodeEntry (fun t => returns β s d₀ ξ t ω) c j < ⊤ ∧
        episodeExit (fun t => returns β s d₀ ξ t ω) c j < ⊤ ∧
        1 ≤ episodeLength (fun t => returns β s d₀ ξ t ω) c j ∧
        episodeLength (fun t => returns β s d₀ ξ t ω) c j < ⊤) ∧
      iIndepFun (fun j ω => episodeLength (fun t => returns β s d₀ ξ t ω) c j) P ∧
      (∀ i j : ℕ, IdentDistrib
        (fun ω => episodeLength (fun t => returns β s d₀ ξ t ω) c i)
        (fun ω => episodeLength (fun t => returns β s d₀ ξ t ω) c j) P P) ∧
      (∀ j k : ℕ,
        P.real {ω | (k : ℕ∞) < episodeLength (fun t => returns β s d₀ ξ t ω) c j} =
          cdf ν ((β - c) / s) ^ k ∧
        P.real {ω | episodeLength (fun t => returns β s d₀ ξ t ω) c j =
          ((k + 1 : ℕ) : ℕ∞)} =
          cdf ν ((c - β) / s) * cdf ν ((β - c) / s) ^ k) ∧
      (∀ j : ℕ,
        AEMeasurable (fun ω => lengthValue
          (episodeLength (fun t => returns β s d₀ ξ t ω) c j)) P ∧
        extendedMeanLength P β s c d₀ ξ j < ⊤ ∧
        extendedMeanLength P β s c d₀ ξ j = ENNReal.ofReal (1 / cdf ν ((c - β) / s)) ∧
        meanLength P β s c d₀ ξ j = 1 / cdf ν ((c - β) / s))) := by
  intro β c hc
  have hM' := hM
  obtain ⟨hcont, hmono, hsymm, hlaw, hind, hd0, hindep⟩ := hM
  simp only [returns_eq_cpath]
  set p := cdf ν ((β - c) / s) with hp
  have hcdf_pos : ∀ x, 0 < cdf ν x := fun x =>
    lt_of_le_of_lt (cdf_nonneg ν (x - 1)) (hmono (by linarith))
  have hcdf_lt : ∀ x, cdf ν x < 1 := fun x =>
    lt_of_lt_of_le (hmono (lt_add_one x)) (cdf_le_one ν _)
  have hpq : cdf ν ((c - β) / s) = 1 - p := by
    rw [hp, ← hsymm]; congr 1; ring
  have hp0 : 0 ≤ p := (hcdf_pos _).le
  have hp1 : p < 1 := hcdf_lt _
  have hlawΦ := law_pair P ν d₀ ξ hM'
  have hΦ : AEMeasurable (fun ω => (d₀ ω, fun n => ξ n ω)) P := hlawΦ.aemeasurable
  have hr : ∀ t, Measurable (fun z : ℝ × (ℕ → ℝ) => cpath β s z.1 z.2 t) := measurable_cpath_pair β s
  have hLm : ∀ j, Measurable (fun z : ℝ × (ℕ → ℝ) => episodeLength (fun t => cpath β s z.1 z.2 t) c j) :=
    measurable_episodeLength (fun (z : ℝ × (ℕ → ℝ)) t => cpath β s z.1 z.2 t) hr c
  have hf : ∀ j, AEMeasurable
      (fun ω => episodeLength (fun t => cpath β s (d₀ ω) (fun n => ξ n ω) t) c j) P :=
    fun j => (hLm j).comp_aemeasurable hΦ
  have hPS : ∀ (S : Finset ℕ) (sets : ℕ → Set ℕ∞),
      P {ω | ∀ i ∈ S, episodeLength (fun t => cpath β s (d₀ ω) (fun n => ξ n ω) t) c i ∈ sets i} =
        ∏ i ∈ S, geomLaw p (sets i) := by
    intro S sets
    have hEm := epi_mset_S (fun i (z : ℝ × (ℕ → ℝ)) => episodeLength (fun t => cpath β s z.1 z.2 t) c i)
      hLm S sets
    have ht := prob_transfer P ν d₀ ξ hM' _ hEm
    have h1 : canonμ ν {x | ((-1 : ℝ), x) ∈
        {z : ℝ × (ℕ → ℝ) | ∀ i ∈ S, episodeLength (fun t => cpath β s z.1 z.2 t) c i ∈ sets i}} =
        ∏ i ∈ S, geomLaw p (sets i) :=
      epi_canon_S ν hcont hmono β s c hs hc (-1) S sets
    have h2 : canonμ ν {x | ((1 : ℝ), x) ∈
        {z : ℝ × (ℕ → ℝ) | ∀ i ∈ S, episodeLength (fun t => cpath β s z.1 z.2 t) c i ∈ sets i}} =
        ∏ i ∈ S, geomLaw p (sets i) :=
      epi_canon_S ν hcont hmono β s c hs hc 1 S sets
    rw [h1, h2, ← add_mul, ENNReal.add_halves, one_mul] at ht
    exact ht
  have hP1 : ∀ (j : ℕ) (A : Set ℕ∞),
      P {ω | episodeLength (fun t => cpath β s (d₀ ω) (fun n => ξ n ω) t) c j ∈ A} = geomLaw p A := by
    intro j A
    have := hPS {j} (fun _ => A)
    simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton] at this
    exact this
  have hmap : ∀ j, P.map (fun ω => episodeLength (fun t => cpath β s (d₀ ω) (fun n => ξ n ω) t) c j) =
      geomLaw p := by
    intro j
    ext A _
    rw [Measure.map_apply_of_aemeasurable (hf j) MeasurableSet.of_discrete]
    exact hP1 j A
  have hext : ∀ j, extendedMeanLength P β s c d₀ ξ j = ENNReal.ofReal (1 / cdf ν ((c - β) / s)) := by
    intro j
    unfold extendedMeanLength
    simp only [returns_eq_cpath]
    have hl : ∫⁻ ω, lengthValue (episodeLength (fun t => cpath β s (d₀ ω) (fun n => ξ n ω) t) c j) ∂P =
        ∫⁻ l, lengthValue l ∂(P.map
          (fun ω => episodeLength (fun t => cpath β s (d₀ ω) (fun n => ξ n ω) t) c j)) :=
      (lintegral_map' measurable_lengthValue.aemeasurable (hf j)).symm
    rw [hl, hmap j, lintegral_lengthValue_geomLaw p hp0 hp1, hpq]
  refine ⟨hcdf_pos _, hcdf_lt _, ?_, ?_, ?_, ?_, ?_⟩
  · -- almost sure finiteness
    rw [ae_all_iff]
    intro j
    have hae : ∀ᵐ l ∂(P.map
        (fun ω => episodeLength (fun t => cpath β s (d₀ ω) (fun n => ξ n ω) t) c j)), l < ⊤ := by
      rw [hmap j, ae_iff]
      have : {l : ℕ∞ | ¬ l < ⊤} = {⊤} := by
        ext l; simp
      rw [this, geomLaw_top]
    filter_upwards [ae_of_ae_map (hf j) hae] with ω hω
    have hE : episodeEntry (fun t => cpath β s (d₀ ω) (fun n => ξ n ω) t) c j < ⊤ := by
      by_contra hcon
      rw [not_lt_top_iff] at hcon
      have : episodeLength (fun t => cpath β s (d₀ ω) (fun n => ξ n ω) t) c j = ⊤ := by
        unfold episodeLength; rw [if_pos hcon]
      rw [this] at hω
      exact lt_irrefl _ hω
    refine ⟨hE, ?_, one_le_episodeLength _ c j hE.ne, hω⟩
    rw [episodeExit_eq_add]
    exact ENat.add_lt_top.mpr ⟨hE, hω⟩
  · -- independence
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    have hset : (⋂ i ∈ S, (fun ω => episodeLength
        (fun t => cpath β s (d₀ ω) (fun n => ξ n ω) t) c i) ⁻¹' sets i) =
        {ω | ∀ i ∈ S, episodeLength (fun t => cpath β s (d₀ ω) (fun n => ξ n ω) t) c i ∈ sets i} := by
      ext ω; simp
    rw [hset, hPS S sets]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    exact (hP1 i (sets i)).symm
  · intro i j
    exact ⟨hf i, hf j, by rw [hmap i, hmap j]⟩
  · intro j k
    constructor
    · have := hP1 j {l : ℕ∞ | (k : ℕ∞) < l}
      simp only [Set.mem_ofPred_eq] at this
      rw [measureReal_def, this, geomLaw_gt p hp0 hp1 k, ENNReal.toReal_ofReal (pow_nonneg hp0 k)]
    · have := hP1 j {((k + 1 : ℕ) : ℕ∞)}
      simp only [Set.mem_singleton_iff] at this
      rw [measureReal_def, this, geomLaw_singleton p hp0 hp1 k,
        ENNReal.toReal_ofReal (mul_nonneg (by linarith) (pow_nonneg hp0 k)), hpq]
  · intro j
    refine ⟨measurable_lengthValue.comp_aemeasurable (hf j), ?_, hext j, ?_⟩
    · rw [hext j]; exact ENNReal.ofReal_lt_top
    · unfold meanLength
      rw [hext j, ENNReal.toReal_ofReal (div_nonneg zero_le_one (hcdf_pos _).le)]

end AutomatedMarketStress557.Persistence
end

-- ===== module Main =====
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace AutomatedMarketStress557.Persistence

theorem main_cdf_pos (ν : Measure ℝ) [IsProbabilityMeasure ν] (hmono : StrictMono (cdf ν))
    (x : ℝ) : 0 < cdf ν x :=
  lt_of_le_of_lt (cdf_nonneg ν (x - 1)) (hmono (by linarith))

theorem main_ratio_tendsto (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmono : StrictMono (cdf ν)) (a : ℝ) :
    Tendsto (fun u : ℝ => cdf ν (a + u) / cdf ν (a - u)) atTop atTop := by
  have h1 : Tendsto (fun u : ℝ => cdf ν (a + u)) atTop (𝓝 1) :=
    (tendsto_cdf_atTop ν).comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have h0 : Tendsto (fun u : ℝ => cdf ν (a - u)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun u => main_cdf_pos ν hmono _⟩
    refine (tendsto_cdf_atBot ν).comp ?_
    exact tendsto_atBot_add_const_left _ a tendsto_neg_atTop_atBot |>.congr (fun u => by ring)
  have := h1.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp h0)
  simpa [div_eq_mul_inv] using this

theorem main_thm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (d₀ : Ω → ℝ) (ξ : ℕ → Ω → ℝ) (hM : Model P ν d₀ ξ)
    (s : ℝ) (hs : 0 < s) :
    (∀ (β : ℝ) (t : ℕ), 1 ≤ t →
      HasLaw (returns β s d₀ ξ t) (marginalMixture ν β s) P ∧
      (∀ x : ℝ, cdf (Measure.map (returns β s d₀ ξ t) P) x =
        (1 / 2 : ℝ) * cdf ν ((x - β) / s) +
        (1 / 2 : ℝ) * cdf ν ((x + β) / s)) ∧
      Measure.map (returns β s d₀ ξ t) P = Measure.map (returns (-β) s d₀ ξ t) P ∧
      Measure.map (returns β s d₀ ξ t) P = Measure.map (returns |β| s d₀ ξ t) P ∧
      (MemLp (ξ 0) 2 P → MemLp (returns β s d₀ ξ t) 2 P ∧
        variance (returns β s d₀ ξ t) P = β ^ 2 + s ^ 2 * variance (ξ 0) P) ∧
      P {ω | returns β s d₀ ξ t ω = 0} = 0 ∧
      (∀ c : ℝ, 0 ≤ c →
        P.real {ω | returns β s d₀ ξ t ω < -c} =
          (1 / 2 : ℝ) * (cdf ν ((-c - β) / s) + cdf ν ((β - c) / s)) ∧
        P.real {ω | returns β s d₀ ξ t ω < -c} =
          P.real {ω | returns (-β) s d₀ ξ t ω < -c})) ∧
    (∀ β c : ℝ, 0 ≤ c →
      0 < cdf ν ((c - β) / s) ∧ cdf ν ((c - β) / s) < 1 ∧
      (∀ᵐ ω ∂P, ∀ j : ℕ,
        episodeEntry (fun t => returns β s d₀ ξ t ω) c j < ⊤ ∧
        episodeExit (fun t => returns β s d₀ ξ t ω) c j < ⊤ ∧
        1 ≤ episodeLength (fun t => returns β s d₀ ξ t ω) c j ∧
        episodeLength (fun t => returns β s d₀ ξ t ω) c j < ⊤) ∧
      iIndepFun (fun j ω => episodeLength (fun t => returns β s d₀ ξ t ω) c j) P ∧
      (∀ i j : ℕ, IdentDistrib
        (fun ω => episodeLength (fun t => returns β s d₀ ξ t ω) c i)
        (fun ω => episodeLength (fun t => returns β s d₀ ξ t ω) c j) P P) ∧
      (∀ j k : ℕ,
        P.real {ω | (k : ℕ∞) < episodeLength (fun t => returns β s d₀ ξ t ω) c j} =
          cdf ν ((β - c) / s) ^ k ∧
        P.real {ω | episodeLength (fun t => returns β s d₀ ξ t ω) c j =
          ((k + 1 : ℕ) : ℕ∞)} =
          cdf ν ((c - β) / s) * cdf ν ((β - c) / s) ^ k) ∧
      (∀ j : ℕ,
        AEMeasurable (fun ω => lengthValue
          (episodeLength (fun t => returns β s d₀ ξ t ω) c j)) P ∧
        extendedMeanLength P β s c d₀ ξ j < ⊤ ∧
        extendedMeanLength P β s c d₀ ξ j = ENNReal.ofReal (1 / cdf ν ((c - β) / s)) ∧
        meanLength P β s c d₀ ξ j = 1 / cdf ν ((c - β) / s))) ∧
    (∀ c : ℝ, 0 ≤ c → ∀ j : ℕ, StrictMono (fun β : ℝ => meanLength P β s c d₀ ξ j)) ∧
    (∀ β c : ℝ, 0 < β → 0 ≤ c → ∀ j : ℕ,
      meanLength P β s c d₀ ξ j / meanLength P (-β) s c d₀ ξ j =
        cdf ν ((c + β) / s) / cdf ν ((c - β) / s) ∧
      1 < meanLength P β s c d₀ ξ j / meanLength P (-β) s c d₀ ξ j) ∧
    (∀ a : ℝ, 0 ≤ a →
      Tendsto (fun u : ℝ => cdf ν (a + u) / cdf ν (a - u)) atTop atTop ∧
      ∀ j : ℕ, Tendsto (fun u : ℝ =>
        meanLength P (s * u) s (s * a) d₀ ξ j /
        meanLength P (-(s * u)) s (s * a) d₀ ξ j) atTop atTop) := by
  have h1 := part1 P ν d₀ ξ hM s hs
  have h2 := part2 P ν d₀ ξ hM s hs
  have hmono : StrictMono (cdf ν) := hM.2.1
  have hmean : ∀ β c : ℝ, 0 ≤ c → ∀ j : ℕ, meanLength P β s c d₀ ξ j = 1 / cdf ν ((c - β) / s) :=
    fun β c hc j => ((h2 β c hc).2.2.2.2.2.2 j).2.2.2
  have hratio : ∀ β c : ℝ, 0 < β → 0 ≤ c → ∀ j : ℕ,
      meanLength P β s c d₀ ξ j / meanLength P (-β) s c d₀ ξ j =
        cdf ν ((c + β) / s) / cdf ν ((c - β) / s) ∧
      1 < meanLength P β s c d₀ ξ j / meanLength P (-β) s c d₀ ξ j := by
    intro β c hβ hc j
    have hA := main_cdf_pos ν hmono ((c - β) / s)
    have hB := main_cdf_pos ν hmono ((c + β) / s)
    have heq : meanLength P β s c d₀ ξ j / meanLength P (-β) s c d₀ ξ j =
        cdf ν ((c + β) / s) / cdf ν ((c - β) / s) := by
      rw [hmean β c hc j, hmean (-β) c hc j, sub_neg_eq_add]
      field_simp
    refine ⟨heq, ?_⟩
    rw [heq, one_lt_div hA]
    exact hmono (div_lt_div_of_pos_right (by linarith) hs)
  refine ⟨h1, h2, ?_, hratio, ?_⟩
  · intro c hc j β₁ β₂ hβ
    simp only [hmean _ c hc j]
    apply one_div_lt_one_div_of_lt (main_cdf_pos ν hmono _)
    exact hmono (div_lt_div_of_pos_right (by linarith) hs)
  · intro a ha
    refine ⟨main_ratio_tendsto ν hmono a, fun j => ?_⟩
    refine (main_ratio_tendsto ν hmono a).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hsu : 0 < s * u := mul_pos hs hu
    rw [(hratio (s * u) (s * a) hsu (by positivity) j).1]
    congr 2 <;> field_simp

end AutomatedMarketStress557.Persistence
end

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open AutomatedMarketStress557.Persistence

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (d₀ : Ω → ℝ) (ξ : ℕ → Ω → ℝ) (hM : Model P ν d₀ ξ)
    (s : ℝ) (hs : 0 < s) :
    (∀ (β : ℝ) (t : ℕ), 1 ≤ t →
      HasLaw (returns β s d₀ ξ t) (marginalMixture ν β s) P ∧
      (∀ x : ℝ, cdf (Measure.map (returns β s d₀ ξ t) P) x =
        (1 / 2 : ℝ) * cdf ν ((x - β) / s) +
        (1 / 2 : ℝ) * cdf ν ((x + β) / s)) ∧
      Measure.map (returns β s d₀ ξ t) P = Measure.map (returns (-β) s d₀ ξ t) P ∧
      Measure.map (returns β s d₀ ξ t) P = Measure.map (returns |β| s d₀ ξ t) P ∧
      (MemLp (ξ 0) 2 P → MemLp (returns β s d₀ ξ t) 2 P ∧
        variance (returns β s d₀ ξ t) P = β ^ 2 + s ^ 2 * variance (ξ 0) P) ∧
      P {ω | returns β s d₀ ξ t ω = 0} = 0 ∧
      (∀ c : ℝ, 0 ≤ c →
        P.real {ω | returns β s d₀ ξ t ω < -c} =
          (1 / 2 : ℝ) * (cdf ν ((-c - β) / s) + cdf ν ((β - c) / s)) ∧
        P.real {ω | returns β s d₀ ξ t ω < -c} =
          P.real {ω | returns (-β) s d₀ ξ t ω < -c})) ∧
    (∀ β c : ℝ, 0 ≤ c →
      0 < cdf ν ((c - β) / s) ∧ cdf ν ((c - β) / s) < 1 ∧
      (∀ᵐ ω ∂P, ∀ j : ℕ,
        episodeEntry (fun t => returns β s d₀ ξ t ω) c j < ⊤ ∧
        episodeExit (fun t => returns β s d₀ ξ t ω) c j < ⊤ ∧
        1 ≤ episodeLength (fun t => returns β s d₀ ξ t ω) c j ∧
        episodeLength (fun t => returns β s d₀ ξ t ω) c j < ⊤) ∧
      iIndepFun (fun j ω => episodeLength (fun t => returns β s d₀ ξ t ω) c j) P ∧
      (∀ i j : ℕ, IdentDistrib
        (fun ω => episodeLength (fun t => returns β s d₀ ξ t ω) c i)
        (fun ω => episodeLength (fun t => returns β s d₀ ξ t ω) c j) P P) ∧
      (∀ j k : ℕ,
        P.real {ω | (k : ℕ∞) < episodeLength (fun t => returns β s d₀ ξ t ω) c j} =
          cdf ν ((β - c) / s) ^ k ∧
        P.real {ω | episodeLength (fun t => returns β s d₀ ξ t ω) c j =
          ((k + 1 : ℕ) : ℕ∞)} =
          cdf ν ((c - β) / s) * cdf ν ((β - c) / s) ^ k) ∧
      (∀ j : ℕ,
        AEMeasurable (fun ω => lengthValue
          (episodeLength (fun t => returns β s d₀ ξ t ω) c j)) P ∧
        extendedMeanLength P β s c d₀ ξ j < ⊤ ∧
        extendedMeanLength P β s c d₀ ξ j = ENNReal.ofReal (1 / cdf ν ((c - β) / s)) ∧
        meanLength P β s c d₀ ξ j = 1 / cdf ν ((c - β) / s))) ∧
    (∀ c : ℝ, 0 ≤ c → ∀ j : ℕ, StrictMono (fun β : ℝ => meanLength P β s c d₀ ξ j)) ∧
    (∀ β c : ℝ, 0 < β → 0 ≤ c → ∀ j : ℕ,
      meanLength P β s c d₀ ξ j / meanLength P (-β) s c d₀ ξ j =
        cdf ν ((c + β) / s) / cdf ν ((c - β) / s) ∧
      1 < meanLength P β s c d₀ ξ j / meanLength P (-β) s c d₀ ξ j) ∧
    (∀ a : ℝ, 0 ≤ a →
      Tendsto (fun u : ℝ => cdf ν (a + u) / cdf ν (a - u)) atTop atTop ∧
      ∀ j : ℕ, Tendsto (fun u : ℝ =>
        meanLength P (s * u) s (s * a) d₀ ξ j /
        meanLength P (-(s * u)) s (s * a) d₀ ξ j) atTop atTop) :=
  AutomatedMarketStress557.Persistence.main_thm P ν d₀ ξ hM s hs
