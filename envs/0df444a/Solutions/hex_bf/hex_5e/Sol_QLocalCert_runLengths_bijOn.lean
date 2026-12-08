-- Prove2me | solution 1 for QLocalCert.runLengths_bijOn
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:29:23.417691+00:00
-- url     : https://prove2.me/submissions/de0aa5e7-b46f-4654-a0fa-f16cf2b3951d

import Mathlib
import Definitions.hex_3a.hex_fc.Def_QLocalCert_runLengths

set_option autoImplicit false

namespace QLocalCert.RL

open QLocalCert

/-- The predicate "position `q` carries a one". -/
def P {N : ℕ} (z : Fin N → Bool) : ℕ → Prop := fun q => ∃ h : q < N, z ⟨q, h⟩ = true

theorem P_finite {N : ℕ} (z : Fin N → Bool) : (Set.ofPred (P z)).Finite :=
  (Set.finite_Iio N).subset fun q (hq : P z q) => hq.1

theorem card_toFinset {N : ℕ} (z : Fin N → Bool) :
    (P_finite z).toFinset.card = (Finset.univ.filter fun p => z p = true).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext q
  simp only [Set.Finite.mem_toFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨h, hz⟩; exact ⟨⟨q, h⟩, hz, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩

theorem onePos_eq {N : ℕ} (z : Fin N → Bool) (k : ℕ) : onePos z k = Nat.nth (P z) k := rfl

/-- A strictly increasing enumeration of a finite set of naturals is `Nat.nth`. -/
theorem nth_unique {p : ℕ → Prop} (hf : (Set.ofPred p).Finite) (c : ℕ → ℕ)
    (hc : ∀ k < hf.toFinset.card, p (c k)) (hmono : StrictMono c) :
    ∀ k, k < hf.toFinset.card → Nat.nth p k = c k := by
  intro k hk
  rw [Nat.nth_eq_orderEmbOfFin hf hk]
  have := Finset.orderEmbOfFin_unique (s := hf.toFinset) rfl
    (f := fun i : Fin hf.toFinset.card => c i)
    (fun x => by simpa using hc x x.2) (fun a b hab => hmono hab)
  exact (congrFun this ⟨k, hk⟩).symm

/-- The positions of the ones of a balanced string. -/
theorem facts {N : ℕ} (z : Fin N → Bool) (hz : Balanced z) :
    (∀ a b, a < b → b < N / 2 → onePos z a < onePos z b) ∧
    (∀ k, k < N / 2 → ∃ hk : onePos z k < N, z ⟨onePos z k, hk⟩ = true) ∧
    (∀ q : Fin N, z q = true → ∃ k, k < N / 2 ∧ onePos z k = q.val) := by
  have hcard : (P_finite z).toFinset.card = N / 2 := (card_toFinset z).trans hz
  refine ⟨fun a b hab hb => ?_, fun k hk => ?_, fun q hq => ?_⟩
  · exact Nat.nth_strictMonoOn (P_finite z) (by rw [Set.mem_Iio, hcard]; omega)
      (by rw [Set.mem_Iio, hcard]; exact hb) hab
  · exact Nat.nth_mem_of_lt_card (P_finite z) (by rw [hcard]; exact hk)
  · obtain ⟨k, hk, hk'⟩ := Nat.exists_lt_card_finite_nth_eq (P_finite z) (x := q.val) ⟨q.2, hq⟩
    exact ⟨k, hcard ▸ hk, hk'⟩

/-- The run-length function on natural indices. -/
def g (N : ℕ) (p : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then p 0 else if i < N / 2 then p i - p (i - 1) - 1 else N - 1 - p (N / 2 - 1)

theorem runLengths_eq {N : ℕ} (z : Fin N → Bool) (i : Fin (N / 2 + 1)) :
    runLengths z i = g N (onePos z) i.val := rfl

theorem tele (N : ℕ) (p : ℕ → ℕ) (hmono : ∀ a b, a < b → b < N / 2 → p a < p b) :
    ∀ j, j < N / 2 → ∑ i ∈ Finset.range (j + 1), g N p i + j = p j := by
  intro j
  induction j with
  | zero => intro _; simp [g]
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hmono j (j + 1) (by omega) hj
    rw [Finset.sum_range_succ]
    have : g N p (j + 1) = p (j + 1) - p j - 1 := by
      simp [g, hj]
    omega

theorem sum_eq {N : ℕ} (hN : Even N) (z : Fin N → Bool) (hz : Balanced z) :
    ∑ i, runLengths z i = N / 2 := by
  obtain ⟨hmono, hmem, -⟩ := facts z hz
  simp only [runLengths_eq]
  rw [Fin.sum_univ_eq_sum_range (fun i => g N (onePos z) i) (N / 2 + 1)]
  rcases Nat.eq_zero_or_pos (N / 2) with h0 | hpos
  · have hN0 : N = 0 := by obtain ⟨m, hm⟩ := hN; omega
    subst hN0
    have : onePos z 0 = 0 := by
      rw [onePos_eq]
      exact Nat.nth_of_card_le (P_finite z) (by rw [card_toFinset]; simp)
    simp [g, this]
  · have h1 := tele N (onePos z) hmono (N / 2 - 1) (by omega)
    obtain ⟨hk, -⟩ := hmem (N / 2 - 1) (by omega)
    rw [Finset.sum_range_succ]
    have e : N / 2 - 1 + 1 = N / 2 := by omega
    rw [e] at h1
    have hg : g N (onePos z) (N / 2) = N - 1 - onePos z (N / 2 - 1) := by
      simp [g]; omega
    obtain ⟨m, hm⟩ := hN
    omega

theorem pos_eq {N : ℕ} (z t : Fin N → Bool) (hz : Balanced z) (ht : Balanced t)
    (h : runLengths z = runLengths t) : ∀ k, k < N / 2 → onePos z k = onePos t k := by
  obtain ⟨hmz, -, -⟩ := facts z hz
  obtain ⟨hmt, -, -⟩ := facts t ht
  intro k
  induction k with
  | zero =>
    intro hk
    have := congrFun h ⟨0, by omega⟩
    simpa [runLengths_eq, g] using this
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have := congrFun h ⟨k + 1, by omega⟩
    simp only [runLengths_eq, g, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, hk, if_true,
      Nat.add_sub_cancel] at this
    have a := hmz k (k + 1) (by omega) hk
    have b := hmt k (k + 1) (by omega) hk
    omega

theorem imp {N : ℕ} (z t : Fin N → Bool) (hz : Balanced z) (ht : Balanced t)
    (h : ∀ k, k < N / 2 → onePos z k = onePos t k) (q : Fin N) (hq : z q = true) : t q = true := by
  obtain ⟨k, hk, hkq⟩ := (facts z hz).2.2 q hq
  obtain ⟨hk', ht'⟩ := (facts t ht).2.1 k hk
  have : (⟨onePos t k, hk'⟩ : Fin N) = q := Fin.ext ((h k hk).symm.trans hkq)
  rwa [this] at ht'

theorem inj {N : ℕ} (z t : Fin N → Bool) (hz : Balanced z) (ht : Balanced t)
    (h : runLengths z = runLengths t) : z = t := by
  have h1 := pos_eq z t hz ht h
  funext q
  have a := imp z t hz ht h1 q
  have b := imp t z ht hz (fun k hk => (h1 k hk).symm) q
  cases hzq : z q <;> cases htq : t q <;> simp_all

theorem g_zero (N : ℕ) (p : ℕ → ℕ) : g N p 0 = p 0 := by simp [g]

theorem g_mid (N : ℕ) (p : ℕ → ℕ) (i : ℕ) (hi : 0 < i) (hlt : i < N / 2) :
    g N p i = p i - p (i - 1) - 1 := by
  simp [g, hlt, Nat.pos_iff_ne_zero.1 hi]

theorem g_top (N : ℕ) (p : ℕ → ℕ) (hpos : 0 < N / 2) :
    g N p (N / 2) = N - 1 - p (N / 2 - 1) := by
  simp [g, Nat.pos_iff_ne_zero.1 hpos]

theorem surj {N : ℕ} (hN : Even N) (r : Fin (N / 2 + 1) → ℕ) (hr : ∑ i, r i = N / 2) :
    ∃ z : Fin N → Bool, Balanced z ∧ runLengths z = r := by
  obtain ⟨m, hm⟩ := hN
  obtain ⟨r', hr'⟩ : ∃ r' : ℕ → ℕ, ∀ i : Fin (N / 2 + 1), r' i.val = r i :=
    ⟨fun i => if hi : i < N / 2 + 1 then r ⟨i, hi⟩ else 0, fun i => dif_pos i.2⟩
  have hsum : ∑ i ∈ Finset.range (N / 2 + 1), r' i = N / 2 := by
    exact (Fin.sum_univ_eq_sum_range r' (N / 2 + 1)).symm.trans
      ((Finset.sum_congr rfl fun i _ => hr' i).trans hr)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ k, c k = ∑ i ∈ Finset.range (k + 1), r' i + k :=
    ⟨_, fun _ => rfl⟩
  have hcsucc : ∀ k, c (k + 1) = c k + r' (k + 1) + 1 := by
    intro k; rw [hc, hc, Finset.sum_range_succ]; ring
  have hcmono : StrictMono c := strictMono_nat_of_lt_succ fun k => by rw [hcsucc]; omega
  have hcN : ∀ k, k < N / 2 → c k < N := by
    intro k hk
    have : ∑ i ∈ Finset.range (k + 1), r' i ≤ ∑ i ∈ Finset.range (N / 2 + 1), r' i :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
    rw [hc]; omega
  let z : Fin N → Bool := fun q => decide (∃ k, k < N / 2 ∧ c k = q.val)
  have hP : ∀ q, P z q ↔ ∃ k, k < N / 2 ∧ c k = q := by
    intro q
    constructor
    · rintro ⟨hq, hz⟩; exact of_decide_eq_true hz
    · rintro ⟨k, hk, rfl⟩; exact ⟨hcN k hk, decide_eq_true ⟨k, hk, rfl⟩⟩
  have hfin : (P_finite z).toFinset = (Finset.range (N / 2)).image c := by
    ext q
    simp only [Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_range]
    exact (hP q).trans ⟨fun ⟨k, hk, e⟩ => ⟨k, hk, e⟩, fun ⟨k, hk, e⟩ => ⟨k, hk, e⟩⟩
  have hcard : (P_finite z).toFinset.card = N / 2 := by
    rw [hfin, Finset.card_image_of_injective _ hcmono.injective, Finset.card_range]
  have hbal : Balanced z := (card_toFinset z).symm.trans hcard
  have hnth : ∀ k, k < N / 2 → onePos z k = c k := by
    intro k hk
    rw [onePos_eq]
    exact nth_unique (P_finite z) c (fun k hk => (hP (c k)).2 ⟨k, hcard ▸ hk, rfl⟩) hcmono k
      (hcard ▸ hk)
  refine ⟨z, hbal, funext fun i => ?_⟩
  rw [runLengths_eq, ← hr' i]
  obtain ⟨i, hi⟩ := i
  show g N (onePos z) i = r' i
  rcases Nat.eq_zero_or_pos (N / 2) with h0 | hpos
  · have hi0 : i = 0 := by omega
    subst hi0
    have hz0 : onePos z 0 = 0 := by
      rw [onePos_eq]
      exact Nat.nth_of_card_le (P_finite z) (by rw [hcard]; omega)
    have : r' 0 = 0 := by
      rw [h0] at hsum
      simpa using hsum
    rw [g_zero, hz0, this]
  · rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      rw [g_zero, hnth 0 hpos, hc]; simp
    · rcases Nat.lt_or_ge i (N / 2) with hlt | hge
      · have e : i - 1 + 1 = i := by omega
        have h1 := hcsucc (i - 1)
        rw [e] at h1
        rw [g_mid _ _ _ hi0 hlt, hnth _ hlt, hnth _ (by omega)]
        omega
      · have hi2 : i = N / 2 := by omega
        subst hi2
        rw [g_top _ _ hpos, hnth _ (by omega), hc]
        have h1 : ∑ i ∈ Finset.range (N / 2 + 1), r' i =
            ∑ i ∈ Finset.range (N / 2 - 1 + 1), r' i + r' (N / 2) := by
          have e : N / 2 - 1 + 1 = N / 2 := by omega
          rw [e, Finset.sum_range_succ]
        omega

end QLocalCert.RL

open QLocalCert QLocalCert.RL in
theorem solution (N : ℕ) (hN : Even N) :
    Set.BijOn runLengths {z : Fin N → Bool | Balanced z}
      {r : Fin (N / 2 + 1) → ℕ | ∑ i, r i = N / 2} := by
  refine ⟨fun z hz => sum_eq hN z hz, fun z hz t ht h => inj z t hz ht h, fun r hr => ?_⟩
  obtain ⟨z, hz, hzr⟩ := surj hN r hr
  exact ⟨z, hz, hzr⟩

