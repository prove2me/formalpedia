-- Prove2me | solution 1 for OnlineCarpoolingLei.Oblivious.backward_witness_family
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:46:50.256732+00:00
-- url     : https://prove2.me/submissions/fbcf0ede-0150-476e-bd6b-d374e59ecfe1

import Mathlib
import Definitions.hex_4a.hex_bf.Def_OnlineCarpoolingLei_Oblivious_Model
import Definitions.hex_53.hex_50.Def_OnlineCarpoolingLei_Oblivious_Threshold
import Theorems.hex_93.hex_c5.Thm_OnlineCarpoolingLei_Oblivious_backward_step
open OnlineCarpoolingLei.Oblivious
namespace A4W
open Classical in
noncomputable def leaves {n : ℕ} (E : ℕ → Edge n) (K ℓ : ℕ) :
    ℕ → Finset (Fin n) → ℕ → Finset (ℕ × Finset (Fin n))
  | 0, S, _ => {(0, S)}
  | t + 1, S, j =>
      if S = ∅ ∨ S.card = K ∨ ℓ ≤ j then {(t + 1, S)}
      else if (E t).Crosses S then
        leaves E K ℓ t S (j + 1) ∪ leaves E K ℓ t (splus (E t) S) (j + 1) ∪
          leaves E K ℓ t (sminus (E t) S) (j + 1)
      else leaves E K ℓ t S j
theorem leaves_zero {n : ℕ} (E : ℕ → Edge n) (K ℓ : ℕ) (S : Finset (Fin n)) (j : ℕ) :
    leaves E K ℓ 0 S j = {(0, S)} := rfl
open Classical in
theorem leaves_succ {n : ℕ} (E : ℕ → Edge n) (K ℓ t : ℕ) (S : Finset (Fin n)) (j : ℕ) :
    leaves E K ℓ (t + 1) S j =
      if S = ∅ ∨ S.card = K ∨ ℓ ≤ j then {(t + 1, S)}
      else if (E t).Crosses S then
        leaves E K ℓ t S (j + 1) ∪ leaves E K ℓ t (splus (E t) S) (j + 1) ∪
          leaves E K ℓ t (sminus (E t) S) (j + 1)
      else leaves E K ℓ t S j := by
  rw [leaves]
theorem leaves_card {n : ℕ} (E : ℕ → Edge n) (K ℓ : ℕ) :
    ∀ t (S : Finset (Fin n)) (j : ℕ), (leaves E K ℓ t S j).card ≤ 3 ^ (ℓ - j) := by
  intro t
  induction t with
  | zero => intro S j; rw [leaves_zero]; simp [Nat.one_le_pow]
  | succ t ih =>
    intro S j
    rw [leaves_succ]
    split_ifs with h1 h2
    · simp [Nat.one_le_pow]
    · have hj : j < ℓ := by
        by_contra h; exact h1 (Or.inr (Or.inr (by omega)))
      have he : ℓ - j = (ℓ - (j + 1)) + 1 := by omega
      calc _ ≤ (leaves E K ℓ t S (j + 1) ∪ leaves E K ℓ t (splus (E t) S) (j + 1)).card +
              (leaves E K ℓ t (sminus (E t) S) (j + 1)).card := Finset.card_union_le _ _
        _ ≤ (leaves E K ℓ t S (j + 1)).card + (leaves E K ℓ t (splus (E t) S) (j + 1)).card +
              (leaves E K ℓ t (sminus (E t) S) (j + 1)).card := by
            gcongr; exact Finset.card_union_le _ _
        _ ≤ 3 ^ (ℓ - (j + 1)) + 3 ^ (ℓ - (j + 1)) + 3 ^ (ℓ - (j + 1)) := by
            gcongr <;> exact ih _ _
        _ = 3 ^ (ℓ - j) := by rw [he, pow_succ]; ring
    · exact ih S j
theorem leaves_local {n : ℕ} (K ℓ : ℕ) :
    ∀ t (E E' : ℕ → Edge n), (∀ s < t, E s = E' s) →
      ∀ (S : Finset (Fin n)) (j : ℕ), leaves E K ℓ t S j = leaves E' K ℓ t S j := by
  intro t
  induction t with
  | zero => intro E E' _ S j; rfl
  | succ t ih =>
    intro E E' h S j
    have h' : ∀ s < t, E s = E' s := fun s hs => h s (by omega)
    rw [leaves_succ, leaves_succ, h t (by omega), ih E E' h', ih E E' h', ih E E' h', ih E E' h']
theorem card_splus_le {n : ℕ} (e : Edge n) (S : Finset (Fin n)) (h : e.Crosses S) :
    (splus e S).card ≤ S.card + 1 := by
  unfold splus Edge.Crosses Xor at *
  rcases h with ⟨hu, _⟩ | ⟨hv, _⟩
  · calc (S ∪ {e.u, e.v}).card ≤ (insert e.v S).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with hx | hx | hx
          · exact Or.inr hx
          · exact Or.inr (hx ▸ hu)
          · exact Or.inl hx
      _ ≤ S.card + 1 := Finset.card_insert_le _ _
  · calc (S ∪ {e.u, e.v}).card ≤ (insert e.u S).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with hx | hx | hx
          · exact Or.inr hx
          · exact Or.inl hx
          · exact Or.inr (hx ▸ hv)
      _ ≤ S.card + 1 := Finset.card_insert_le _ _
theorem card_sminus_le {n : ℕ} (e : Edge n) (S : Finset (Fin n)) :
    (sminus e S).card ≤ S.card := Finset.card_le_card Finset.sdiff_subset
theorem leaves_mem {n : ℕ} (E : ℕ → Edge n) (K ℓ : ℕ) :
    ∀ t (S : Finset (Fin n)) (j : ℕ), ∀ w ∈ leaves E K ℓ t S j,
      w.1 ≤ t ∧ (S.card ≤ K → w.2.card ≤ K) := by
  intro t
  induction t with
  | zero => intro S j w hw; rw [leaves_zero, Finset.mem_singleton] at hw; subst hw; simp
  | succ t ih =>
    intro S j w hw
    rw [leaves_succ] at hw
    split_ifs at hw with h1 h2
    · rw [Finset.mem_singleton] at hw; subst hw; simp
    · have hK : S.card ≤ K → S.card < K := by
        intro h; by_contra h'; exact h1 (Or.inr (Or.inl (by omega)))
      simp only [Finset.mem_union] at hw
      rcases hw with (hw | hw) | hw
      · obtain ⟨a, b⟩ := ih _ _ w hw; exact ⟨by omega, b⟩
      · obtain ⟨a, b⟩ := ih _ _ w hw
        refine ⟨by omega, fun h => b ?_⟩
        have := card_splus_le (E t) S h2; have := hK h; omega
      · obtain ⟨a, b⟩ := ih _ _ w hw
        refine ⟨by omega, fun h => b ?_⟩
        have := card_sminus_le (E t) S; omega
    · obtain ⟨a, b⟩ := ih _ _ w hw; exact ⟨by omega, b⟩
theorem sum_vecZ {n : ℕ} (e : Edge n) (S : Finset (Fin n)) :
    ∑ i ∈ S, e.vecZ i = (if e.u ∈ S then 1 else 0) - (if e.v ∈ S then 1 else 0) := by
  simp only [Edge.vecZ]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
theorem setSum_traj_succ {n : ℕ} (E : ℕ → Edge n) (ε : ℕ → ℤ) (t : ℕ) (S : Finset (Fin n)) :
    setSum (traj E ε (t + 1)) S = setSum (traj E ε t) S +
      ε t * ((if (E t).u ∈ S then 1 else 0) - (if (E t).v ∈ S then 1 else 0)) := by
  unfold setSum
  simp only [traj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_vecZ]
theorem Athr_pos (D k : ℕ) (hD : 300 ≤ D) (hk1 : 1 ≤ k) (hk : k ≤ Kc D) : 0 < Athr D k := by
  unfold Kc at hk
  have h40 : 40 * k ≤ D := by omega
  unfold Athr
  have h1 : (1 : ℤ) ≤ k := by exact_mod_cast hk1
  have h2 : (40 : ℤ) * k ≤ D := by exact_mod_cast h40
  nlinarith
theorem AK_ge (D : ℕ) (hD : 300 ≤ D) : (D : ℝ) ^ 2 / 80 ≤ (Athr D (Kc D) : ℝ) := by
  unfold Kc Athr
  have h1 : 40 * (D / 40) ≤ D := by omega
  have h2 : D < 40 * (D / 40) + 40 := by omega
  set K := D / 40
  have h1' : (40 : ℝ) * K ≤ D := by exact_mod_cast h1
  have h2' : (D : ℝ) < 40 * K + 40 := by exact_mod_cast h2
  have hD' : (300 : ℝ) ≤ D := by exact_mod_cast hD
  push_cast
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ K) (by linarith : (0 : ℝ) ≤ D - 40 * K)]
theorem leaf_ok {n : ℕ} (D : ℕ) (hD : 300 ≤ D) (d : ℕ → Fin n → ℤ) (t : ℕ) (S : Finset (Fin n))
    (j : ℕ) (hS : S.Nonempty) (hK : S.card ≤ Kc D) (hj : (j : ℤ) ≤ slack D d t S)
    (hleaf : S.card = Kc D ∨ ellc D ≤ j) : (D : ℝ) ^ 2 / 80 ≤ (setSum (d t) S : ℝ) := by
  have hA := Athr_pos D S.card hD (Finset.card_pos.mpr hS) hK
  unfold slack at hj
  have hjR : (j : ℝ) ≤ (setSum (d t) S : ℝ) - (Athr D S.card : ℝ) := by exact_mod_cast hj
  have hAR : (0 : ℝ) < (Athr D S.card : ℝ) := by exact_mod_cast hA
  have hj0 : (0 : ℝ) ≤ j := by positivity
  rcases hleaf with h | h
  · have := AK_ge D hD; rw [← h] at this; linarith
  · have h1 : (D : ℝ) ^ 2 / 80 ≤ (ellc D : ℝ) := Nat.le_ceil _
    have h2 : (ellc D : ℝ) ≤ j := by exact_mod_cast h
    linarith
theorem path {n : ℕ} (E : ℕ → Edge n) (T D : ℕ) (hD : 300 ≤ D) (ε : ℕ → ℤ)
    (hε : IsSignSeq ε) (hgap : GapAtMost E ε T 29) :
    ∀ t, t ≤ T → ∀ (S : Finset (Fin n)) (j : ℕ), S.Nonempty → S.card ≤ Kc D →
      (j : ℤ) ≤ slack D (traj E ε) t S →
      ∃ w ∈ leaves E (Kc D) (ellc D) t S j, w.2.Nonempty ∧
        (D : ℝ) ^ 2 / 80 ≤ (setSum (traj E ε w.1) w.2 : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro _ S j hS hK hj
    exfalso
    have hA := Athr_pos D S.card hD (Finset.card_pos.mpr hS) hK
    have : slack D (traj E ε) 0 S = - Athr D S.card := by simp [slack, setSum, traj]
    have hj0 : (0 : ℤ) ≤ j := by positivity
    linarith
  | succ t ih =>
    intro ht S j hS hK hj
    rw [leaves_succ]
    split_ifs with h1 h2
    · refine ⟨(t + 1, S), Finset.mem_singleton_self _, hS, ?_⟩
      rcases h1 with h | h | h
      · exact absurd h (Finset.nonempty_iff_ne_empty.mp hS)
      · exact leaf_ok D hD _ _ S j hS hK hj (Or.inl h)
      · exact leaf_ok D hD _ _ S j hS hK hj (Or.inr h)
    · have hlt : S.card < Kc D := by
        by_contra h'; exact h1 (Or.inr (Or.inl (by omega)))
      have hcr : (E (t + 1 - 1)).Crosses S := by simpa using h2
      obtain ⟨S', hS', hstep, hne⟩ :=
        backward_step E T D hD ε hε hgap (t + 1) (by omega) ht S hS hcr
      simp only [Nat.add_sub_cancel] at hS' hstep hne
      have hj0 : (0 : ℤ) ≤ slack D (traj E ε) (t + 1) S := le_trans (by positivity) hj
      have hS'ne := hne hj0
      have hsub : leaves E (Kc D) (ellc D) t S' (j + 1) ⊆
          leaves E (Kc D) (ellc D) t S (j + 1) ∪
            leaves E (Kc D) (ellc D) t (splus (E t) S) (j + 1) ∪
            leaves E (Kc D) (ellc D) t (sminus (E t) S) (j + 1) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS'
        rcases hS' with h | h | h <;> subst h
        · exact Finset.subset_union_left.trans Finset.subset_union_left
        · exact Finset.subset_union_right.trans Finset.subset_union_left
        · exact Finset.subset_union_right
      have hK' : S'.card ≤ Kc D := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS'
        rcases hS' with h | h | h <;> subst h
        · exact hK
        · have := card_splus_le (E t) S h2; omega
        · have := card_sminus_le (E t) S; omega
      have hj' : ((j + 1 : ℕ) : ℤ) ≤ slack D (traj E ε) t S' := by push_cast; linarith
      obtain ⟨w, hw, hw2⟩ := ih (by omega) S' (j + 1) hS'ne hK' hj'
      exact ⟨w, hsub hw, hw2⟩
    · have heq : setSum (traj E ε (t + 1)) S = setSum (traj E ε t) S := by
        rw [setSum_traj_succ]
        have : ((if (E t).u ∈ S then 1 else 0) - (if (E t).v ∈ S then 1 else 0) : ℤ) = 0 := by
          unfold Edge.Crosses Xor at h2
          by_cases hu : (E t).u ∈ S <;> by_cases hv : (E t).v ∈ S <;> simp_all
        rw [this, mul_zero, add_zero]
      have hj' : (j : ℤ) ≤ slack D (traj E ε) t S := by
        unfold slack at hj ⊢; rw [← heq]; exact hj
      exact ih (by omega) S j hS hK hj'
theorem traj_neg {n : ℕ} (E : ℕ → Edge n) (ε : ℕ → ℤ) :
    ∀ t, traj E (fun s => -ε s) t = -traj E ε t := by
  intro t
  induction t with
  | zero => simp [traj]
  | succ t ih => simp only [traj, ih, neg_smul]; abel
theorem setSum_neg {n : ℕ} (x : Fin n → ℤ) (S : Finset (Fin n)) :
    setSum (-x) S = -setSum x S := by
  unfold setSum; simp [Finset.sum_neg_distrib]
theorem gap_neg {n : ℕ} (E : ℕ → Edge n) (ε : ℕ → ℤ) (hε : IsSignSeq ε) (T : ℕ)
    (hgap : GapAtMost E ε T 29) : GapAtMost E (fun s => -ε s) T 29 := by
  intro t ht
  have h := hgap t ht
  rw [traj_neg]
  rcases hε t with h1 | h1 <;> simp [receiver, sender, h1] at h ⊢ <;> linarith
end A4W
open A4W in
theorem solution {n : ℕ} (T D : ℕ) (hD : 300 ≤ D) :
    ∃ W : (ℕ → Edge n) → Finset (ℕ × Finset (Fin n)),
      (∀ E E' : ℕ → Edge n, (∀ t < T, E t = E' t) → W E = W E') ∧
      ∀ E : ℕ → Edge n,
        (W E).card ≤ 2 * T * 3 ^ ellc D ∧
        (∀ w ∈ W E, w.1 ≤ T ∧ 1 ≤ w.2.card ∧ w.2.card ≤ Kc D) ∧
        ∀ ε : ℕ → ℤ, IsSignSeq ε → GapAtMost E ε T 29 → D ≤ maxDisc (traj E ε) T →
          ∃ w ∈ W E, ((D : ℝ) ^ 2) / 80 ≤ |(setSum (traj E ε w.1) w.2 : ℝ)| := by
  classical
  have hK7 : 1 ≤ Kc D := by unfold Kc; omega
  refine ⟨fun E => ((Finset.range T).biUnion fun s =>
      ({(E s).u, (E s).v} : Finset (Fin n)).biUnion fun i =>
        leaves E (Kc D) (ellc D) (s + 1) {i} 0).filter (fun w => w.2.Nonempty), ?_, ?_⟩
  · intro E E' h
    have hb : ((Finset.range T).biUnion fun s =>
        ({(E s).u, (E s).v} : Finset (Fin n)).biUnion fun i =>
          leaves E (Kc D) (ellc D) (s + 1) {i} 0) = ((Finset.range T).biUnion fun s =>
        ({(E' s).u, (E' s).v} : Finset (Fin n)).biUnion fun i =>
          leaves E' (Kc D) (ellc D) (s + 1) {i} 0) := by
      apply Finset.biUnion_congr rfl
      intro s hs
      rw [Finset.mem_range] at hs
      rw [h s hs]
      apply Finset.biUnion_congr rfl
      intro i _
      exact leaves_local _ _ (s + 1) E E' (fun r hr => h r (by omega)) _ _
    dsimp only
    rw [hb]
  intro E
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ ((Finset.range T).biUnion fun s =>
          ({(E s).u, (E s).v} : Finset (Fin n)).biUnion fun i =>
            leaves E (Kc D) (ellc D) (s + 1) {i} 0).card := Finset.card_filter_le _ _
      _ ≤ ∑ s ∈ Finset.range T, (({(E s).u, (E s).v} : Finset (Fin n)).biUnion fun i =>
            leaves E (Kc D) (ellc D) (s + 1) {i} 0).card := Finset.card_biUnion_le
      _ ≤ ∑ s ∈ Finset.range T, 2 * 3 ^ ellc D := by
          apply Finset.sum_le_sum
          intro s _
          calc _ ≤ ∑ i ∈ ({(E s).u, (E s).v} : Finset (Fin n)),
                (leaves E (Kc D) (ellc D) (s + 1) {i} 0).card := Finset.card_biUnion_le
            _ ≤ ∑ i ∈ ({(E s).u, (E s).v} : Finset (Fin n)), 3 ^ ellc D := by
                apply Finset.sum_le_sum; intro i _
                have := leaves_card E (Kc D) (ellc D) (s + 1) {i} 0
                simpa using this
            _ ≤ 2 * 3 ^ ellc D := by
                rw [Finset.sum_const, smul_eq_mul]
                apply Nat.mul_le_mul_right
                exact Finset.card_le_two
      _ = 2 * T * 3 ^ ellc D := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  · intro w hw
    rw [Finset.mem_filter, Finset.mem_biUnion] at hw
    obtain ⟨⟨s, hs, hw⟩, hne⟩ := hw
    rw [Finset.mem_biUnion] at hw
    obtain ⟨i, _, hw⟩ := hw
    rw [Finset.mem_range] at hs
    obtain ⟨h1, h2⟩ := leaves_mem E (Kc D) (ellc D) (s + 1) {i} 0 w hw
    exact ⟨by omega, Finset.card_pos.mpr hne, h2 (by simpa using hK7)⟩
  · intro ε hε hgap hM
    have hex : ∃ t, t ≤ T ∧ ∃ i, D ≤ (traj E ε t i).natAbs := by
      unfold maxDisc at hM
      rw [Finset.le_sup_iff (by show ⊥ < D; simp; omega)] at hM
      obtain ⟨t, ht, hM⟩ := hM
      rw [Finset.le_sup_iff (by show ⊥ < D; simp; omega)] at hM
      obtain ⟨i, _, hi⟩ := hM
      exact ⟨t, by simpa [Nat.lt_succ_iff] using ht, i, hi⟩
    have hP : ∃ t, ∃ i, D ≤ (traj E ε t i).natAbs := by
      obtain ⟨t, _, h⟩ := hex; exact ⟨t, h⟩
    set t0 := Nat.find hP with ht0
    have ht0T : t0 ≤ T := by
      obtain ⟨t, ht, h⟩ := hex; exact (Nat.find_min' hP h).trans ht
    have hspec := Nat.find_spec hP
    rw [← ht0] at hspec
    obtain ⟨i, hi⟩ := hspec
    have ht0pos : t0 ≠ 0 := by
      intro h; rw [h] at hi; simp [traj] at hi; omega
    obtain ⟨s, hs⟩ : ∃ s, t0 = s + 1 := ⟨t0 - 1, by omega⟩
    have hmin : ∀ k, (traj E ε s k).natAbs < D := by
      intro k; by_contra h; push Not at h
      have := Nat.find_min hP (show s < Nat.find hP by omega)
      exact this ⟨k, h⟩
    rw [hs] at hi
    have hiend : i = (E s).u ∨ i = (E s).v := by
      by_contra h; push Not at h
      have : traj E ε (s + 1) i = traj E ε s i := by
        simp [traj, Edge.vecZ, h.1, h.2]
      have := hmin i; rw [← ‹traj E ε (s + 1) i = traj E ε s i›] at this; omega
    have hsT : s < T := by omega
    have hwmem : ∀ w ∈ leaves E (Kc D) (ellc D) (s + 1) {i} 0, w.2.Nonempty →
        w ∈ ((Finset.range T).biUnion fun s =>
          ({(E s).u, (E s).v} : Finset (Fin n)).biUnion fun i =>
            leaves E (Kc D) (ellc D) (s + 1) {i} 0).filter (fun w => w.2.Nonempty) := by
      intro w hw hne
      rw [Finset.mem_filter, Finset.mem_biUnion]
      refine ⟨⟨s, Finset.mem_range.mpr hsT, ?_⟩, hne⟩
      rw [Finset.mem_biUnion]
      exact ⟨i, by rcases hiend with h | h <;> simp [h], hw⟩
    have hK1 : ({i} : Finset (Fin n)).card ≤ Kc D := by simpa using hK7
    have hslack : ∀ x : ℤ, D ≤ x → ∀ d : ℕ → Fin n → ℤ, d (s + 1) i = x →
        ((0 : ℕ) : ℤ) ≤ slack D d (s + 1) {i} := by
      intro x hx d hd
      simp [slack, setSum, Athr, hd]; omega
    rcases Int.natAbs_eq (traj E ε (s + 1) i) with h | h
    · have hx : (D : ℤ) ≤ traj E ε (s + 1) i := by rw [h]; exact Int.ofNat_le.mpr hi
      obtain ⟨w, hw, hne, hb⟩ := path E T D hD ε hε hgap (s + 1) (by omega) {i} 0
        (Finset.singleton_nonempty i) hK1 (hslack _ hx _ rfl)
      exact ⟨w, hwmem w hw hne, hb.trans (le_abs_self _)⟩
    · set ε' : ℕ → ℤ := fun t => -ε t
      have hε' : IsSignSeq ε' := by
        intro t; rcases hε t with h | h <;> simp [ε', h]
      have hgap' := gap_neg E ε hε T hgap
      have hx : (D : ℤ) ≤ traj E ε' (s + 1) i := by
        rw [traj_neg]; simp only [Pi.neg_apply]; rw [h, neg_neg]; exact Int.ofNat_le.mpr hi
      obtain ⟨w, hw, hne, hb⟩ := path E T D hD ε' hε' hgap' (s + 1) (by omega) {i} 0
        (Finset.singleton_nonempty i) hK1 (hslack _ hx _ rfl)
      refine ⟨w, hwmem w hw hne, ?_⟩
      rw [traj_neg, setSum_neg] at hb
      push_cast at hb
      exact hb.trans (neg_le_abs _)
