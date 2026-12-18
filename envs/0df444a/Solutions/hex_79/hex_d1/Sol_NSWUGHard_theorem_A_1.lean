-- Prove2me | solution 1 for NSWUGHard.theorem_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:28:50.177919+00:00
-- url     : https://prove2.me/submissions/8567fe09-7f27-4460-b29f-bac7461b0398

import Mathlib
import Definitions.hex_10.hex_5b.Def_NSWUGHard_Family3
import Definitions.hex_96.hex_94.Def_NSWUGHard_Influence
import Theorems.hex_84.hex_e7.Thm_NSWUGHard_AQ_mossel
import Theorems.hex_cd.hex_f2.Thm_NSWUGHard_AQ_eta_facts
import Theorems.hex_df.hex_24.Thm_NSWUGHard_AQ_completeness

noncomputable section
open Classical

namespace NSWUGHard.AQ.Common_pf
open Finset

lemma sum_prod_univ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (g : ι → κ → ℝ) :
    ∑ x : ι → κ, ∏ i, g i (x i) = ∏ i, ∑ j, g i j := by
  have := Finset.sum_prod_piFinset (Finset.univ : Finset κ) g
  rwa [Fintype.piFinset_univ] at this

lemma prod_two {k : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) (F : Fin k → ℝ) :
    ∏ j, F j = F j1 * F j2 * ∏ j ∈ (univ.erase j1).erase j2, F j := by
  rw [← mul_prod_erase univ F (mem_univ j1),
    ← mul_prod_erase (univ.erase j1) F (mem_erase.2 ⟨h.symm, mem_univ j2⟩)]
  ring

lemma card_rest {k : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) : ((univ.erase j1).erase j2).card = k - 2 := by
  rw [card_erase_of_mem (mem_erase.2 ⟨h.symm, mem_univ j2⟩), card_erase_of_mem (mem_univ j1),
    card_univ, Fintype.card_fin]
  omega

lemma mem_rest {k : ℕ} {j1 j2 j : Fin k} (hj : j ∈ (univ.erase j1).erase j2) : j ≠ j1 ∧ j ≠ j2 := by
  simp only [mem_erase, mem_univ, and_true] at hj
  exact ⟨hj.2, hj.1⟩

lemma card_pair {k m : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) (s t : Fin m) :
    ((univ.filter (fun w : Fin k → Fin m => w j1 = s ∧ w j2 = t)).card : ℝ) = (m : ℝ) ^ (k - 2) := by
  rw [card_filter]; push_cast
  let φ : Fin k → Fin m → ℝ := fun j x =>
    if j = j1 then (if x = s then 1 else 0) else if j = j2 then (if x = t then 1 else 0) else 1
  have e : ∀ w : Fin k → Fin m, (if w j1 = s ∧ w j2 = t then (1 : ℝ) else 0) = ∏ j, φ j (w j) := by
    intro w
    rw [prod_two h, prod_eq_one (fun j hj => by
      obtain ⟨h1, h2⟩ := mem_rest hj; simp [φ, h1, h2])]
    simp only [φ, if_true, if_neg (Ne.symm h)]
    split_ifs <;> simp_all
  simp_rw [e]
  rw [sum_prod_univ, prod_two h]
  have r : ∀ j ∈ (univ.erase j1).erase j2, ∑ x, φ j x = (m : ℝ) := by
    intro j hj; obtain ⟨h1, h2⟩ := mem_rest hj; simp [φ, h1, h2]
  rw [prod_congr rfl r, prod_const, card_rest h]
  simp [φ, Ne.symm h]

/-- Single marginal of a law with constant pair marginals. -/
lemma pair_single {k m : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) (P : (Fin k → Fin m) → ℝ) (c : ℝ)
    (hp : ∀ s t : Fin m, ∑ w ∈ univ.filter (fun w : Fin k → Fin m => w j1 = s ∧ w j2 = t), P w = c)
    (s : Fin m) :
    ∑ w ∈ univ.filter (fun w : Fin k → Fin m => w j1 = s), P w = (m : ℝ) * c := by
  rw [← Finset.sum_fiberwise (univ.filter (fun w : Fin k → Fin m => w j1 = s)) (fun w => w j2) P]
  have : ∀ t : Fin m, ∑ w ∈ (univ.filter (fun w : Fin k → Fin m => w j1 = s)).filter
      (fun w => w j2 = t), P w = c := by
    intro t; rw [filter_filter]; exact hp s t
  simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma pair_total {k m : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) (P : (Fin k → Fin m) → ℝ) (c : ℝ)
    (hp : ∀ s t : Fin m, ∑ w ∈ univ.filter (fun w : Fin k → Fin m => w j1 = s ∧ w j2 = t), P w = c) :
    ∑ w, P w = (m : ℝ) ^ 2 * c := by
  rw [← Finset.sum_fiberwise univ (fun w : Fin k → Fin m => w j1) P]
  simp only [pair_single h P c hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma two_indices {k : ℕ} (hk : 2 ≤ k) : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
  intro h; simp [Fin.ext_iff] at h

lemma other_index {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : ∃ j : Fin k, i ≠ j := by
  by_cases h : (i : ℕ) = 0
  · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff, h] at e⟩
  · exact ⟨⟨0, by omega⟩, fun e => h (by simp [Fin.ext_iff] at e; exact e)⟩

end NSWUGHard.AQ.Common_pf

namespace NSWUGHard.AQ.A1_pf
open NSWUGHard NSWUGHard.AQ.Common_pf

lemma etaPrime_pair (q : ℕ) (hprime : (q + 1).Prime) (ε : ℝ) (j1 j2 : Fin (q + 2)) (h : j1 ≠ j2)
    (s t : Fin (q + 1)) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin (q + 2) → Fin (q + 1) => w j1 = s ∧ w j2 = t),
      etaPrimeQ q ε w = 1 / ((q : ℝ) + 1) ^ 2 := by
  obtain ⟨_, hp, _⟩ := NSWUGHard.AQ.eta_facts q hprime
  unfold etaPrimeQ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp j1 j2 h s t, Finset.sum_const, nsmul_eq_mul,
    card_pair h s t]
  push_cast
  have hq : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  rw [pow_add]
  field_simp
  ring

lemma prodswap (q R : ℕ) (G : Fin R → (Fin (q + 2) → Fin (q + 1)) → ℝ) :
    ∑ t : Fin (q + 2) → Fin R → Fin (q + 1), ∏ r : Fin R, G r (fun s => t s r) =
      ∏ r : Fin R, ∑ w, G r w := by
  rw [← (Equiv.piComm (fun (_ : Fin (q + 2)) (_ : Fin R) => Fin (q + 1))).symm.sum_comp]
  have : ∀ W : Fin R → Fin (q + 2) → Fin (q + 1),
      (∏ r : Fin R, G r (fun s =>
        (Equiv.piComm (fun (_ : Fin (q + 2)) (_ : Fin R) => Fin (q + 1))).symm W s r))
        = ∏ r : Fin R, G r (W r) := fun W => rfl
  simp only [this]
  rw [Fintype.prod_sum]

lemma etaPrime_sum (q : ℕ) (hprime : (q + 1).Prime) (ε : ℝ) : ∑ w, etaPrimeQ q ε w = 1 := by
  have h01 := two_indices (by omega : 2 ≤ q + 2)
  rw [pair_total h01 (etaPrimeQ q ε) _ (etaPrime_pair q hprime ε _ _ h01)]
  push_cast
  have hq : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  field_simp

lemma pQ_sum (q R : ℕ) (hprime : (q + 1).Prime) (ε : ℝ) : ∑ x, pQ q R ε x = 1 := by
  unfold pQ
  rw [prodswap q R (fun _ w => etaPrimeQ q ε w)]
  simp [etaPrime_sum q hprime ε]

lemma bundle_small {N T K : Type} [Fintype T] [Fintype K] (v : N → T ⊕ K → ℝ)
    (X : Allocation N (T ⊕ K)) (u : N) (hK : ∀ k, X (Sum.inr k) ≠ some u) :
    bundleValue v X u = ∑ t, if X (Sum.inl t) = some u then v u (Sum.inl t) else 0 := by
  unfold bundleValue
  rw [Fintype.sum_sum_type, add_eq_left]
  exact Finset.sum_eq_zero fun k _ => if_neg (hK k)

/-- The total value received by agents without a large good. -/
lemma nprime_bound (q R : ℕ) (ε : ℝ) (hp0 : ∀ x, 0 ≤ pQ q R ε x)
    (X : Allocation (AgentQ q R) (GoodQ q R)) :
    ∑ u ∈ Finset.univ.filter (fun u => u ∉ largeRecipientsQ X),
        bundleValue (famQVal q R ε) X u ≤
      ∑ t, pQ q R ε t * (1 - ∏ j, fXQ X (t j)) := by
  have hK : ∀ u ∈ Finset.univ.filter (fun u => u ∉ largeRecipientsQ X),
      ∀ k, X (Sum.inr k) ≠ some u := by
    intro u hu k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    apply hu
    unfold largeRecipientsQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨k, hk⟩
  rw [Finset.sum_congr rfl (fun u hu => bundle_small _ X u (hK u hu)), Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  have hprod01 : 0 ≤ ∏ j, fXQ X (t j) ∧ ∏ j, fXQ X (t j) ≤ 1 := by
    constructor
    · exact Finset.prod_nonneg fun j _ => by unfold fXQ; split_ifs <;> norm_num
    · exact Finset.prod_le_one (fun j _ => by unfold fXQ; split_ifs <;> norm_num)
        (fun j _ => by unfold fXQ; split_ifs <;> norm_num)
  have hR0 : 0 ≤ pQ q R ε t * (1 - ∏ j, fXQ X (t j)) :=
    mul_nonneg (hp0 t) (by linarith [hprod01.2])
  rcases hX : X (Sum.inl t) with _ | u0
  · rw [Finset.sum_eq_zero (fun u _ => if_neg (by simp))]; exact hR0
  · by_cases hu0 : u0 ∈ Finset.univ.filter (fun u => u ∉ largeRecipientsQ X)
    · rw [Finset.sum_eq_single_of_mem u0 hu0]
      · rw [if_pos rfl]
        simp only [famQVal]
        split_ifs with hj
        · obtain ⟨j, hj⟩ := hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu0
          have : ∏ j, fXQ X (t j) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by unfold fXQ; rw [hj, if_neg hu0])
          rw [this]; simp
        · exact hR0
      · intro u _ hne
        rw [if_neg]
        simp only [Option.some.injEq]; exact fun h => hne h.symm
    · rw [Finset.sum_eq_zero]
      · exact hR0
      · intro u hu
        rw [if_neg]
        simp only [Option.some.injEq]; intro h; subst h; exact hu0 hu

end NSWUGHard.AQ.A1_pf

open NSWUGHard NSWUGHard.AQ.A1_pf NSWUGHard.AQ.Common_pf in
theorem solution (q : ℕ) (hq : 1 ≤ q) (hprime : (q + 1).Prime) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    (∀ R : ℕ, 0 < R → ∀ X : Allocation (AgentQ q R) (GoodQ q R),
        (largeRecipientsQ X).card = q * (q + 1) ^ (R - 1) →
        ∀ i : Fin R, (∀ x, fXQ X x = if 0 < x i then 1 else 0) →
        ∃ X' : Allocation (AgentQ q R) (GoodQ q R), fXQ X' = fXQ X ∧
          ∀ u, u ∉ largeRecipientsQ X →
            (1 - ε) / ((q : ℝ) + 1) ^ (R - 1) ≤ bundleValue (famQVal q R ε) X' u) ∧
    (∃ d : ℕ, 0 < d ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ R : ℕ, 0 < R → ∀ X : Allocation (AgentQ q R) (GoodQ q R),
        (largeRecipientsQ X).card = q * (q + 1) ^ (R - 1) →
        (∀ i : Fin R, degInfluence (q := q) (fXQ X) d i ≤ τ) →
        ∑ u ∈ Finset.univ.filter (fun u => u ∉ largeRecipientsQ X),
            bundleValue (famQVal q R ε) X u ≤ 1 - ((q : ℝ) / ((q : ℝ) + 1)) ^ (q + 2) + ε) := by
  refine ⟨fun R hR X _ i hX => NSWUGHard.AQ.completeness q hprime ε hε0 hε1 R hR X i hX, ?_⟩
  obtain ⟨hη0, _, _⟩ := NSWUGHard.AQ.eta_facts q hprime
  have hα : 0 < ε * (1 / ((q : ℝ) + 1) ^ (q + 2)) := by positivity
  have hμα : ∀ w, ε * (1 / ((q : ℝ) + 1) ^ (q + 2)) ≤ etaPrimeQ q ε w := by
    intro w; unfold etaPrimeQ
    have := hη0 w
    have : 0 ≤ (1 - ε) * etaQ q w := mul_nonneg (by linarith) this
    linarith
  obtain ⟨d, hd, τ, hτ, hM⟩ := NSWUGHard.AQ.mossel q (q + 2) (by omega) (etaPrimeQ q ε) _ hα hμα
    (etaPrime_pair q hprime ε) ε hε0
  refine ⟨d, hd, τ, hτ, fun R hR X hcard hinf => ?_⟩
  have hf01 : ∀ x, 0 ≤ fXQ X x ∧ fXQ X x ≤ 1 := by
    intro x; unfold fXQ; split_ifs <;> norm_num
  have hM' := hM R (fXQ X) hf01 hinf
  have hp0 : ∀ x, 0 ≤ pQ q R ε x := fun x =>
    Finset.prod_nonneg fun i _ => le_trans hα.le (hμα _)
  have hE : cubeExp (q := q) (fXQ X) = (q : ℝ) / ((q : ℝ) + 1) := by
    unfold cubeExp
    have hs : ∑ x, fXQ X x = ((largeRecipientsQ X).card : ℝ) := by
      unfold fXQ
      rw [Finset.sum_boole]
      congr 2
      ext x; simp
    rw [hs, hcard]
    simp only [Fintype.card_fun, Fintype.card_fin]
    push_cast
    obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    have : (0 : ℝ) < ((q : ℝ) + 1) ^ R' := by positivity
    field_simp
  rw [hE] at hM'
  have hbound := nprime_bound q R ε hp0 X
  have hsplit : ∑ t, pQ q R ε t * (1 - ∏ j, fXQ X (t j)) =
      1 - ∑ t, pQ q R ε t * ∏ j, fXQ X (t j) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, pQ_sum q R hprime ε]
  have hpq : ∀ t, pQ q R ε t = ∏ i : Fin R, etaPrimeQ q ε (fun j => t j i) := fun t => rfl
  simp only [hpq] at hsplit hbound
  linarith
