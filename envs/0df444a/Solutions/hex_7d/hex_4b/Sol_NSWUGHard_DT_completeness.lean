-- Prove2me | solution 1 for NSWUGHard.DT.completeness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:04:12.194625+00:00
-- url     : https://prove2.me/submissions/a46b9739-1795-40e5-a0de-af1f97ff2565

import Mathlib
import Definitions.hex_77.hex_d7.Def_NSWUGHard_Eta
import Definitions.hex_f5.hex_24.Def_NSWUGHard_Balanced
import Definitions.hex_33.hex_eb.Def_NSWUGHard_Family1

noncomputable section
open Classical

namespace NSWUGHard.DTComp

open NSWUGHard

def P (w : Fin 4 → Fin 3) : Prop := w 2 = w 0 + w 1 ∧ w 3 = w 0 + 2 * w 1

instance : DecidablePred P := fun w => by unfold P; infer_instance

lemma sum_eta (s : Finset (Fin 4 → Fin 3)) :
    ∑ w ∈ s, eta w = ((s.filter P).card : ℝ) / 9 := by
  unfold eta
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [div_eq_mul_one_div]
  have : s.filter (fun w : Fin 4 → Fin 3 => w 2 = w 0 + w 1 ∧ w 3 = w 0 + 2 * w 1) = s.filter P := by
    ext w; simp [P]
  rw [this]; ring

lemma card_pair : ∀ (i₁ i₂ : Fin 4), i₁ ≠ i₂ → ∀ (j₁ j₂ : Fin 3),
    ((Finset.univ.filter (fun w : Fin 4 → Fin 3 => w i₁ = j₁ ∧ w i₂ = j₂)).filter P).card = 1 := by
  decide

lemma card_single : ∀ (i : Fin 4) (j : Fin 3),
    ((Finset.univ.filter (fun w : Fin 4 → Fin 3 => w i = j)).filter P).card = 3 := by
  decide

lemma card_univ : ((Finset.univ : Finset (Fin 4 → Fin 3)).filter P).card = 9 := by decide

lemma card_zero :
    ((Finset.univ.filter (fun w : Fin 4 → Fin 3 => ∃ t, w t = 0)).filter P).card = 9 := by decide



lemma card_pair_all : ∀ (i₁ i₂ : Fin 4), i₁ ≠ i₂ → ∀ (j₁ j₂ : Fin 3),
    (Finset.univ.filter (fun w : Fin 4 → Fin 3 => w i₁ = j₁ ∧ w i₂ = j₂)).card = 9 := by
  decide

lemma card_single_all : ∀ (i : Fin 4) (j : Fin 3),
    (Finset.univ.filter (fun w : Fin 4 → Fin 3 => w i = j)).card = 27 := by
  decide

lemma sum_etaPrime (ε : ℝ) (s : Finset (Fin 4 → Fin 3)) :
    ∑ w ∈ s, etaPrime ε w = (1 - ε) * (((s.filter P).card : ℝ) / 9) + ε * ((s.card : ℝ) / 81) := by
  unfold etaPrime mu4
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_eta]
  simp only [Finset.sum_const, nsmul_eq_mul]; ring

lemma eta_nonneg (w : Fin 4 → Fin 3) : 0 ≤ eta w := by unfold eta; split_ifs <;> norm_num



lemma etaPrime_nonneg (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (w : Fin 4 → Fin 3) : 0 ≤ etaPrime ε w := by
  unfold etaPrime mu4
  have := eta_nonneg w
  nlinarith

lemma prodswap (R : ℕ) (G : Fin R → (Fin 4 → Fin 3) → ℝ) :
    ∑ t : Fin 4 → Fin R → Fin 3, ∏ r : Fin R, G r (fun s => t s r) = ∏ r : Fin R, ∑ w, G r w := by
  rw [← (Equiv.piComm (fun (_ : Fin 4) (_ : Fin R) => Fin 3)).symm.sum_comp]
  have : ∀ W : Fin R → Fin 4 → Fin 3,
      (∏ r : Fin R, G r (fun s => (Equiv.piComm (fun (_ : Fin 4) (_ : Fin R) => Fin 3)).symm W s r))
        = ∏ r : Fin R, G r (W r) := fun W => rfl
  simp only [this]
  rw [Fintype.prod_sum]

/-- first zero position -/
def pos (w : Fin 4 → Fin 3) : Option (Fin 4) :=
  if w 0 = 0 then some 0 else if w 1 = 0 then some 1 else if w 2 = 0 then some 2
  else if w 3 = 0 then some 3 else none

lemma pos_spec : ∀ (w : Fin 4 → Fin 3) (c : Fin 4), pos w = some c → w c = 0 := by
  unfold pos; decide

lemma pos_isSome : ∀ w : Fin 4 → Fin 3, ((pos w).isSome = true ↔ ∃ t, w t = 0) := by
  unfold pos; decide

lemma sum_single (ε : ℝ) (c : Fin 4) (s : Fin 3) :
    ∑ w, etaPrime ε w * (if w c = s then 1 else 0) = 1 / 3 := by
  have : ∑ w, etaPrime ε w * (if w c = s then 1 else 0) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin 4 → Fin 3 => w c = s), etaPrime ε w := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  rw [this, sum_etaPrime, card_single, card_single_all]; norm_num; ring

lemma sum_zero_ge (ε : ℝ) (hε0 : 0 < ε) :
    1 - ε ≤ ∑ w, etaPrime ε w * (if (pos w).isSome then 1 else 0) := by
  have : ∑ w, etaPrime ε w * (if (pos w).isSome then 1 else 0) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin 4 → Fin 3 => ∃ t, w t = 0), etaPrime ε w := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : ∃ t, w t = 0
    · rw [if_pos ((pos_isSome w).2 h), if_pos h, mul_one]
    · rw [if_neg (fun h' => h ((pos_isSome w).1 h')), if_neg h, mul_zero]
  rw [this, sum_etaPrime, card_zero]
  have : (0:ℝ) ≤ ε * (((Finset.univ.filter (fun w : Fin 4 → Fin 3 => ∃ t, w t = 0)).card : ℝ) / 81) := by
    positivity
  norm_num; linarith

def realloc {R : ℕ} (i : Fin R) (X : Allocation (Agent1 R) (Good1 R)) : Allocation (Agent1 R) (Good1 R)
  | Sum.inl t => (pos (fun s => t s i)).map (fun c => t c)
  | Sum.inr k => X (Sum.inr k)

end NSWUGHard.DTComp

open NSWUGHard NSWUGHard.DTComp in
theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ R : ℕ, 0 < R → ∀ X : Allocation (Agent1 R) (Good1 R),
      (largeRecipients X).card = 2 * 3 ^ (R - 1) →
      ∀ i : Fin R, (∀ x, fX X x = if 0 < x i then 1 else 0) →
      ∃ X' : Allocation (Agent1 R) (Good1 R), fX X' = fX X ∧
        ∀ u, u ∉ largeRecipients X →
          (1 - ε) / (3 : ℝ) ^ (R - 1) ≤ bundleValue (fam1Val R ε) X' u := by
  intro R hR X _ i hdict
  have hLR : largeRecipients (realloc i X) = largeRecipients X := by
    unfold largeRecipients; rfl
  refine ⟨realloc i X, by unfold fX; rw [hLR], fun u hu => ?_⟩
  have hui : u i = 0 := by
    have h := hdict u
    unfold fX at h; rw [if_neg hu] at h
    by_contra hne
    have : 0 < u i := by
      rcases Fin.pos_iff_ne_zero.mpr hne with h'; exact h'
    rw [if_pos this] at h; norm_num at h
  -- lower bound bundle value by small goods
  have hb : ∑ t : Fin 4 → Agent1 R,
      (if realloc i X (Sum.inl t) = some u then fam1Val R ε u (Sum.inl t) else 0) ≤
      bundleValue (fam1Val R ε) (realloc i X) u := by
    unfold bundleValue; rw [Fintype.sum_sum_type]
    have : 0 ≤ ∑ k : Fin (2 * 3 ^ (R - 1)),
        (if realloc i X (Sum.inr k) = some u then fam1Val R ε u (Sum.inr k) else 0) := by
      refine Finset.sum_nonneg fun k _ => ?_
      split_ifs
      · simp only [fam1Val]; positivity
      · rfl
    convert (le_add_of_nonneg_right this) using 2
    · congr 1; funext t; by_cases h : realloc i X (Sum.inl t) = some u <;> simp [h]
    · congr 1; funext k; by_cases h : realloc i X (Sum.inr k) = some u <;> simp [h]
  refine le_trans ?_ hb
  -- rewrite the small-good sum
  have hpt : ∀ t : Fin 4 → Agent1 R,
      (if realloc i X (Sum.inl t) = some u then fam1Val R ε u (Sum.inl t) else 0) =
      ∑ c : Fin 4, ∏ r : Fin R, etaPrime ε (fun s => t s r) *
        ((if r = i then (if pos (fun s => t s r) = some c then (1:ℝ) else 0) else 1) *
          (if t c r = u r then 1 else 0)) := by
    intro t
    simp_rw [Finset.prod_mul_distrib]
    have hA : ∀ c : Fin 4, (∏ r : Fin R,
        (if r = i then (if pos (fun s => t s r) = some c then (1:ℝ) else 0) else 1)) =
        (if pos (fun s => t s i) = some c then 1 else 0) := by
      intro c; rw [Finset.prod_ite_eq']; simp
    have hB : ∀ c : Fin 4, (∏ r : Fin R, (if t c r = u r then (1:ℝ) else 0)) =
        if t c = u then 1 else 0 := by
      intro c; rw [Finset.prod_boole]; simp [funext_iff]
    simp only [hA, hB]
    have hp : (∏ r : Fin R, etaPrime ε (fun s => t s r)) = pEps R ε t := rfl
    rw [hp]
    show (if (pos (fun s => t s i)).map (fun c => t c) = some u then
      fam1Val R ε u (Sum.inl t) else 0) = _
    rcases hpos : pos (fun s => t s i) with _ | c0
    · simp
    · simp only [Option.map_some, Option.some.injEq]
      rw [Finset.sum_eq_single c0]
      · by_cases htc : t c0 = u
        · rw [if_pos htc, if_pos rfl, if_pos htc]; simp only [fam1Val]; rw [if_pos ⟨c0, htc⟩]; ring
        · rw [if_neg htc, if_neg htc]; ring
      · intro c _ hc; rw [if_neg (fun h => hc h.symm)]; ring
      · simp
  rw [Finset.sum_congr rfl fun t _ => hpt t, Finset.sum_comm]
  have hc : ∀ c : Fin 4, ∑ t : Fin 4 → Agent1 R, ∏ r : Fin R, etaPrime ε (fun s => t s r) *
        ((if r = i then (if pos (fun s => t s r) = some c then (1:ℝ) else 0) else 1) *
          (if t c r = u r then 1 else 0)) =
      (∑ w, etaPrime ε w * (if pos w = some c then 1 else 0)) * (1 / 3) ^ (R - 1) := by
    intro c
    rw [prodswap R (fun r w => etaPrime ε w *
        ((if r = i then (if pos w = some c then (1:ℝ) else 0) else 1) * (if w c = u r then 1 else 0)))]
    rw [Fintype.prod_eq_mul_prod_compl i]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      simp only [if_true, hui]
      by_cases hp : pos w = some c
      · rw [if_pos hp, if_pos (pos_spec w c hp)]; ring
      · rw [if_neg hp]; ring
    · rw [Finset.prod_congr rfl (g := fun _ => (1:ℝ) / 3)]
      · simp [Finset.card_compl]
      · intro r hr
        have hri : r ≠ i := by simpa using hr
        simp only [if_neg hri, one_mul]
        exact sum_single ε c (u r)
  simp only [hc]
  rw [← Finset.sum_mul]
  have hsum : ∑ c : Fin 4, ∑ w, etaPrime ε w * (if pos w = some c then (1:ℝ) else 0) =
      ∑ w, etaPrime ε w * (if (pos w).isSome then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rcases hw : pos w with _ | c0
    · simp
    · simp
  rw [hsum]
  have h1 := sum_zero_ge ε hε0
  have h3 : (0:ℝ) < (1/3) ^ (R - 1) := by positivity
  rw [div_eq_mul_one_div, one_div_pow, mul_comm (1 - ε)]
  rw [show ((1:ℝ) / 3 ^ (R - 1)) = (1/3) ^ (R - 1) by rw [one_div_pow]]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h1 h3.le
