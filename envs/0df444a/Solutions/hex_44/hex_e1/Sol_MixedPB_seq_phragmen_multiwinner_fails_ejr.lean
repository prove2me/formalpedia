-- Prove2me | solution 1 for MixedPB.seq_phragmen_multiwinner_fails_ejr
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:57:59.092086+00:00
-- url     : https://prove2.me/submissions/707beab9-5878-49fd-9ac0-84601484eea1

import Theorems.hex_7e.hex_98.Thm_MixedPB_seq_phragmen_adapted_eq_original_without_preselection
set_option autoImplicit false
open MixedPB Finset

namespace PhragEx7

/-! Brill–Freeman–Janson–Lackner, Example 7: `k = 12`, `n = 24`, candidates
`a, b, c₁, …, c₁₂` (indices `0, 1, 2, …, 13`). Voter groups:
`G₀` (2 voters) `{a,b,c₁}`, `G₁` (6) `{c₁,…,c₁₂}`, `G₂` (2) `{a,b,c₂}`,
`G₃` (5) `{c₂,…,c₁₂}`, `G₄` (9) `{c₃,…,c₁₂}`. Candidate classes: `0 = {a,b}`,
`1 = {c₁}`, `2 = {c₂}`, `3 = {c₃,…,c₁₂}`. -/

def grp (i : Fin 24) : Fin 5 :=
  if i.val < 2 then 0 else if i.val < 8 then 1 else if i.val < 10 then 2
  else if i.val < 15 then 3 else 4

def cls (p : Fin 14) : Fin 4 :=
  if p.val < 2 then 0 else if p.val = 2 then 1 else if p.val = 3 then 2 else 3

def memG (k : Fin 4) (g : Fin 5) : Bool :=
  (k.val = 0 && (g.val = 0 || g.val = 2)) || (k.val = 1 && (g.val = 0 || g.val = 1)) ||
  (k.val = 2 && (g.val = 1 || g.val = 2 || g.val = 3)) ||
  (k.val = 3 && (g.val = 1 || g.val = 3 || g.val = 4))

def appr (i : Fin 24) : Finset (Fin 14) := univ.filter fun p => memG (cls p) (grp i) = true

noncomputable def I0 : Instance 24 (Fin 14) where
  budget := 12
  approvals := appr
  cost := fun _ => 1
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun _ => one_pos
  support_nonempty := fun p => by
    have : ∀ p : Fin 14, ∃ i : Fin 24, memG (cls p) (grp i) = true := by decide
    obtain ⟨i, hi⟩ := this p
    exact ⟨i, by simp [appr, hi]⟩

lemma mem_supp (p : Fin 14) (i : Fin 24) :
    i ∈ supporters I0 p ↔ memG (cls p) (grp i) = true := by
  simp [supporters, I0, appr]

def sz (g : Fin 5) : ℕ := (univ.filter fun i : Fin 24 => grp i = g).card

lemma sz_val : sz 0 = 2 ∧ sz 1 = 6 ∧ sz 2 = 2 ∧ sz 3 = 5 ∧ sz 4 = 9 := by decide

noncomputable def E (k : Fin 4) (L : Fin 5 → ℝ) (t : ℝ) : ℝ :=
  ∑ g, (sz g : ℝ) * (if memG k g then t - L g else 0)

lemma earned (L : Fin 5 → ℝ) (p : Fin 14) (t : ℝ) :
    phragmenEarnedOrig I0 (fun i => L (grp i)) p t = E (cls p) L t := by
  unfold phragmenEarnedOrig E
  have h1 : ∑ i ∈ supporters I0 p, (t - L (grp i)) =
      ∑ i : Fin 24, (fun g => if memG (cls p) g then t - L g else 0) (grp i) := by
    rw [← sum_filter]
    congr 1
    ext i; simp [mem_supp]
  rw [h1, ← sum_fiberwise' univ grp (fun g => if memG (cls p) g = true then t - L g else 0)]
  congr 1; ext g
  rw [sum_const, nsmul_eq_mul]
  rfl

def upd (k : Fin 4) (L : Fin 5 → ℝ) (t : ℝ) : Fin 5 → ℝ := fun g => if memG k g then t else L g

lemma update (L : Fin 5 → ℝ) (p : Fin 14) (t : ℝ) :
    phragmenUpdateOrig I0 (fun i => L (grp i)) p t = fun i => upd (cls p) L t (grp i) := by
  funext i
  simp only [phragmenUpdateOrig, upd, mem_supp]

noncomputable def N (k : Fin 4) : ℝ := ∑ g, (sz g : ℝ) * (if memG k g then 1 else 0)
noncomputable def W (k : Fin 4) (L : Fin 5 → ℝ) : ℝ := ∑ g, (sz g : ℝ) * (if memG k g then L g else 0)
noncomputable def T (k : Fin 4) (L : Fin 5 → ℝ) : ℝ := (1 + W k L) / N k

lemma E_eq (k : Fin 4) (L : Fin 5 → ℝ) (t : ℝ) : E k L t = N k * t - W k L := by
  unfold E N W
  rw [sum_mul, ← sum_sub_distrib]
  congr 1; ext g
  split_ifs <;> ring

lemma N_val (k : Fin 4) : N k = if k.val = 0 then 4 else if k.val = 1 then 8
    else if k.val = 2 then 13 else 20 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := sz_val
  unfold N
  rw [Fin.sum_univ_five]
  fin_cases k <;> simp [memG, h0, h1, h2, h3, h4] <;> norm_num

lemma N_pos (k : Fin 4) : 0 < N k := by
  rw [N_val]; split_ifs <;> norm_num

lemma E_eq_one_iff (k : Fin 4) (L : Fin 5 → ℝ) (t : ℝ) : E k L t = 1 ↔ t = T k L := by
  rw [E_eq, T, eq_div_iff (N_pos k).ne']
  constructor <;> intro h <;> linarith

lemma E_lt_one_iff (k : Fin 4) (L : Fin 5 → ℝ) (s : ℝ) : E k L s < 1 ↔ s < T k L := by
  rw [E_eq, T, lt_div_iff₀ (N_pos k)]
  constructor <;> intro h <;> linarith


lemma W_val (k : Fin 4) (L : Fin 5 → ℝ) : W k L =
    if k.val = 0 then 2 * L 0 + 2 * L 2 else if k.val = 1 then 2 * L 0 + 6 * L 1
    else if k.val = 2 then 6 * L 1 + 2 * L 2 + 5 * L 3 else 6 * L 1 + 5 * L 3 + 9 * L 4 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := sz_val
  unfold W
  rw [Fin.sum_univ_five]
  fin_cases k <;> simp [memG, h0, h1, h2, h3, h4]

/-! ### The schedule. -/

def κs (m : ℕ) : Fin 4 := if m = 4 then 2 else if m = 7 then 1 else 3

noncomputable def Lm : ℕ → Fin 5 → ℝ
  | 0 => ![0, 0, 0, 0, 0]
  | 1 => ![0, 1/20, 0, 1/20, 1/20]
  | 2 => ![0, 1/10, 0, 1/10, 1/10]
  | 3 => ![0, 3/20, 0, 3/20, 3/20]
  | 4 => ![0, 1/5, 0, 1/5, 1/5]
  | 5 => ![0, 16/65, 16/65, 16/65, 1/5]
  | 6 => ![0, 179/650, 16/65, 179/650, 179/650]
  | 7 => ![0, 423/1300, 16/65, 423/1300, 423/1300]
  | 8 => ![1919/5200, 1919/5200, 16/65, 423/1300, 423/1300]
  | 9 => ![1919/5200, 20201/52000, 16/65, 20201/52000, 20201/52000]
  | 10 => ![1919/5200, 22801/52000, 16/65, 22801/52000, 22801/52000]
  | 11 => ![1919/5200, 25401/52000, 16/65, 25401/52000, 25401/52000]
  | _ => ![1919/5200, 28001/52000, 16/65, 28001/52000, 28001/52000]

lemma upd_eq (m : ℕ) (hm : m < 12) :
    upd (κs m) (Lm m) (T (κs m) (Lm m)) = Lm (m + 1) := by
  funext g
  interval_cases m <;> fin_cases g <;>
    simp [upd, κs, Lm, T, W_val, N_val, memG] <;> norm_num

lemma ineqs (m : ℕ) (hm : m < 12) :
    T (κs m) (Lm m) < T 0 (Lm m) ∧
    (m < 8 → κs m ≠ 1 → T (κs m) (Lm m) < T 1 (Lm m)) ∧
    (m < 5 → κs m ≠ 2 → T (κs m) (Lm m) < T 2 (Lm m)) ∧
    (κs m ≠ 3 → T (κs m) (Lm m) < T 3 (Lm m)) := by
  interval_cases m <;> simp [κs, Lm, T, W_val, N_val] <;> norm_num


/-! ### Invariant and the forced run. -/

def hi : Finset (Fin 14) := univ.filter fun p => 2 ≤ p.val

def Inv (m : ℕ) (S : Finset (Fin 14)) : Prop :=
  S ⊆ hi ∧ S.card = m ∧ ((2 : Fin 14) ∈ S ↔ 8 ≤ m) ∧ ((3 : Fin 14) ∈ S ↔ 5 ≤ m)

lemma cls0 (p : Fin 14) : cls p = 0 ↔ p.val < 2 := by revert p; decide
lemma cls1 (p : Fin 14) : cls p = 1 ↔ p = 2 := by revert p; decide
lemma cls2 (p : Fin 14) : cls p = 2 ↔ p = 3 := by revert p; decide
lemma card_hi : hi.card = 12 := by decide
lemma card_C : (univ.filter fun p : Fin 14 => cls p = 3).card = 10 := by decide

lemma costS (S : Finset (Fin 14)) : costSet I0 S = S.card := by
  unfold costSet; simp [I0]

lemma hB : I0.budget = 12 := rfl
lemma hc (p : Fin 14) : I0.cost p = 1 := rfl

lemma aff_of {S : Finset (Fin 14)} {q : Fin 14} (hq : q ∉ S) (hS : S.card < 12) :
    AffordableAt I0 I0.budget S q := by
  refine ⟨hq, ?_⟩
  rw [costS, hB, hc]
  have : ((S.card : ℕ) : ℝ) + 1 ≤ 12 := by exact_mod_cast hS
  exact this

lemma card_lt_of_aff {S : Finset (Fin 14)} {q : Fin 14} (h : AffordableAt I0 I0.budget S q) :
    S.card < 12 := by
  have := h.2
  rw [costS, hB, hc] at this
  have h2 : ((S.card : ℕ) : ℝ) < 12 := by linarith
  exact_mod_cast h2

lemma pstar_exists (m : ℕ) (hm : m < 12) (S : Finset (Fin 14)) (hI : Inv m S) :
    ∃ p, p ∉ S ∧ cls p = κs m := by
  obtain ⟨hsub, hcard, h2, h3⟩ := hI
  by_cases m4 : m = 4
  · subst m4; exact ⟨3, fun h => by have := h3.mp h; omega, by decide⟩
  by_cases m7 : m = 7
  · subst m7; exact ⟨2, fun h => by have := h2.mp h; omega, by decide⟩
  have hk : κs m = 3 := by simp [κs, m4, m7]
  rw [hk]
  by_contra hcon
  push Not at hcon
  have hC : (univ.filter fun p : Fin 14 => cls p = 3) ⊆ S := by
    intro p hp
    rw [mem_filter] at hp
    by_contra hpS
    exact hcon p hpS hp.2
  have := card_le_card hC
  rw [card_C] at this
  have hc2 : (2 : Fin 14) ∈ S := h2.mpr (by omega)
  have hc3 : (3 : Fin 14) ∈ S := h3.mpr (by omega)
  have hbig : insert (2 : Fin 14) (insert 3 (univ.filter fun p : Fin 14 => cls p = 3)) ⊆ S := by
    intro p hp
    rw [mem_insert, mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · exact hc2
    · exact hc3
    · exact hC hp
  have h12 := card_le_card hbig
  have : (insert (2 : Fin 14) (insert 3 (univ.filter fun p : Fin 14 => cls p = 3))).card = 12 := by
    decide
  omega

lemma next_inv (m : ℕ) (hm : m < 12) (S : Finset (Fin 14)) (hI : Inv m S) (p : Fin 14)
    (hp : p ∉ S) (hcls : cls p = κs m) : Inv (m + 1) (insert p S) := by
  obtain ⟨hsub, hcard, h2, h3⟩ := hI
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_insert] at hx
    rcases hx with rfl | hx
    · have : ¬ cls x = 0 := by rw [hcls]; unfold κs; split_ifs <;> decide
      rw [cls0] at this
      simp [hi]; omega
    · exact hsub hx
  · rw [card_insert_of_notMem hp, hcard]
  · rw [mem_insert]
    by_cases m7 : m = 7
    · subst m7
      have : p = 2 := (cls1 p).mp (by rw [hcls]; decide)
      simp [this]
    · have hne : (2 : Fin 14) ≠ p := by
        intro h
        have := (cls1 p).mpr h.symm
        rw [hcls] at this
        unfold κs at this; split_ifs at this <;> simp_all
      constructor
      · rintro (h | h)
        · exact absurd h hne
        · have := h2.mp h; omega
      · intro h; right; exact h2.mpr (by omega)
  · rw [mem_insert]
    by_cases m4 : m = 4
    · subst m4
      have : p = 3 := (cls2 p).mp (by rw [hcls]; decide)
      simp [this]
    · have hne : (3 : Fin 14) ≠ p := by
        intro h
        have := (cls2 p).mpr h.symm
        rw [hcls] at this
        unfold κs at this; split_ifs at this <;> simp_all
      constructor
      · rintro (h | h)
        · exact absurd h hne
        · have := h3.mp h; omega
      · intro h; right; exact h3.mpr (by omega)

/-- For `q ∉ S` the minimum time of the scheduled class is at most that of `q`'s class,
strictly if the classes differ. -/
lemma T_le (m : ℕ) (hm : m < 12) (S : Finset (Fin 14)) (hI : Inv m S) (q : Fin 14)
    (hq : q ∉ S) (hne : cls q ≠ κs m) : T (κs m) (Lm m) < T (cls q) (Lm m) := by
  obtain ⟨i0, i1, i2, i3⟩ := ineqs m hm
  obtain ⟨_, _, h2, h3⟩ := hI
  have hcases : cls q = 0 ∨ cls q = 1 ∨ cls q = 2 ∨ cls q = 3 := by
    have : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by decide
    exact this _
  rcases hcases with h | h | h | h <;> rw [h] at hne ⊢
  · exact i0
  · have : q = 2 := (cls1 q).mp h
    subst this
    exact i1 (by by_contra hc; exact hq (h2.mpr (by omega))) (Ne.symm hne)
  · have : q = 3 := (cls2 q).mp h
    subst this
    exact i2 (by by_contra hc; exact hq (h3.mpr (by omega))) (Ne.symm hne)
  · exact i3 (Ne.symm hne)

lemma run_ends : ∀ d m (S : Finset (Fin 14)) (ℓf : Fin 24 → ℝ) (Tf : Finset (Fin 14)),
    12 - m = d → m ≤ 12 → Inv m S →
    SeqPhragmenOrigRun I0 I0.budget (fun i => Lm m (grp i)) S ℓf Tf → Tf = hi := by
  intro d
  induction d with
  | zero =>
    intro m S ℓf Tf hd hm hI h
    have hm12 : m = 12 := by omega
    subst hm12
    have hS : S = hi := eq_of_subset_of_card_le hI.1 (by rw [card_hi, hI.2.1])
    subst hS
    cases h with
    | stop _ _ _ => rfl
    | step _ _ _ _ p t haff _ _ _ =>
      exfalso; have := card_lt_of_aff haff; rw [card_hi] at this; omega
  | succ d ih =>
    intro m S ℓf Tf hd hm hI h
    have hm12 : m < 12 := by omega
    obtain ⟨ps, hps, hpcls⟩ := pstar_exists m hm12 S hI
    have hSc : S.card < 12 := by rw [hI.2.1]; exact hm12
    cases h with
    | stop _ _ hstop =>
      exfalso
      rcases hstop with hex | hnone
      · have := hex ps hps
        rw [costS, hB, hc, hI.2.1] at this
        have h2 : ((m + 1 : ℕ) : ℝ) ≤ 12 := by exact_mod_cast hm12
        push_cast at h2
        linarith
      · have := hnone ps (aff_of hps hSc)
        obtain ⟨i, hi'⟩ := I0.support_nonempty ps
        have hi2 : i ∈ supporters I0 ps := hi'
        rw [this] at hi2; simp at hi2
    | step _ _ _ _ p t haff ht hmin hrest =>
      have ht' : E (cls p) (Lm m) t = 1 := by rw [← earned, ht, hc]
      rw [E_eq_one_iff] at ht'
      -- `t` is at most the scheduled minimum time
      have hle : t ≤ T (κs m) (Lm m) := by
        by_contra hlt
        push Not at hlt
        have := hmin ps (aff_of hps hSc) _ hlt
        rw [earned, hc, hpcls, E_lt_one_iff] at this
        exact lt_irrefl _ this
      have hpc : cls p = κs m := by
        by_contra hne
        have := T_le m hm12 S hI p haff.1 hne
        linarith
      subst ht'
      rw [update, hpc, upd_eq m hm12] at hrest
      exact ih (m + 1) (insert p S) ℓf Tf (by omega) (by omega)
        (next_inv m hm12 S hI p haff.1 hpc) hrest

lemma run_exists : ∀ d m (S : Finset (Fin 14)), 12 - m = d → m ≤ 12 → Inv m S →
    SeqPhragmenOrigRun I0 I0.budget (fun i => Lm m (grp i)) S (fun i => Lm 12 (grp i)) hi := by
  intro d
  induction d with
  | zero =>
    intro m S hd hm hI
    have hm12 : m = 12 := by omega
    subst hm12
    have hS : S = hi := eq_of_subset_of_card_le hI.1 (by rw [card_hi, hI.2.1])
    subst hS
    refine SeqPhragmenOrigRun.stop _ _ (Or.inl (fun q _ => ?_))
    rw [costS, hB, hc, card_hi]; norm_num
  | succ d ih =>
    intro m S hd hm hI
    have hm12 : m < 12 := by omega
    obtain ⟨ps, hps, hpcls⟩ := pstar_exists m hm12 S hI
    have hSc : S.card < 12 := by rw [hI.2.1]; exact hm12
    refine SeqPhragmenOrigRun.step _ _ _ _ ps (T (κs m) (Lm m)) (aff_of hps hSc) ?_ ?_ ?_
    · rw [earned, hc, hpcls, E_eq_one_iff]
    · intro q hq s hs
      rw [earned, hc, E_lt_one_iff]
      by_cases hne : cls q = κs m
      · rw [hne]; exact hs
      · exact hs.trans (T_le m hm12 S hI q hq.1 hne)
    · rw [update, hpcls, upd_eq m hm12]
      exact ih (m + 1) (insert ps S) (by omega) (by omega) (next_inv m hm12 S hI ps hps hpcls)


lemma appr_eq : I0.approvals = appr := rfl

lemma loads0 : (fun _ : Fin 24 => (0 : ℝ)) = fun i => Lm 0 (grp i) := by
  funext i
  show (0 : ℝ) = ![0, 0, 0, 0, 0] (grp i)
  fin_cases i <;> rfl

lemma inv0 : Inv 0 ∅ := ⟨empty_subset _, rfl, by simp, by simp⟩

def Nstar : Finset (Fin 24) := univ.filter fun i => grp i = 0 ∨ grp i = 2

lemma common_big : 2 ≤ (commonApproved I0 Nstar).card := by
  have : ({0, 1} : Finset (Fin 14)) ⊆ commonApproved I0 Nstar := by
    unfold commonApproved
    rw [appr_eq]
    decide
  exact (card_le_card this).trans' (by decide)

lemma members_small : ∀ i ∈ Nstar, (I0.approvals i ∩ hi).card < 2 := by
  rw [appr_eq]; decide

end PhragEx7

open PhragEx7 in
theorem solution :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∀ p, I.cost p = 1) ∧ I.budget = 12 ∧
      (∃ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q) ∧
      ∀ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q →
        ∃ (N' : Finset (Fin n)) (ℓ : ℕ), 1 ≤ ℓ ∧ (ℓ : ℝ) * n ≤ N'.card * I.budget ∧
          ℓ ≤ (commonApproved I N').card ∧ ∀ i ∈ N', (I.approvals i ∩ Q).card < ℓ := by
  refine ⟨24, 14, I0, hc, hB, ⟨hi, fun i => Lm 12 (grp i), ?_⟩, ?_⟩
  · rw [seq_phragmen_adapted_eq_original_without_preselection, loads0]
    exact run_exists 12 0 ∅ rfl (by norm_num) inv0
  · rintro Q ⟨ℓf, hQ⟩
    rw [seq_phragmen_adapted_eq_original_without_preselection, loads0] at hQ
    have hQhi := run_ends 12 0 ∅ ℓf Q rfl (by norm_num) inv0 hQ
    subst hQhi
    refine ⟨Nstar, 2, by norm_num, ?_, common_big, members_small⟩
    have : Nstar.card = 4 := by decide
    rw [this, hB]; norm_num
