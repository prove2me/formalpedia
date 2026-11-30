-- Prove2me | solution 1 for WatsonPseudodeterminism.MASeparation.LB.prune
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:23:19.085552+00:00
-- url     : https://prove2.me/submissions/7f01ee52-0858-4d92-873c-2836f1e8ac22

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

namespace PruneAux

open WatsonPseudodeterminism.MASeparation WatsonPseudodeterminism.MASeparation.LB

noncomputable def H (N : ℕ) : ℝ := ((harmonic N : ℚ) : ℝ)

lemma H_succ (N : ℕ) : H (N + 1) = H N + 1 / ((N : ℝ) + 1) := by
  unfold H; rw [harmonic_succ]; push_cast; ring

lemma H_nonneg (N : ℕ) : 0 ≤ H N := by
  unfold H; unfold harmonic; push_cast
  exact Finset.sum_nonneg (fun i _ => by positivity)

lemma H_diff (a k : ℕ) : (k : ℝ) / ((a : ℝ) + k) ≤ H (a + k) - H a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by ring, H_succ]
    push_cast
    have h1 : (k : ℝ) / ((a : ℝ) + k + 1) ≤ (k : ℝ) / ((a : ℝ) + k) := by
      rcases Nat.eq_zero_or_pos (a + k) with h0 | h0
      · have : k = 0 := by omega
        subst this; simp
      · apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h0) (by linarith)
    have h2 : ((k : ℝ) + 1) / ((a : ℝ) + (k + 1)) =
        (k : ℝ) / ((a : ℝ) + k + 1) + 1 / ((a : ℝ) + k + 1) := by
      rw [← add_div]; ring_nf
    rw [h2]
    linarith

/-- generic pruning on one side -/
lemma prune_side {β : Type} {h m : ℕ} (F : Finset (Fin m)) (S0 : Finset β)
    (proj : β → BlockInput h m)
    (hS : ∀ T : Finset (Fin m), T ⊆ F → T.Nonempty → ∀ u : BlockInput h m,
      ((S0.filter (fun p => ∀ i ∈ T, proj p i = u i)).card : ℝ) ≤
        (2 : ℝ) ^ (-((0.8 : ℝ) * h * T.card)) * S0.card) :
    ∀ X : Finset (BlockInput h m), ∃ X' ⊆ X, BlockDense 0.6 X' F ∧
      ((S0.filter (fun p => proj p ∈ X)).card : ℝ) - (S0.filter (fun p => proj p ∈ X')).card ≤
        (2 : ℝ) ^ (-((0.2 : ℝ) * h)) * H X.card * S0.card := by
  intro X
  induction X using Finset.strongInduction with
  | H X ih =>
  by_cases hd : BlockDense 0.6 X F
  · refine ⟨X, subset_refl _, hd, ?_⟩
    simp only [sub_self]
    have := H_nonneg X.card
    positivity
  · unfold BlockDense at hd
    push Not at hd
    obtain ⟨T, hTF, hTne, u, hlt⟩ := hd
    set S := X.filter (fun x => ∀ i ∈ T, x i = u i) with hSdef
    set X1 := X.filter (fun x => ¬ ∀ i ∈ T, x i = u i) with hX1def
    have hSX : S.card + X1.card = X.card := Finset.card_filter_add_card_filter_not _
    have hXpos : 0 < X.card := by
      by_contra h0
      have : X.card = 0 := by omega
      have hS0 : S.card = 0 := by
        have := Finset.card_filter_le X (fun x => ∀ i ∈ T, x i = u i); omega
      rw [hS0, this] at hlt; simp at hlt
    have hSpos : 0 < S.card := by
      have : (0 : ℝ) < S.card := lt_of_le_of_lt (by positivity) hlt
      exact_mod_cast this
    have hX1lt : X1 ⊂ X := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro heq; have : X1.card = X.card := by rw [heq]
      omega
    obtain ⟨X', hX'sub, hX'd, hX'bd⟩ := ih X1 hX1lt
    refine ⟨X', hX'sub.trans (Finset.filter_subset _ _), hX'd, ?_⟩
    -- split mass of X
    have hsplit : ((S0.filter (fun p => proj p ∈ X)).card : ℝ) =
        (S0.filter (fun p => proj p ∈ S)).card + (S0.filter (fun p => proj p ∈ X1)).card := by
      have := Finset.card_filter_add_card_filter_not
        (s := S0.filter (fun p => proj p ∈ X)) (fun p => ∀ i ∈ T, proj p i = u i)
      have e1 : (S0.filter (fun p => proj p ∈ X)).filter (fun p => ∀ i ∈ T, proj p i = u i) =
          S0.filter (fun p => proj p ∈ S) := by
        ext p; simp [hSdef, Finset.mem_filter, and_assoc]
      have e2 : (S0.filter (fun p => proj p ∈ X)).filter (fun p => ¬ ∀ i ∈ T, proj p i = u i) =
          S0.filter (fun p => proj p ∈ X1) := by
        ext p; simp [hX1def, Finset.mem_filter, and_assoc]
      rw [e1, e2] at this; rw [← this]; push_cast; ring
    have hmassS : ((S0.filter (fun p => proj p ∈ S)).card : ℝ) ≤
        (2 : ℝ) ^ (-((0.8 : ℝ) * h * T.card)) * S0.card := by
      refine le_trans ?_ (hS T hTF hTne u)
      exact_mod_cast Finset.card_le_card (fun p hp => by
        simp only [Finset.mem_filter, hSdef] at hp ⊢; exact ⟨hp.1, hp.2.2⟩)
    -- key: 2^{-0.8 h t} ≤ 2^{-0.2h} * (S/X)
    have hT1 : (1 : ℝ) ≤ T.card := by exact_mod_cast hTne.card_pos
    have hkey : (2 : ℝ) ^ (-((0.8 : ℝ) * h * T.card)) ≤
        (2 : ℝ) ^ (-((0.2 : ℝ) * h)) * ((S.card : ℝ) / X.card) := by
      have e : -((0.8 : ℝ) * h * T.card) = -((0.2 : ℝ) * h * T.card) + -((0.6 : ℝ) * h * T.card) := by
        ring
      rw [e, Real.rpow_add (by norm_num)]
      have hXr : (0 : ℝ) < X.card := by exact_mod_cast hXpos
      apply mul_le_mul
      · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : (0 : ℝ) ≤ h := by positivity
        nlinarith
      · rw [le_div_iff₀ hXr]; exact hlt.le
      · positivity
      · positivity
    have hHd : (S.card : ℝ) / X.card ≤ H X.card - H X1.card := by
      have := H_diff X1.card S.card
      rw [show X1.card + S.card = X.card by omega] at this
      have e2 : ((X1.card : ℝ) + S.card) = X.card := by exact_mod_cast (by omega : X1.card + S.card = X.card)
      rwa [e2] at this
    have hS0n : (0 : ℝ) ≤ S0.card := by positivity
    have hc : (0 : ℝ) ≤ (2 : ℝ) ^ (-((0.2 : ℝ) * h)) := by positivity
    rw [hsplit]
    calc ((S0.filter (fun p => proj p ∈ S)).card : ℝ) + (S0.filter (fun p => proj p ∈ X1)).card
          - (S0.filter (fun p => proj p ∈ X')).card
        ≤ (2 : ℝ) ^ (-((0.2 : ℝ) * h)) * ((S.card : ℝ) / X.card) * S0.card
          + (2 : ℝ) ^ (-((0.2 : ℝ) * h)) * H X1.card * S0.card := by
          have := mul_le_mul_of_nonneg_right hkey hS0n
          linarith
      _ ≤ (2 : ℝ) ^ (-((0.2 : ℝ) * h)) * (H X.card - H X1.card) * S0.card
          + (2 : ℝ) ^ (-((0.2 : ℝ) * h)) * H X1.card * S0.card := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHd hc) hS0n
          linarith
      _ = (2 : ℝ) ^ (-((0.2 : ℝ) * h)) * H X.card * S0.card := by ring


lemma mem_slice_iff {h m : ℕ} (R : GadgetRectangle h m) (z : Fin m → Bool)
    (p : BlockInput h m × BlockInput h m) :
    p ∈ slice R z ↔ p.1 ∈ R.1 ∧ p.2 ∈ R.2 ∧ gadgetPower p.1 p.2 = z := by
  unfold slice rectPoints
  simp [Finset.mem_filter, Finset.mem_product, and_assoc]

lemma numeric (n m : ℕ) (hn : 2 ^ 10 ≤ n) (hm : m ≤ n) :
    (2 : ℝ) ^ (-((0.2 : ℝ) * (gadgetLength n : ℕ))) * (1 + (gadgetLength n : ℝ) * m) ≤
      (2 : ℝ) ^ (-21 : ℤ) := by
  set c := Nat.clog 2 n with hc
  have hnc : n ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) n
  have hc10 : 10 ≤ c := by
    by_contra h9
    have : 2 ^ c ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hcl : c < 2 ^ c := Nat.lt_two_pow_self
  have hmc : m ≤ 2 ^ c := le_trans hm hnc
  have hgl : gadgetLength n = 100 * c := rfl
  -- nat inequality
  have hnat : (1 + 100 * c * m) * 2 ^ 21 ≤ 2 ^ (20 * c) := by
    have h1 : 1 + 100 * c * m ≤ 2 ^ 7 * (2 ^ c * 2 ^ c) := by
      have : 100 * c * m ≤ 100 * (2 ^ c * 2 ^ c) := by
        have := Nat.mul_le_mul hcl.le hmc
        nlinarith
      have hp : 1 ≤ 2 ^ c * 2 ^ c := Nat.one_le_iff_ne_zero.mpr (by positivity)
      nlinarith
    have h2 : 2 ^ 7 * (2 ^ c * 2 ^ c) * 2 ^ 21 = 2 ^ (2 * c + 28) := by
      rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
    calc (1 + 100 * c * m) * 2 ^ 21 ≤ 2 ^ 7 * (2 ^ c * 2 ^ c) * 2 ^ 21 :=
          Nat.mul_le_mul_right _ h1
      _ = 2 ^ (2 * c + 28) := h2
      _ ≤ 2 ^ (20 * c) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hr : ((1 + 100 * c * m : ℕ) : ℝ) * 2 ^ 21 ≤ (2 : ℝ) ^ (20 * c) := by exact_mod_cast hnat
  rw [hgl]
  have e : -((0.2 : ℝ) * ((100 * c : ℕ) : ℝ)) = -((20 * c : ℕ) : ℝ) := by push_cast; ring
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hpos : (0 : ℝ) < 2 ^ (20 * c) := by positivity
  rw [zpow_neg, inv_mul_eq_div, div_le_iff₀ hpos]
  have : (1 + ((100 * c : ℕ) : ℝ) * m) = ((1 + 100 * c * m : ℕ) : ℝ) := by push_cast; ring
  rw [this]
  rw [show ((2 : ℝ) ^ (21 : ℤ))⁻¹ * (2 : ℝ) ^ (20 * c) = (2 : ℝ) ^ (20 * c) / 2 ^ 21 by
    rw [div_eq_inv_mul]; norm_num]
  rw [le_div_iff₀ (by positivity)]; exact hr

lemma H_card_le {h m : ℕ} (X : Finset (BlockInput h m)) : H X.card ≤ 1 + (h : ℝ) * m := by
  have h1 : H X.card ≤ 1 + Real.log X.card := harmonic_le_one_add_log _
  have hcard : X.card ≤ 2 ^ (h * m) := by
    have := Finset.card_le_univ X
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at this
    calc X.card ≤ (2 ^ h) ^ m := this
      _ = 2 ^ (h * m) := by rw [← pow_mul]
  have h2 : Real.log X.card ≤ (h : ℝ) * m := by
    rcases Nat.eq_zero_or_pos X.card with h0 | h0
    · rw [h0]; simp; positivity
    · calc Real.log X.card ≤ Real.log ((2 : ℝ) ^ (h * m)) :=
            Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hcard)
        _ = (h * m : ℕ) * Real.log 2 := by rw [Real.log_pow]
        _ ≤ (h * m : ℕ) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have := Real.log_two_lt_d9; linarith
        _ = (h : ℝ) * m := by push_cast; ring
  linarith

end PruneAux

open WatsonPseudodeterminism.MASeparation WatsonPseudodeterminism.MASeparation.LB PruneAux in
theorem solution (n m : ℕ) (hn : 2 ^ 10 ≤ n) (hm : m ≤ n)
    (Q : GadgetRectangle (gadgetLength n) m) (s : GadgetStructure (gadgetLength n) m)
    (z : Fin m → Bool) (hQ : SliceDense 0.8 Q s z) :
    ∃ A' B' : Finset (BlockInput (gadgetLength n) m), A' ⊆ Q.1 ∧ B' ⊆ Q.2 ∧
      BlockDense 0.6 A' (freeSet s) ∧ BlockDense 0.6 B' (freeSet s) ∧
      (1 - (2 : ℝ) ^ (-20 : ℤ)) * ((slice Q z).card : ℝ) ≤ ((slice (A', B') z).card : ℝ) := by
  set S0 := slice Q z with hS0
  obtain ⟨A', hA's, hA'd, hA'm⟩ := prune_side (freeSet s) S0 Prod.fst
    (fun T hT hTn u => (hQ T hT hTn u).1) Q.1
  obtain ⟨B', hB's, hB'd, hB'm⟩ := prune_side (freeSet s) S0 Prod.snd
    (fun T hT hTn u => (hQ T hT hTn u).2) Q.2
  refine ⟨A', B', hA's, hB's, hA'd, hB'd, ?_⟩
  have hall1 : S0.filter (fun p => p.1 ∈ Q.1) = S0 :=
    Finset.filter_true_of_mem (fun p hp => ((mem_slice_iff Q z p).1 hp).1)
  have hall2 : S0.filter (fun p => p.2 ∈ Q.2) = S0 :=
    Finset.filter_true_of_mem (fun p hp => ((mem_slice_iff Q z p).1 hp).2.1)
  rw [hall1] at hA'm; rw [hall2] at hB'm
  set FP := S0.filter (fun p => p.1 ∈ A')
  set FQ := S0.filter (fun p => p.2 ∈ B')
  have hinter : FP ∩ FQ ⊆ slice (A', B') z := by
    intro p hp
    simp only [FP, FQ, Finset.mem_inter, Finset.mem_filter] at hp
    have := (mem_slice_iff Q z p).1 hp.1.1
    exact (mem_slice_iff (A', B') z p).2 ⟨hp.1.2, hp.2.2, this.2.2⟩
  have hunion : FP ∪ FQ ⊆ S0 := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hie := Finset.card_union_add_card_inter FP FQ
  have c1 := Finset.card_le_card hinter
  have c2 := Finset.card_le_card hunion
  have hie' : (FP.card : ℝ) + FQ.card ≤ S0.card + (slice (A', B') z).card := by
    have : FP.card + FQ.card ≤ S0.card + (slice (A', B') z).card := by omega
    exact_mod_cast this
  have hnum := numeric n m hn hm
  have hHA := H_card_le Q.1
  have hHB := H_card_le Q.2
  have hc : (0 : ℝ) ≤ (2 : ℝ) ^ (-((0.2 : ℝ) * (gadgetLength n : ℕ))) := by positivity
  have hS0n : (0 : ℝ) ≤ S0.card := by positivity
  have bA : (2 : ℝ) ^ (-((0.2 : ℝ) * (gadgetLength n : ℕ))) * H Q.1.card * S0.card ≤
      (2 : ℝ) ^ (-21 : ℤ) * S0.card := by
    apply mul_le_mul_of_nonneg_right _ hS0n
    exact le_trans (mul_le_mul_of_nonneg_left hHA hc) hnum
  have bB : (2 : ℝ) ^ (-((0.2 : ℝ) * (gadgetLength n : ℕ))) * H Q.2.card * S0.card ≤
      (2 : ℝ) ^ (-21 : ℤ) * S0.card := by
    apply mul_le_mul_of_nonneg_right _ hS0n
    exact le_trans (mul_le_mul_of_nonneg_left hHB hc) hnum
  have e20 : (2 : ℝ) ^ (-20 : ℤ) = 2 * (2 : ℝ) ^ (-21 : ℤ) := by norm_num
  rw [e20]
  have k1 := hA'm.trans bA
  have k2 := hB'm.trans bB
  generalize (2 : ℝ) ^ (-21 : ℤ) = ε at k1 k2 ⊢
  generalize ((slice (A', B') z).card : ℝ) = sl at hie' ⊢
  generalize (S0.card : ℝ) = a at k1 k2 hie' ⊢
  generalize (FP.card : ℝ) = b at k1 hie'
  generalize (FQ.card : ℝ) = c at k2 hie'
  linarith
