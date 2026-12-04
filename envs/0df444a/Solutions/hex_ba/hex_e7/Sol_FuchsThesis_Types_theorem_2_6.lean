-- Prove2me | solution 1 for FuchsThesis.Types.theorem_2_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T16:19:39.390154+00:00
-- url     : https://prove2.me/submissions/8e6bcacd-d885-4851-a71d-a59ee139d16d

import Mathlib
import Definitions.hex_ba.hex_06.Def_ModernOnlineLearning_Portfolio_Types
import Definitions.hex_43.hex_28.Def_GraphAlignment_Impossible_InfoMeasures
import Definitions.hex_53.hex_35.Def_FuchsThesis_Types_probEvent


open ModernOnlineLearning.Portfolio GraphAlignment.Impossible FuchsThesis.Types HolevoCQ Finset

noncomputable section

/-- Number of occurrences of `b` in `s`. -/
def ft26cnt {B n : ℕ} (s : Fin n → Fin B) (b : Fin B) : ℕ :=
  (univ.filter (fun t : Fin n => s t = b)).card

lemma ft26_sum_cnt {B n : ℕ} (s : Fin n → Fin B) : ∑ b, ft26cnt s b = n := by
  unfold ft26cnt
  rw [← card_eq_sum_card_fiberwise (fun t _ => mem_univ (s t))]
  simp

lemma ft26_wordProb {B n : ℕ} (p : Fin B → ℝ) (s : Fin n → Fin B) :
    wordProb p n s = ∏ b, p b ^ ft26cnt s b := by
  unfold wordProb ft26cnt
  rw [← prod_fiberwise univ s (fun t => p (s t))]
  refine prod_congr rfl fun b _ => ?_
  rw [prod_congr rfl (g := fun _ => p b) (fun t ht => by rw [(mem_filter.1 ht).2]), prod_const]

lemma ft26_seq_eq {B n : ℕ} (hn : 1 ≤ n) (s s' : Fin n → Fin B) :
    sequenceType s = sequenceType s' ↔ ft26cnt s = ft26cnt s' := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  constructor
  · intro h; funext b
    have := congrFun h b
    unfold sequenceType at this
    exact_mod_cast (div_left_inj' hn').1 this
  · intro h; funext b; unfold sequenceType
    have := congrFun h b; unfold ft26cnt at this; rw [this]

lemma ft26_seq_apply {B n : ℕ} (s : Fin n → Fin B) (b : Fin B) :
    sequenceType s b = (ft26cnt s b : ℝ) / n := rfl

lemma ft26_cnt_perm {B n : ℕ} (s : Fin n → Fin B) (g : Equiv.Perm (Fin n)) :
    ft26cnt (s ∘ g) = ft26cnt s := by
  funext b; unfold ft26cnt
  exact card_nbij' g g.symm (fun x hx => by simp_all) (fun x hx => by simp_all)
    (fun x _ => by simp) (fun x _ => by simp)

lemma ft26_orbit {B n : ℕ} (s t : Fin n → Fin B) (h : ft26cnt t = ft26cnt s) :
    ∃ g : Equiv.Perm (Fin n), s ∘ g = t := by
  have e : ∀ b, {a // t a = b} ≃ {a // s a = b} := fun b =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact congrFun h b)
  refine ⟨Equiv.ofFiberEquiv e, funext fun a => ?_⟩
  exact Equiv.ofFiberEquiv_map e a

lemma ft26_card {B n : ℕ} (s0 : Fin n → Fin B) :
    (univ.filter (fun s : Fin n → Fin B => ft26cnt s = ft26cnt s0)).card *
      ∏ b, (ft26cnt s0 b).factorial = n.factorial := by
  classical
  have hstab : (univ.filter (fun g : Equiv.Perm (Fin n) => s0 ∘ g = s0)).card =
      ∏ b, (ft26cnt s0 b).factorial := by
    rw [← Fintype.card_subtype, DomMulAct.stabilizer_card]
    refine prod_congr rfl fun b _ => ?_
    rw [Fintype.card_subtype]; rfl
  have htot : n.factorial = (univ : Finset (Equiv.Perm (Fin n))).card := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [htot, card_eq_sum_card_fiberwise (s := univ) (f := fun g : Equiv.Perm (Fin n) => s0 ∘ g)
    (t := univ.filter (fun s : Fin n → Fin B => ft26cnt s = ft26cnt s0))
    (fun g _ => by simp [ft26_cnt_perm])]
  rw [← hstab, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨h, rfl⟩ := ft26_orbit s0 t (mem_filter.1 ht).2
  refine card_nbij' (fun g => g * h) (fun g => g * h⁻¹) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hg ⊢
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hg]
  · intro g hg
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hg ⊢
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hg, Function.comp_assoc]
    simp
  · intro g _; simp
  · intro g _; simp

lemma ft26_key (c k : ℕ) : c.factorial * c ^ k ≤ k.factorial * c ^ c := by
  rcases le_total k c with hkc | hck
  · have h1 := Nat.factorial_mul_descFactorial hkc
    have h2 : c.descFactorial (c - k) ≤ c ^ (c - k) := Nat.descFactorial_le_pow c (c - k)
    calc c.factorial * c ^ k = (c - (c - k)).factorial * c.descFactorial (c - k) * c ^ k := by
          rw [Nat.factorial_mul_descFactorial (Nat.sub_le c k)]
      _ ≤ k.factorial * c ^ (c - k) * c ^ k := by
          rw [Nat.sub_sub_self hkc]; gcongr
      _ = k.factorial * c ^ c := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkc]
  · have h := Nat.factorial_mul_pow_sub_le_factorial hck
    calc c.factorial * c ^ k = c.factorial * c ^ (k - c) * c ^ c := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hck]
      _ ≤ k.factorial * c ^ c := by gcongr

lemma ft26_prob {B n : ℕ} (hn : 1 ≤ n) (r : Fin B → ℝ) (s0 : Fin n → Fin B) :
    probEvent r (typeClass (T := n) (sequenceType s0)) =
      ((univ.filter (fun s : Fin n → Fin B => ft26cnt s = ft26cnt s0)).card : ℝ) *
        ∏ b, r b ^ ft26cnt s0 b := by
  have hT : typeClass (T := n) (sequenceType s0) =
      univ.filter (fun s : Fin n → Fin B => ft26cnt s = ft26cnt s0) := by
    ext s; simp [typeClass, ft26_seq_eq hn]
  unfold probEvent
  rw [hT, sum_congr rfl (g := fun _ => ∏ b, r b ^ ft26cnt s0 b), sum_const, nsmul_eq_mul]
  intro s hs
  rw [ft26_wordProb, (mem_filter.1 hs).2]

lemma ft26_cmp {B n : ℕ} (hn : 1 ≤ n) (s1 s : Fin n → Fin B) :
    probEvent (sequenceType s1) (typeClass (T := n) (sequenceType s)) ≤
      probEvent (sequenceType s1) (typeClass (T := n) (sequenceType s1)) := by
  rw [ft26_prob hn, ft26_prob hn]
  set A := (univ.filter (fun t : Fin n → Fin B => ft26cnt t = ft26cnt s)).card
  set C := (univ.filter (fun t : Fin n → Fin B => ft26cnt t = ft26cnt s1)).card
  set c := ft26cnt s1
  set k := ft26cnt s
  have hnat : A * ∏ b, c b ^ k b ≤ C * ∏ b, c b ^ c b := by
    have hA := ft26_card s
    have hC := ft26_card s1
    have hpos : 0 < (∏ b, (k b).factorial) * ∏ b, (c b).factorial :=
      Nat.mul_pos (prod_pos fun b _ => Nat.factorial_pos _) (prod_pos fun b _ => Nat.factorial_pos _)
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc A * (∏ b, c b ^ k b) * ((∏ b, (k b).factorial) * ∏ b, (c b).factorial)
        = (A * ∏ b, (k b).factorial) * ∏ b, ((c b).factorial * c b ^ k b) := by
          rw [prod_mul_distrib]; ring
      _ = n.factorial * ∏ b, ((c b).factorial * c b ^ k b) := by rw [hA]
      _ ≤ n.factorial * ∏ b, ((k b).factorial * c b ^ c b) :=
          Nat.mul_le_mul_left _ (prod_le_prod' fun b _ => ft26_key _ _)
      _ = (C * ∏ b, (c b).factorial) * ∏ b, ((k b).factorial * c b ^ c b) := by rw [hC]
      _ = C * (∏ b, c b ^ c b) * ((∏ b, (k b).factorial) * ∏ b, (c b).factorial) := by
          rw [prod_mul_distrib]; ring
  have hsplit : ∀ m : Fin B → ℕ, ∑ b, m b = n →
      ∏ b, (sequenceType s1 b) ^ m b = (∏ b, ((c b : ℕ) : ℝ) ^ m b) / (n : ℝ) ^ n := by
    intro m hm
    simp_rw [ft26_seq_apply, div_pow]
    rw [prod_div_distrib, prod_pow_eq_pow_sum, hm]
  rw [hsplit k (ft26_sum_cnt s), hsplit c (ft26_sum_cnt s1), mul_div_assoc', mul_div_assoc',
    div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast hnat

lemma ft26_sum_all {B n : ℕ} (p : Fin B → ℝ) (hp : ∑ b, p b = 1) :
    ∑ s : Fin n → Fin B, wordProb p n s = 1 := by
  unfold wordProb
  rw [← Fintype.prod_sum (fun (_ : Fin n) b => p b)]
  simp [hp]

theorem solution {B n : ℕ} (hn : 1 ≤ n) (p0 : Fin B → ℝ) (hp0 : p0 ∈ stdSimplex ℝ (Fin B))
    (p1 : Fin B → ℝ) (hp1 : p1 ∈ possibleTypes B n) :
    ((∀ b, 0 < p1 b → 0 < p0 b) →
      ((n : ℝ) + 1) ^ (-(B : ℤ)) * Real.exp (-(n : ℝ) * kl p1 p0) ≤
          probEvent p0 (typeClass (T := n) p1) ∧
        probEvent p0 (typeClass (T := n) p1) ≤ Real.exp (-(n : ℝ) * kl p1 p0)) ∧
    ((∃ b, 0 < p1 b ∧ p0 b = 0) → probEvent p0 (typeClass (T := n) p1) = 0) := by
  obtain ⟨s1, rfl⟩ := hp1
  set c := ft26cnt s1 with hc
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp1nn : ∀ b, 0 ≤ sequenceType s1 b := fun b => by rw [ft26_seq_apply]; positivity
  have hp1sum : ∑ b, sequenceType s1 b = 1 := by
    simp_rw [ft26_seq_apply]
    rw [← sum_div, ← Nat.cast_sum, ft26_sum_cnt, div_self hnR.ne']
  set P1 := probEvent (sequenceType s1) (typeClass (T := n) (sequenceType s1))
  have hP1le : P1 ≤ 1 := by
    rw [← ft26_sum_all (n := n) _ hp1sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun s _ _ => prod_nonneg fun t _ => hp1nn _)
  have hP1nn : 0 ≤ P1 := sum_nonneg fun s _ => prod_nonneg fun t _ => hp1nn _
  have hP1ge : ((n : ℝ) + 1) ^ (-(B : ℤ)) ≤ P1 := by
    have hfib : ∑ q ∈ univ.image (sequenceType (d := B) (T := n)),
        probEvent (sequenceType s1) (typeClass (T := n) q) =
          ∑ s : Fin n → Fin B, wordProb (sequenceType s1) n s :=
      sum_fiberwise_of_maps_to (fun x _ => mem_image_of_mem _ (mem_univ x))
        (wordProb (sequenceType s1) n)
    have hle : ∑ q ∈ univ.image (sequenceType (d := B) (T := n)),
        probEvent (sequenceType s1) (typeClass (T := n) q) ≤
          (univ.image (sequenceType (d := B) (T := n))).card * P1 := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨s, -, rfl⟩ := mem_image.1 hq
      exact ft26_cmp hn s1 s
    have hcard : (univ.image (sequenceType (d := B) (T := n))).card ≤ (n + 1) ^ B := by
      have hsub : univ.image (sequenceType (d := B) (T := n)) ⊆
          (univ : Finset (Fin B → Fin (n + 1))).image
            (fun v b => ((v b : ℕ) : ℝ) / n) := by
        intro q hq
        obtain ⟨s, -, rfl⟩ := mem_image.1 hq
        refine mem_image.2 ⟨fun b => ⟨ft26cnt s b, Nat.lt_succ_of_le ?_⟩, mem_univ _, rfl⟩
        calc ft26cnt s b ≤ (univ : Finset (Fin n)).card := card_filter_le _ _
          _ = n := by simp
      calc _ ≤ _ := card_le_card hsub
        _ ≤ _ := card_image_le
        _ = (n + 1) ^ B := by simp
    rw [ft26_sum_all _ hp1sum] at hfib
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ B * P1 := by
      calc (1 : ℝ) ≤ _ := hfib.symm.le.trans hle
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hP1nn
    rw [zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have hP1eq : P1 = (univ.filter (fun s : Fin n → Fin B => ft26cnt s = c)).card *
      ∏ b, (sequenceType s1 b) ^ c b := ft26_prob hn _ s1
  have hP0eq := ft26_prob hn p0 s1
  rw [← hc] at hP0eq
  refine ⟨fun hsupp => ?_, fun ⟨b, hb1, hb0⟩ => ?_⟩
  · set E := Real.exp (-(n : ℝ) * kl (sequenceType s1) p0)
    have hE : E * ∏ b, (sequenceType s1 b) ^ c b = ∏ b, p0 b ^ c b := by
      have : -(n : ℝ) * kl (sequenceType s1) p0 =
          ∑ b, -(c b : ℝ) * Real.log (sequenceType s1 b / p0 b) := by
        unfold kl; rw [mul_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [ft26_seq_apply]; field_simp; simp only [hc]; ring
      simp only [E]
      rw [this, Real.exp_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun b _ => ?_
      by_cases hcb : c b = 0
      · simp [hcb]
      have hq1 : 0 < sequenceType s1 b := by
        rw [ft26_seq_apply]; exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hcb) hnR
      have hq0 := hsupp b hq1
      rw [show -(c b : ℝ) * Real.log (sequenceType s1 b / p0 b) =
          (c b : ℕ) * Real.log (p0 b / sequenceType s1 b) by
            rw [← inv_div, Real.log_inv]; ring,
        Real.exp_nat_mul, Real.exp_log (div_pos hq0 hq1), div_pow,
        div_mul_cancel₀ _ (pow_ne_zero _ hq1.ne')]
    have hEnn : 0 ≤ E := (Real.exp_pos _).le
    have hP : probEvent p0 (typeClass (T := n) (sequenceType s1)) = P1 * E := by
      rw [hP0eq, hP1eq, ← hE]; ring
    rw [hP]
    exact ⟨mul_le_mul_of_nonneg_right hP1ge hEnn, mul_le_of_le_one_left hEnn hP1le⟩
  · have hcb : c b ≠ 0 := by
      intro h
      have hb1' : 0 < sequenceType s1 b := hb1
      rw [ft26_seq_apply, ← hc, h] at hb1'; simp at hb1'
    rw [hP0eq, prod_eq_zero (mem_univ b) (by rw [hb0]; exact zero_pow hcb), mul_zero]
