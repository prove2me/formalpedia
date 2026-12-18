-- Prove2me | solution 1 for GeneralQPA.theorem_S5_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:36:25.743367+00:00
-- url     : https://prove2.me/submissions/173e1c9f-ffe6-4512-99fe-f248de92afc7

import Mathlib
import Definitions.hex_cd.hex_58.Def_GeneralQPA_GYD

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open GeneralQPA

attribute [local instance] Classical.propDecidable

namespace S511

variable {d : ℕ} {Λ : Finset Box}

lemma genSchur_eq (p : Fin d → ℝ) (x : Λ → ℤ × ℤ) :
    genSchur Λ x p = ∑ w : Λ → Fin d,
      if IsGWT Λ w ∧ SatisfiesConstraint x w then monomialG p w else 0 := by
  simp only [genSchur, genSchurF, one_mul]

lemma mono_nonneg (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (w : Λ → Fin d) : 0 ≤ monomialG p w := by
  unfold monomialG; exact Finset.prod_nonneg (fun k _ => pow_nonneg (hp k) _)

lemma pos_iff (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (x : Λ → ℤ × ℤ) :
    0 < genSchur Λ x p ↔ ∃ w, IsGWT Λ w ∧ SatisfiesConstraint x w ∧ 0 < monomialG p w := by
  rw [genSchur_eq]
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have : ∑ w : Λ → Fin d,
        (if IsGWT Λ w ∧ SatisfiesConstraint x w then monomialG p w else 0) ≤ 0 := by
      apply Finset.sum_nonpos
      intro w _
      split_ifs with hw
      · exact hcon w hw.1 hw.2
      · exact le_refl 0
    linarith
  · rintro ⟨w, hw1, hw2, hw3⟩
    calc (0 : ℝ) < (if IsGWT Λ w ∧ SatisfiesConstraint x w then monomialG p w else 0) := by
          rw [if_pos ⟨hw1, hw2⟩]; exact hw3
      _ ≤ _ := Finset.single_le_sum (f := fun w : Λ → Fin d =>
            if IsGWT Λ w ∧ SatisfiesConstraint x w then monomialG p w else 0)
          (fun w _ => by
            show 0 ≤ (if IsGWT Λ w ∧ SatisfiesConstraint x w then monomialG p w else 0)
            split_ifs
            · exact mono_nonneg p hp w
            · exact le_refl 0) (Finset.mem_univ w)

lemma mono_pos_iff (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (w : Λ → Fin d) :
    0 < monomialG p w ↔ ∀ b, 0 < p (w b) := by
  unfold monomialG
  constructor
  · intro h b
    rcases lt_or_eq_of_le (hp (w b)) with h1 | h1
    · exact h1
    · exfalso
      have hc : 0 < countG w (w b) := by
        unfold countG
        exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have : ∏ k, p k ^ countG w k = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (w b)) (by rw [← h1]; exact zero_pow (by omega))
      linarith
  · intro h
    apply Finset.prod_pos
    intro k _
    by_cases hc : countG w k = 0
    · rw [hc, pow_zero]; exact one_pos
    · have : 0 < countG w k := Nat.pos_of_ne_zero hc
      unfold countG at this
      obtain ⟨b, hb⟩ := Finset.card_pos.mp this
      rw [Finset.mem_filter] at hb
      rw [← hb.2]
      exact pow_pos (h b) _

def vmax (w w' : Λ → Fin d) : Λ → Fin d := fun b => max (w b) (w' b)

lemma vmax_gwt (w w' : Λ → Fin d) (hw : IsGWT Λ w) (hw' : IsGWT Λ w') : IsGWT Λ (vmax w w') := by
  refine ⟨fun a b h1 h2 => max_le_max (hw.1 a b h1 h2) (hw'.1 a b h1 h2), fun a b h1 h2 => ?_⟩
  simp only [vmax]
  have e1 := hw.2 a b h1 h2
  have e2 := hw'.2 a b h1 h2
  exact max_lt (lt_of_lt_of_le e1 (le_max_left _ _)) (lt_of_lt_of_le e2 (le_max_right _ _))

/-- The admissible region and the distance to `x'`. -/
def InS (x x' y : Λ → ℤ × ℤ) : Prop :=
  (∀ b, (x b).1 ≤ (y b).1 ∧ (y b).1 ≤ (x' b).1 ∧ (x b).2 ≤ (y b).2 ∧ (y b).2 ≤ (x' b).2) ∧
    ((∀ b, (y b).1 = (x b).1) ∨ (∀ b, (y b).2 = (x' b).2))

def cdist (x' y : Λ → ℤ × ℤ) : ℤ := ∑ b, ((x' b).1 - (y b).1 + ((x' b).2 - (y b).2))

lemma cdist_update (x' y : Λ → ℤ × ℤ) (b : Λ) (v : ℤ × ℤ) :
    cdist x' (Function.update y b v) =
      cdist x' y - ((x' b).1 - (y b).1 + ((x' b).2 - (y b).2)) +
        ((x' b).1 - v.1 + ((x' b).2 - v.2)) := by
  unfold cdist
  have h : ∀ c, ((x' c).1 - (Function.update y b v c).1 + ((x' c).2 - (Function.update y b v c).2)) =
      ((x' c).1 - (y c).1 + ((x' c).2 - (y c).2)) +
        (if c = b then (((x' b).1 - v.1 + ((x' b).2 - v.2)) -
          ((x' b).1 - (y b).1 + ((x' b).2 - (y b).2))) else 0) := by
    intro c
    by_cases hc : c = b
    · subst hc; simp
    · rw [Function.update_of_ne hc, if_neg hc, add_zero]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma path_exists (x x' : Λ → ℤ × ℤ) :
    ∀ n : ℕ, ∀ y, InS x x' y → cdist x' y = n →
      ∃ (N : ℕ) (z : ℕ → Λ → ℤ × ℤ), z 0 = y ∧ z N = x' ∧
        (∀ j < N, ∃ b : Λ, (z (j + 1) = Function.update (z j) b ((z j b).1 + 1, (z j b).2)) ∨
          (z (j + 1) = Function.update (z j) b ((z j b).1, (z j b).2 + 1))) ∧
        ∀ j ≤ N, InS x x' (z j) := by
  intro n
  induction n with
  | zero =>
    intro y hy hd
    have hterm : ∀ b, (x' b).1 - (y b).1 + ((x' b).2 - (y b).2) = 0 := by
      have hnn : ∀ b ∈ Finset.univ, 0 ≤ (x' b).1 - (y b).1 + ((x' b).2 - (y b).2) := by
        intro b _
        have := hy.1 b
        omega
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by unfold cdist at hd; exact_mod_cast hd)
      exact fun b => this b (Finset.mem_univ b)
    have hyx : y = x' := by
      funext b
      have h1 := hterm b
      have h2 := hy.1 b
      exact Prod.ext (by omega) (by omega)
    refine ⟨0, fun _ => y, rfl, hyx, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ => hy⟩
  | succ n ih =>
    intro y hy hd
    -- choose a step
    obtain ⟨y', hstep, hy', hd'⟩ : ∃ y', (∃ b : Λ,
        (y' = Function.update y b ((y b).1 + 1, (y b).2)) ∨
          (y' = Function.update y b ((y b).1, (y b).2 + 1))) ∧ InS x x' y' ∧ cdist x' y' = n := by
      by_cases hA : ∃ b, (y b).2 < (x' b).2
      · obtain ⟨b, hb⟩ := hA
        have hlow : ∀ c, (y c).1 = (x c).1 := by
          rcases hy.2 with h | h
          · exact h
          · exfalso; have := h b; omega
        refine ⟨Function.update y b ((y b).1, (y b).2 + 1), ⟨b, Or.inr rfl⟩, ⟨?_, ?_⟩, ?_⟩
        · intro c
          by_cases hc : c = b
          · subst hc; simp only [Function.update_self]; have := hy.1 c; omega
          · rw [Function.update_of_ne hc]; exact hy.1 c
        · left
          intro c
          by_cases hc : c = b
          · subst hc; simp only [Function.update_self]; exact hlow c
          · rw [Function.update_of_ne hc]; exact hlow c
        · rw [cdist_update]; push_cast at hd ⊢; linarith
      · push Not at hA
        have hup : ∀ c, (y c).2 = (x' c).2 := fun c => le_antisymm (hy.1 c).2.2.2 (hA c)
        have hB : ∃ b, (y b).1 < (x' b).1 := by
          by_contra hcon
          push Not at hcon
          have : cdist x' y = 0 := by
            unfold cdist
            apply Finset.sum_eq_zero
            intro c _
            have := hcon c; have := hup c; have := hy.1 c
            omega
          rw [this] at hd
          push_cast at hd
          omega
        obtain ⟨b, hb⟩ := hB
        refine ⟨Function.update y b ((y b).1 + 1, (y b).2), ⟨b, Or.inl rfl⟩, ⟨?_, ?_⟩, ?_⟩
        · intro c
          by_cases hc : c = b
          · subst hc; simp only [Function.update_self]; have := hy.1 c; omega
          · rw [Function.update_of_ne hc]; exact hy.1 c
        · right
          intro c
          by_cases hc : c = b
          · subst hc; simp only [Function.update_self]; exact hup c
          · rw [Function.update_of_ne hc]; exact hup c
        · rw [cdist_update]; push_cast at hd ⊢; linarith
    obtain ⟨N, z, hz0, hzN, hzstep, hzS⟩ := ih y' hy' hd'
    refine ⟨N + 1, fun j => if j = 0 then y else z (j - 1), by simp, by simp [hzN], ?_, ?_⟩
    · intro j hj
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        simp only [if_true, show (0 + 1 = 0) = False from by simp, if_false, Nat.add_sub_cancel]
        rw [hz0]
        exact hstep
      · have hj1 : j - 1 < N := by omega
        obtain ⟨b, hb⟩ := hzstep (j - 1) hj1
        refine ⟨b, ?_⟩
        have e1 : j + 1 ≠ 0 := by omega
        have e2 : j ≠ 0 := by omega
        simp only [e1, e2, if_false, show j + 1 - 1 = j - 1 + 1 from by omega]
        exact hb
    · intro j hj
      by_cases h0 : j = 0
      · subst h0; simp only [if_true]; exact hy
      · simp only [h0, if_false]; exact hzS (j - 1) (by omega)

theorem chain {d : ℕ} (Λ : Finset Box) (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (x x' : Λ → ℤ × ℤ) (hx : IsConstraint d x) (hx' : IsConstraint d x')
    (hle : ConstraintLE x x') (hs : 0 < genSchur Λ x p) (hs' : 0 < genSchur Λ x' p) :
    ∃ (N : ℕ) (y : ℕ → Λ → ℤ × ℤ), y 0 = x ∧ y N = x' ∧
      (∀ j < N, ∃ b : Λ, (y (j + 1) = Function.update (y j) b ((y j b).1 + 1, (y j b).2)) ∨
          (y (j + 1) = Function.update (y j) b ((y j b).1, (y j b).2 + 1))) ∧
      ∀ j ≤ N, 0 < genSchur Λ (y j) p := by
  obtain ⟨w, hw1, hw2, hw3⟩ := (pos_iff p hp x).mp hs
  obtain ⟨w', hw1', hw2', hw3'⟩ := (pos_iff p hp x').mp hs'
  have hxS : InS x x' x := ⟨fun b => ⟨le_refl _, (hle b).1, le_refl _, (hle b).2⟩,
    Or.inl (fun b => rfl)⟩
  have hdnn : 0 ≤ cdist x' x := by
    unfold cdist
    apply Finset.sum_nonneg
    intro b _
    have := hle b
    omega
  obtain ⟨N, z, hz0, hzN, hzstep, hzS⟩ :=
    path_exists x x' (cdist x' x).toNat x hxS (Int.toNat_of_nonneg hdnn).symm
  refine ⟨N, z, hz0, hzN, hzstep, fun j hj => ?_⟩
  have hS := hzS j hj
  rw [pos_iff p hp]
  rcases hS.2 with hl | hu
  · refine ⟨w, hw1, fun b => ⟨?_, ?_⟩, hw3⟩
    · rw [hl b]; exact (hw2 b).1
    · exact le_trans (hw2 b).2 (hS.1 b).2.2.1
  · refine ⟨vmax w w', vmax_gwt w w' hw1 hw1', fun b => ⟨?_, ?_⟩, ?_⟩
    · simp only [vmax]
      have h1 := (hS.1 b).2.1
      have h2 := (hw2' b).1
      have h3 : ((w' b : ℕ) : ℤ) ≤ ((max (w b) (w' b) : Fin d) : ℕ) := by
        exact_mod_cast le_max_right (w b) (w' b)
      linarith
    · simp only [vmax]
      rw [hu b]
      rcases le_total (w b) (w' b) with h | h
      · rw [max_eq_right h]; exact (hw2' b).2
      · rw [max_eq_left h]; exact le_trans (hw2 b).2 (hle b).2
    · rw [mono_pos_iff p hp] at hw3 hw3' ⊢
      intro b
      simp only [vmax]
      rcases le_total (w b) (w' b) with h | h
      · rw [max_eq_right h]; exact hw3' b
      · rw [max_eq_left h]; exact hw3 b

end S511

namespace S513

open S511

variable {d : ℕ} {Λ : Finset Box}

lemma mono_eq_prod (p : Fin d → ℝ) (w : Λ → Fin d) : monomialG p w = ∏ b, p (w b) := by
  unfold monomialG countG
  rw [Finset.prod_comp (s := Finset.univ) (f := p) (g := w)]
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro k _ hk
  have : (Finset.univ.filter fun b : Λ => w b = k) = ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro h
    exact hk (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, h⟩)
  rw [this, Finset.card_empty, pow_zero]

def valid (y : Λ → ℤ × ℤ) (w : Λ → Fin d) : Prop := IsGWT Λ w ∧ SatisfiesConstraint y w

noncomputable def μw (p : Fin d → ℝ) (y : Λ → ℤ × ℤ) (w : Λ → Fin d) : ℝ :=
  if valid y w then monomialG p w else 0

lemma μw_nonneg (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (y : Λ → ℤ × ℤ) (w : Λ → Fin d) :
    0 ≤ μw p y w := by
  unfold μw; split_ifs
  · exact mono_nonneg p hp w
  · exact le_refl 0

lemma valid_inf (y : Λ → ℤ × ℤ) (w w' : Λ → Fin d) (hw : valid y w) (hw' : valid y w') :
    valid y (w ⊓ w') := by
  refine ⟨⟨fun a b h1 h2 => ?_, fun a b h1 h2 => ?_⟩, fun b => ⟨?_, ?_⟩⟩
  · simp only [Pi.inf_apply]
    exact min_le_min (hw.1.1 a b h1 h2) (hw'.1.1 a b h1 h2)
  · simp only [Pi.inf_apply]
    have e1 := hw.1.2 a b h1 h2
    have e2 := hw'.1.2 a b h1 h2
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) e1) (lt_of_le_of_lt (min_le_right _ _) e2)
  · simp only [Pi.inf_apply]
    rcases le_total (w b) (w' b) with h | h
    · rw [min_eq_left h]; exact (hw.2 b).1
    · rw [min_eq_right h]; exact (hw'.2 b).1
  · simp only [Pi.inf_apply]
    rcases le_total (w b) (w' b) with h | h
    · rw [min_eq_left h]; exact (hw.2 b).2
    · rw [min_eq_right h]; exact (hw'.2 b).2

lemma valid_sup (y : Λ → ℤ × ℤ) (w w' : Λ → Fin d) (hw : valid y w) (hw' : valid y w') :
    valid y (w ⊔ w') := by
  refine ⟨⟨fun a b h1 h2 => ?_, fun a b h1 h2 => ?_⟩, fun b => ⟨?_, ?_⟩⟩
  · simp only [Pi.sup_apply]
    exact max_le_max (hw.1.1 a b h1 h2) (hw'.1.1 a b h1 h2)
  · simp only [Pi.sup_apply]
    have e1 := hw.1.2 a b h1 h2
    have e2 := hw'.1.2 a b h1 h2
    exact max_lt (lt_of_lt_of_le e1 (le_max_left _ _)) (lt_of_lt_of_le e2 (le_max_right _ _))
  · simp only [Pi.sup_apply]
    rcases le_total (w b) (w' b) with h | h
    · rw [max_eq_right h]; exact (hw'.2 b).1
    · rw [max_eq_left h]; exact (hw.2 b).1
  · simp only [Pi.sup_apply]
    rcases le_total (w b) (w' b) with h | h
    · rw [max_eq_right h]; exact (hw'.2 b).2
    · rw [max_eq_left h]; exact (hw.2 b).2

lemma logsup (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (y : Λ → ℤ × ℤ) (w w' : Λ → Fin d) :
    μw p y w * μw p y w' ≤ μw p y (w ⊓ w') * μw p y (w ⊔ w') := by
  by_cases hv : valid y w ∧ valid y w'
  · unfold μw
    rw [if_pos hv.1, if_pos hv.2, if_pos (valid_inf y w w' hv.1 hv.2),
      if_pos (valid_sup y w w' hv.1 hv.2)]
    apply le_of_eq
    rw [mono_eq_prod, mono_eq_prod, mono_eq_prod, mono_eq_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro b _
    simp only [Pi.inf_apply, Pi.sup_apply]
    rcases le_total (w b) (w' b) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  · have h0 : μw p y w * μw p y w' = 0 := by
      unfold μw
      rcases not_and_or.mp hv with h | h
      · rw [if_neg h, zero_mul]
      · rw [if_neg h, mul_zero]
    rw [h0]
    exact mul_nonneg (μw_nonneg p hp y _) (μw_nonneg p hp y _)

lemma sum_μ (p : Fin d → ℝ) (y : Λ → ℤ × ℤ) : ∑ w, μw p y w = genSchur Λ y p := by
  rw [genSchur_eq]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : IsGWT Λ w ∧ SatisfiesConstraint y w
  · simp only [μw, valid, h, and_self, if_true]
  · have h' : ¬ valid y w := h
    simp only [μw, h', if_false]
    rw [if_neg h]

lemma sum_μF (p : Fin d → ℝ) (y : Λ → ℤ × ℤ) (F : (Λ → Fin d) → ℝ) (c : ℝ) :
    ∑ w, μw p y w * (F w + c) = genSchurF Λ y F p + c * genSchur Λ y p := by
  rw [genSchur_eq, Finset.mul_sum, genSchurF, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : IsGWT Λ w ∧ SatisfiesConstraint y w
  · have h' : valid y w := h
    simp only [μw, h', if_true, if_pos h]
    ring
  · have h' : ¬ valid y w := h
    simp only [μw, h', if_false, if_neg h]
    ring

lemma avg_le_of (Z Z' SF SF' : ℝ) (hZ : 0 < Z) (hZ' : 0 < Z') (h : SF * Z' ≤ Z * SF') :
    SF / Z ≤ SF' / Z' := by
  rw [div_le_div_iff₀ hZ hZ']; linarith

lemma exists_shift (F : (Λ → Fin d) → ℝ) : ∃ c : ℝ, ∀ w, 0 ≤ F w + c := by
  refine ⟨∑ w, |F w|, fun w => ?_⟩
  have : |F w| ≤ ∑ w, |F w| :=
    Finset.single_le_sum (f := fun w => |F w|) (fun w _ => abs_nonneg _) (Finset.mem_univ w)
  have := neg_abs_le (F w)
  linarith

lemma step_lower (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (y : Λ → ℤ × ℤ) (b : Λ)
    (F : (Λ → Fin d) → ℝ) (hF : MonotoneFilling F) (hs : 0 < genSchur Λ y p)
    (hs' : 0 < genSchur Λ (Function.update y b ((y b).1 + 1, (y b).2)) p) :
    weylAvgG Λ y F p ≤ weylAvgG Λ (Function.update y b ((y b).1 + 1, (y b).2)) F p := by
  set y' := Function.update y b ((y b).1 + 1, (y b).2) with hy'
  obtain ⟨c, hc⟩ := exists_shift F
  set g : (Λ → Fin d) → ℝ := fun w => if (y b).1 + 1 ≤ ((w b : ℕ) : ℤ) then 1 else 0 with hgdef
  have hvalid' : ∀ w : Λ → Fin d, valid y' w ↔ valid y w ∧ (y b).1 + 1 ≤ ((w b : ℕ) : ℤ) := by
    intro w
    unfold valid SatisfiesConstraint
    constructor
    · rintro ⟨hg, hs⟩
      refine ⟨⟨hg, fun c' => ?_⟩, ?_⟩
      · by_cases hc' : c' = b
        · subst hc'
          have := hs c'
          rw [hy', Function.update_self] at this
          simp only at this
          exact ⟨by linarith [this.1], this.2⟩
        · have := hs c'
          rwa [hy', Function.update_of_ne hc'] at this
      · have := hs b
        rw [hy', Function.update_self] at this
        exact this.1
    · rintro ⟨⟨hg, hs⟩, hb⟩
      refine ⟨hg, fun c' => ?_⟩
      by_cases hc' : c' = b
      · subst hc'
        rw [hy', Function.update_self]
        exact ⟨hb, (hs c').2⟩
      · rw [hy', Function.update_of_ne hc']; exact hs c'
  have hfkg := fkg (μ := μw p y) (f := fun w => F w + c) (g := g)
    (fun w => μw_nonneg p hp y w) (fun w => hc w)
    (fun w => by simp only [hgdef]; split_ifs <;> norm_num)
    (fun w w' hww' => by simp only; linarith [hF w w' hww'])
    (fun w w' hww' => by
      simp only [hgdef]
      split_ifs with h1 h2
      · exact le_refl _
      · exfalso; apply h2
        exact le_trans h1 (by exact_mod_cast hww' b)
      · norm_num
      · exact le_refl _)
    (logsup p hp y)
  have hterm : ∀ w : Λ → Fin d, ∀ t : ℝ, μw p y w * (t * g w) = μw p y' w * t := by
    intro w t
    unfold μw
    simp only [hgdef]
    by_cases h1 : valid y w
    · by_cases h2 : (y b).1 + 1 ≤ ((w b : ℕ) : ℤ)
      · have h3 : valid y' w := (hvalid' w).mpr ⟨h1, h2⟩
        rw [if_pos h1, if_pos h2, if_pos h3]; ring
      · have h3 : ¬ valid y' w := fun h => h2 ((hvalid' w).mp h).2
        rw [if_pos h1, if_neg h2, if_neg h3]; ring
    · have h3 : ¬ valid y' w := fun h => h1 ((hvalid' w).mp h).1
      rw [if_neg h1, if_neg h3]; ring
  have e1 : ∑ w, μw p y w * g w = genSchur Λ y' p := by
    rw [← sum_μ p y']
    apply Finset.sum_congr rfl
    intro w _
    have := hterm w 1
    rw [one_mul, mul_one] at this
    exact this
  have e2 : ∑ w, μw p y w * ((F w + c) * g w) = genSchurF Λ y' F p + c * genSchur Λ y' p := by
    rw [← sum_μF p y' F c]
    apply Finset.sum_congr rfl
    intro w _
    exact hterm w (F w + c)
  rw [sum_μF, e1, sum_μ, e2] at hfkg
  unfold weylAvgG
  rw [if_neg (ne_of_gt hs), if_neg (ne_of_gt hs')]
  apply avg_le_of _ _ _ _ hs hs'
  nlinarith

lemma step_upper (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (y : Λ → ℤ × ℤ) (b : Λ)
    (F : (Λ → Fin d) → ℝ) (hF : MonotoneFilling F) (hs : 0 < genSchur Λ y p)
    (hs' : 0 < genSchur Λ (Function.update y b ((y b).1, (y b).2 + 1)) p) :
    weylAvgG Λ y F p ≤ weylAvgG Λ (Function.update y b ((y b).1, (y b).2 + 1)) F p := by
  set y' := Function.update y b ((y b).1, (y b).2 + 1) with hy'
  obtain ⟨c, hc⟩ := exists_shift F
  set g : (Λ → Fin d) → ℝ := fun w => if (y b).2 + 1 ≤ ((w b : ℕ) : ℤ) then 1 else 0 with hgdef
  have hvalid : ∀ w : Λ → Fin d, valid y w ↔ valid y' w ∧ ¬ ((y b).2 + 1 ≤ ((w b : ℕ) : ℤ)) := by
    intro w
    unfold valid SatisfiesConstraint
    constructor
    · rintro ⟨hg, hs⟩
      refine ⟨⟨hg, fun c' => ?_⟩, ?_⟩
      · by_cases hc' : c' = b
        · subst hc'
          rw [hy', Function.update_self]
          exact ⟨(hs c').1, by linarith [(hs c').2]⟩
        · rw [hy', Function.update_of_ne hc']; exact hs c'
      · have := (hs b).2
        omega
    · rintro ⟨⟨hg, hs⟩, hb⟩
      refine ⟨hg, fun c' => ?_⟩
      by_cases hc' : c' = b
      · subst hc'
        have := hs c'
        rw [hy', Function.update_self] at this
        simp only at this
        exact ⟨this.1, by omega⟩
      · have := hs c'
        rwa [hy', Function.update_of_ne hc'] at this
  have hfkg := fkg (μ := μw p y') (f := fun w => F w + c) (g := g)
    (fun w => μw_nonneg p hp y' w) (fun w => hc w)
    (fun w => by simp only [hgdef]; split_ifs <;> norm_num)
    (fun w w' hww' => by simp only; linarith [hF w w' hww'])
    (fun w w' hww' => by
      simp only [hgdef]
      split_ifs with h1 h2
      · exact le_refl _
      · exfalso; apply h2
        exact le_trans h1 (by exact_mod_cast hww' b)
      · norm_num
      · exact le_refl _)
    (logsup p hp y')
  have hterm : ∀ w : Λ → Fin d, ∀ t : ℝ, μw p y' w * (t * g w) = μw p y' w * t - μw p y w * t := by
    intro w t
    unfold μw
    simp only [hgdef]
    by_cases h1 : valid y' w
    · by_cases h2 : (y b).2 + 1 ≤ ((w b : ℕ) : ℤ)
      · have h3 : ¬ valid y w := fun h => ((hvalid w).mp h).2 h2
        rw [if_pos h1, if_pos h2, if_neg h3]; ring
      · have h3 : valid y w := (hvalid w).mpr ⟨h1, h2⟩
        rw [if_pos h1, if_neg h2, if_pos h3]; ring
    · have h3 : ¬ valid y w := fun h => h1 ((hvalid w).mp h).1
      rw [if_neg h1, if_neg h3]; ring
  have e1 : ∑ w, μw p y' w * g w = genSchur Λ y' p - genSchur Λ y p := by
    rw [← sum_μ p y', ← sum_μ p y, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    have := hterm w 1
    rw [one_mul, mul_one, mul_one] at this
    exact this
  have e2 : ∑ w, μw p y' w * ((F w + c) * g w) =
      (genSchurF Λ y' F p + c * genSchur Λ y' p) - (genSchurF Λ y F p + c * genSchur Λ y p) := by
    rw [← sum_μF p y' F c, ← sum_μF p y F c, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    exact hterm w (F w + c)
  rw [sum_μF, e1, sum_μ, e2] at hfkg
  unfold weylAvgG
  rw [if_neg (ne_of_gt hs), if_neg (ne_of_gt hs')]
  apply avg_le_of _ _ _ _ hs hs'
  nlinarith

end S513

open S511 S513 in
theorem solution {d : ℕ} (Λ : Finset Box) (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (x x' : Λ → ℤ × ℤ) (hx : IsConstraint d x) (hx' : IsConstraint d x')
    (hle : ConstraintLE x x') (hs : 0 < genSchur Λ x p) (hs' : 0 < genSchur Λ x' p)
    (F : (Λ → Fin d) → ℝ) (hF : MonotoneFilling F) :
    weylAvgG Λ x F p ≤ weylAvgG Λ x' F p := by
  obtain ⟨N, z, hz0, hzN, hzstep, hzpos⟩ := chain Λ p hp x x' hx hx' hle hs hs'
  have key : ∀ j ≤ N, weylAvgG Λ x F p ≤ weylAvgG Λ (z j) F p := by
    intro j
    induction j with
    | zero => intro _; rw [hz0]
    | succ j ih =>
      intro hj
      refine le_trans (ih (by omega)) ?_
      obtain ⟨b, hb⟩ := hzstep j (by omega)
      rcases hb with hb | hb
      · rw [hb]
        apply step_lower p hp (z j) b F hF (hzpos j (by omega))
        rw [← hb]; exact hzpos (j + 1) hj
      · rw [hb]
        apply step_upper p hp (z j) b F hF (hzpos j (by omega))
        rw [← hb]; exact hzpos (j + 1) hj
  have := key N le_rfl
  rwa [hzN] at this
