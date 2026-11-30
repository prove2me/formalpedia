-- Prove2me | solution 1 for IDPDilation.theorem_20_augmented_line_convexity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:43:14.713808+00:00
-- url     : https://prove2.me/submissions/e8f84885-9d4a-416e-8da9-a1c22d0f2d92

import Theorems.hex_05.hex_39.Thm_IDPDilation_nfold_line_convexity
import Theorems.hex_99.hex_54.Thm_IDPDilation_value_column_permutation

open FourBlockIP.FPT


def t20a_S {k : ℕ} (w : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∑ h ∈ Finset.univ.filter (fun h : Fin k => h < i), w h

def t20a_c (r : ℕ) {k : ℕ} (i : Fin k) : ℕ := if i.val = 0 then r else 0

lemma t20a_c_le (r : ℕ) {k : ℕ} (i : Fin k) : t20a_c r i ≤ r := by
  unfold t20a_c; split_ifs <;> omega

lemma t20a_c_ne (r : ℕ) {k : ℕ} (i : Fin k) (h : 0 < t20a_c r i) : i.val = 0 := by
  unfold t20a_c at h; split_ifs at h with h' <;> omega

/-- Column map from the regrouped blocks to the columns of [A, I]. -/
def t20a_psiv (r s : ℕ) {m n k : ℕ} (width : Fin k → ℕ)
    (er : Fin r ⊕ (Fin k × Fin s) ≃ Fin m) (ec : (Σ i : Fin k, Fin (width i)) ≃ Fin n)
    (p : Σ i : Fin k, Fin (width i + s + t20a_c r i)) : ℕ :=
  if h1 : p.2.val < width p.1 then (ec ⟨p.1, ⟨p.2.val, h1⟩⟩).val
  else if h2 : p.2.val < width p.1 + s then
    n + (er (.inr (p.1, ⟨p.2.val - width p.1, by omega⟩))).val
  else n + (er (.inl ⟨p.2.val - width p.1 - s, by
    have := p.2.isLt; have := t20a_c_le r p.1; omega⟩)).val

lemma t20a_psiv_lt (r s : ℕ) {m n k : ℕ} (width : Fin k → ℕ)
    (er : Fin r ⊕ (Fin k × Fin s) ≃ Fin m) (ec : (Σ i : Fin k, Fin (width i)) ≃ Fin n)
    (p : Σ i : Fin k, Fin (width i + s + t20a_c r i)) :
    t20a_psiv r s width er ec p < n + m := by
  unfold t20a_psiv
  split_ifs
  · have := (ec ⟨p.1, ⟨p.2.val, by assumption⟩⟩).isLt; omega
  · have := (er (.inr (p.1, ⟨p.2.val - width p.1, by omega⟩))).isLt; omega
  · exact Nat.add_lt_add_left (Fin.isLt _) n

lemma t20a_psiv_inj (r s : ℕ) {m n k : ℕ} (width : Fin k → ℕ)
    (er : Fin r ⊕ (Fin k × Fin s) ≃ Fin m) (ec : (Σ i : Fin k, Fin (width i)) ≃ Fin n) :
    Function.Injective (t20a_psiv r s width er ec) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ hv
  dsimp only [t20a_psiv] at hv
  split_ifs at hv
  all_goals first
    | (have he := ec.injective (Fin.ext hv)
       rw [Sigma.mk.inj_iff] at he
       obtain ⟨rfl, hj⟩ := he
       have := congrArg Fin.val (eq_of_heq hj)
       simp only at this
       exact Sigma.ext rfl (heq_of_eq (Fin.ext this)))
    | (have := (ec ⟨i, ⟨j.val, by assumption⟩⟩).isLt; omega)
    | (have := (ec ⟨i', ⟨j'.val, by assumption⟩⟩).isLt; omega)
    | (have he := er.injective (Fin.ext (Nat.add_left_cancel hv)); simp at he; done)
    | (have he := er.injective (Fin.ext (Nat.add_left_cancel hv))
       simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at he
       obtain ⟨rfl, this⟩ := he
       exact Sigma.ext rfl (heq_of_eq (Fin.ext (show j.val = j'.val by omega))))
    | (have he := er.injective (Fin.ext (Nat.add_left_cancel hv))
       simp only [Sum.inl.injEq, Fin.mk.injEq] at he
       have := he
       have hi : i.val = 0 := t20a_c_ne r i (by have := j.isLt; omega)
       have hi' : i'.val = 0 := t20a_c_ne r i' (by have := j'.isLt; omega)
       have : i = i' := Fin.ext (by omega)
       subst this
       exact Sigma.ext rfl (heq_of_eq (Fin.ext (show j.val = j'.val by omega))))

lemma t20a_S_step {k : ℕ} (w : Fin k → ℕ) (i i' : Fin k) (h : i < i') :
    t20a_S w i + w i ≤ t20a_S w i' := by
  classical
  unfold t20a_S
  have hsub : insert i (Finset.univ.filter (fun h : Fin k => h < i)) ⊆
      Finset.univ.filter (fun h : Fin k => h < i') := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with rfl | hx
    · exact h
    · exact lt_trans hx h
  have hni : i ∉ Finset.univ.filter (fun h : Fin k => h < i) := by simp
  have := Finset.sum_le_sum_of_subset (f := w) hsub
  rw [Finset.sum_insert hni] at this
  omega

lemma t20a_S_total {k : ℕ} (w : Fin k → ℕ) (i : Fin k) :
    t20a_S w i + w i ≤ ∑ h, w h := by
  classical
  unfold t20a_S
  have hni : i ∉ Finset.univ.filter (fun h : Fin k => h < i) := by simp
  have := Finset.sum_le_sum_of_subset (f := w)
    (Finset.subset_univ (insert i (Finset.univ.filter (fun h : Fin k => h < i))))
  rw [Finset.sum_insert hni] at this
  omega

lemma t20a_canon {k : ℕ} (w : Fin k → ℕ) (N : ℕ) (hN : ∑ h, w h = N) :
    ∃ e : (Σ i : Fin k, Fin (w i)) ≃ Fin N, ∀ i j, (e ⟨i, j⟩).val = t20a_S w i + j.val := by
  classical
  let φ : (Σ i : Fin k, Fin (w i)) → Fin N := fun p =>
    ⟨t20a_S w p.1 + p.2.val, by have := t20a_S_total w p.1; have := p.2.isLt; omega⟩
  have hinj : Function.Injective φ := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hφ
    have hv : t20a_S w i + j.val = t20a_S w i' + j'.val := by
      have := congrArg Fin.val hφ; simpa [φ] using this
    rcases lt_trichotomy i i' with hl | rfl | hl
    · have := t20a_S_step w i i' hl; have := j.isLt; omega
    · have : j = j' := Fin.ext (by omega)
      subst this; rfl
    · have := t20a_S_step w i' i hl; have := j'.isLt; omega
  have hcard : Fintype.card (Σ i : Fin k, Fin (w i)) = Fintype.card (Fin N) := by
    simp [Fintype.card_sigma, hN]
  have hbij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩
  exact ⟨Equiv.ofBijective φ hbij, fun i j => rfl⟩

def t20a_B (r s : ℕ) {k : ℕ} (width : Fin k → ℕ)
    (B : (i : Fin k) → Matrix (Fin r) (Fin (width i)) ℤ) (i : Fin k) (q : Fin r)
    (j : Fin (width i + s + t20a_c r i)) : ℤ :=
  if h1 : j.val < width i then B i q ⟨j.val, h1⟩
  else if j.val < width i + s then 0
  else if q.val = j.val - width i - s then 1 else 0

def t20a_D (r s : ℕ) {k : ℕ} (width : Fin k → ℕ)
    (D : (i : Fin k) → Matrix (Fin s) (Fin (width i)) ℤ) (i : Fin k) (q : Fin s)
    (j : Fin (width i + s + t20a_c r i)) : ℤ :=
  if h1 : j.val < width i then D i q ⟨j.val, h1⟩
  else if j.val < width i + s then (if q.val = j.val - width i then 1 else 0)
  else 0

lemma t20a_aug_orig {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (row : Fin m) (c : Fin n) :
    augment A row (Fin.castAdd m c) = A row c := by
  unfold augment; simp

lemma t20a_aug_id {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (row row' : Fin m) :
    augment A row (Fin.natAdd n row') = if row' = row then 1 else 0 := by
  unfold augment
  simp only [Fin.natAdd, Fin.val_mk, Nat.add_sub_cancel_left]
  rw [dif_neg (by omega)]
  by_cases h : row' = row
  · rw [if_pos (by rw [h]), if_pos h]
  · rw [if_neg (fun e => h (Fin.ext e)), if_neg h]

lemma t20a_regroup (r s delta : ℕ) {m n k : ℕ} (hk : 0 < k) (width : Fin k → ℕ)
    (B : (i : Fin k) → Matrix (Fin r) (Fin (width i)) ℤ)
    (D : (i : Fin k) → Matrix (Fin s) (Fin (width i)) ℤ)
    (hB : ∀ i q j, |B i q j| ≤ (delta : ℤ)) (hD : ∀ i q j, |D i q j| ≤ (delta : ℤ))
    (A : Matrix (Fin m) (Fin n) ℤ) (er : Fin r ⊕ (Fin k × Fin s) ≃ Fin m)
    (ec : (Σ i : Fin k, Fin (width i)) ≃ Fin n)
    (her1 : ∀ q, (er (.inl q)).val = q.val)
    (her2 : ∀ i q, (er (.inr (i, q))).val = r + i.val * s + q.val)
    (hAeq : ∀ row col, A (er row) (ec col) =
        match row with
        | .inl q => B col.1 q col.2
        | .inr (i, q) => if h : col.1 = i then D i q (h ▸ col.2) else 0) :
    ∃ σ : Fin (n + m) ≃ Fin (n + m),
      (⟨m, n + m, (augment A).submatrix id σ⟩ : SizedMatrix) ∈ nfold r s (max delta 1) := by
  classical
  let w' : Fin k → ℕ := fun i => width i + s + t20a_c r i
  have hn : ∑ i, width i = n := by
    have := Fintype.card_congr ec; simpa [Fintype.card_sigma] using this
  have hm : r + k * s = m := by
    have := Fintype.card_congr er; simpa using this
  have hc : ∑ i : Fin k, t20a_c r i = r := by
    rw [Finset.sum_eq_single ⟨0, hk⟩]
    · simp [t20a_c]
    · intro b _ hb
      have : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [t20a_c, this]
    · simp
  have hsum : ∑ i, w' i = n + m := by
    simp only [w', Finset.sum_add_distrib, hn, hc, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    omega
  let ψ : (Σ i : Fin k, Fin (w' i)) → Fin (n + m) := fun p =>
    ⟨t20a_psiv r s width er ec p, t20a_psiv_lt r s width er ec p⟩
  have hψinj : Function.Injective ψ := by
    intro p p' h
    exact t20a_psiv_inj r s width er ec (congrArg Fin.val h)
  have hcard : Fintype.card (Σ i : Fin k, Fin (w' i)) = Fintype.card (Fin (n + m)) := by
    simp only [Fintype.card_sigma, Fintype.card_fin]; exact hsum
  let ψe := Equiv.ofBijective ψ ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψinj, hcard⟩)
  obtain ⟨e', he'⟩ := t20a_canon w' (n + m) hsum
  refine ⟨e'.symm.trans ψe, k, w', t20a_B r s width B, t20a_D r s width D, ?_, ?_, er, e',
    her1, her2, fun i j => by rw [he']; rfl, ?_⟩
  · intro i q j; unfold t20a_B
    split_ifs
    all_goals first
      | exact (hB _ _ _).trans (by exact_mod_cast le_max_left _ _)
      | (simp; done)
      | (simp only [abs_one]; exact_mod_cast le_max_right _ _)
  · intro i q j; unfold t20a_D
    split_ifs
    all_goals first
      | exact (hD _ _ _).trans (by exact_mod_cast le_max_left _ _)
      | (simp; done)
      | (simp only [abs_one]; exact_mod_cast le_max_right _ _)
  · rintro row ⟨i, j⟩
    simp only [Matrix.submatrix_apply, id, Equiv.trans_apply, Equiv.symm_apply_apply]
    have hψ : (ψe ⟨i, j⟩) = ψ ⟨i, j⟩ := rfl
    rw [hψ]
    by_cases h1 : j.val < width i
    · have hcol : ψ ⟨i, j⟩ = Fin.castAdd m (ec ⟨i, ⟨j.val, h1⟩⟩) := by
        apply Fin.ext
        simp only [ψ, Fin.val_castAdd]
        unfold t20a_psiv; simp only [dif_pos h1]
      rw [hcol, t20a_aug_orig, hAeq]
      rcases row with q | ⟨i2, q⟩
      · simp [t20a_B, h1]
      · simp only
        by_cases hi : i = i2
        · subst hi; simp [t20a_D, h1]
        · simp [hi]
    · by_cases h2 : j.val < width i + s
      · have hcol : ψ ⟨i, j⟩ = Fin.natAdd n (er (.inr (i, ⟨j.val - width i, by omega⟩))) := by
          apply Fin.ext
          simp only [ψ, Fin.val_natAdd]
          unfold t20a_psiv; simp only [dif_neg h1, dif_pos h2]
        rw [hcol, t20a_aug_id]
        rcases row with q | ⟨i2, q⟩
        · simp only [t20a_B, dif_neg h1, if_pos h2]
          rw [if_neg]
          intro he
          have := er.injective he; simp at this
        · simp only
          by_cases hi : i = i2
          · subst hi
            simp only [dif_pos, t20a_D, dif_neg h1, if_pos h2]
            by_cases hq : q.val = j.val - width i
            · rw [if_pos hq, if_pos]
              congr 2; exact Prod.ext rfl (Fin.ext hq.symm)
            · rw [if_neg hq, if_neg]
              intro he
              have := er.injective he
              simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
              exact hq (by rw [← this])
          · simp only [hi, dif_neg, not_false_eq_true]
            rw [if_neg]
            intro he
            have := er.injective he
            simp only [Sum.inr.injEq, Prod.mk.injEq] at this
            exact hi this.1
      · have hlt : j.val - width i - s < r := by
          have := j.isLt; have := t20a_c_le r i; simp only [w'] at *; omega
        have hcol : ψ ⟨i, j⟩ = Fin.natAdd n (er (.inl ⟨j.val - width i - s, hlt⟩)) := by
          apply Fin.ext
          simp only [ψ, Fin.val_natAdd]
          unfold t20a_psiv; simp only [dif_neg h1, dif_neg h2]
        rw [hcol, t20a_aug_id]
        rcases row with q | ⟨i2, q⟩
        · simp only [t20a_B, dif_neg h1, if_neg h2]
          by_cases hq : q.val = j.val - width i - s
          · rw [if_pos hq, if_pos]
            rw [show (⟨j.val - width i - s, hlt⟩ : Fin r) = q from Fin.ext hq.symm]
          · rw [if_neg hq, if_neg]
            intro he
            have := er.injective he
            simp only [Sum.inl.injEq] at this
            exact hq (by rw [← this])
        · simp only
          rw [if_neg]
          · by_cases hi : i = i2
            · subst hi; simp [t20a_D, h1, h2]
            · simp [hi]
          · intro he
            have := er.injective he; simp at this


lemma t20a_coe_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

lemma t20a_sum_ne_bot {ι : Type*} (s : Finset ι) (g : ι → EReal) (h : ∀ i, g i ≠ ⊥) :
    ∑ i ∈ s, g i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact EReal.add_ne_bot_iff.mpr ⟨h a, ih⟩

lemma t20a_term_ne_top {N : ℕ} (g : Fin N → EReal) (hbot : ∀ j, g j ≠ ⊥)
    (h : ∑ j, g j ≠ ⊤) (j : Fin N) : g j ≠ ⊤ := by
  classical
  intro hj; apply h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj,
    EReal.top_add_of_ne_bot (t20a_sum_ne_bot _ _ hbot)]

/-- Sum of convex-epigraph coordinate functions along affine maps has a convex epigraph. -/
lemma t20a_epi {N m : ℕ} (φ : Fin N → ℝ → EReal) (hbot : ∀ j x, φ j x ≠ ⊥)
    (hc : ∀ j, Convex ℝ {q : ℝ × ℝ | φ j q.1 ≤ (q.2 : EReal)})
    (ℓ : Fin N → (Fin m → ℝ) → ℝ)
    (hℓ : ∀ j y1 y2 (a b : ℝ), a + b = 1 → ℓ j (a • y1 + b • y2) = a * ℓ j y1 + b * ℓ j y2) :
    Convex ℝ {q : (Fin m → ℝ) × ℝ | ∑ j, φ j (ℓ j q.1) ≤ (q.2 : EReal)} := by
  rintro ⟨y1, t1⟩ h1 ⟨y2, t2⟩ h2 a b ha hb hab
  simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
  have hfin : ∀ (y : Fin m → ℝ) (t : ℝ), ∑ j, φ j (ℓ j y) ≤ (t : EReal) →
      ∀ j, φ j (ℓ j y) = ((φ j (ℓ j y)).toReal : EReal) := by
    intro y t ht j
    have hne : ∑ j, φ j (ℓ j y) ≠ ⊤ := fun e => by rw [e] at ht; simp at ht
    exact (EReal.coe_toReal (t20a_term_ne_top _ (fun j => hbot j _) hne j) (hbot j _)).symm
  have e1 := hfin y1 t1 h1
  have e2 := hfin y2 t2 h2
  set u : Fin N → ℝ := fun j => (φ j (ℓ j y1)).toReal
  set v : Fin N → ℝ := fun j => (φ j (ℓ j y2)).toReal
  have hs1 : ∑ j, u j ≤ t1 := by
    have : ((∑ j, u j : ℝ) : EReal) ≤ t1 := by
      rw [t20a_coe_sum]; convert h1 using 2 with j; exact (e1 j).symm
    exact_mod_cast this
  have hs2 : ∑ j, v j ≤ t2 := by
    have : ((∑ j, v j : ℝ) : EReal) ≤ t2 := by
      rw [t20a_coe_sum]; convert h2 using 2 with j; exact (e2 j).symm
    exact_mod_cast this
  have hterm : ∀ j, φ j (ℓ j ((a • (y1, t1) + b • (y2, t2)).1)) ≤ ((a * u j + b * v j : ℝ) : EReal) := by
    intro j
    have hm := hc j (x := (ℓ j y1, u j)) (y := (ℓ j y2, v j))
      (by simp only [Set.mem_ofPred_eq]; rw [← e1 j])
      (by simp only [Set.mem_ofPred_eq]; rw [← e2 j]) ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hm
    simp only [Prod.fst_add, Prod.smul_fst]
    rw [hℓ j y1 y2 a b hab]; exact hm
  calc ∑ j, φ j (ℓ j ((a • (y1, t1) + b • (y2, t2)).1))
      ≤ ∑ j, ((a * u j + b * v j : ℝ) : EReal) := Finset.sum_le_sum fun j _ => hterm j
    _ = ((a * ∑ j, u j + b * ∑ j, v j : ℝ) : EReal) := by
        rw [← t20a_coe_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (((a • (y1, t1) + b • (y2, t2)).2 : ℝ) : EReal) := by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        exact_mod_cast (by nlinarith [mul_le_mul_of_nonneg_left hs1 ha,
          mul_le_mul_of_nonneg_left hs2 hb] : a * ∑ j, u j + b * ∑ j, v j ≤ a * t1 + b * t2)

/-- No blocks: `[A, I]` is the identity and the value function is `f(b + Mz)`. -/
lemma t20a_zero {m : ℕ} (A : Matrix (Fin m) (Fin 0) ℤ) (f : SepConvexExt (0 + m))
    (b : Fin m → ℤ) (M : ℕ) : ConvexExtensibleOnExt (valueFn (augment A) f b M) Set.univ := by
  classical
  let x0 : (Fin m → ℤ) → Fin (0 + m) → ℤ := fun z j => (b + M • z) ⟨j.val, by omega⟩
  have hrow : ∀ (x : Fin (0 + m) → ℤ) (i : Fin m),
      ∑ j, augment A i j * x j = x ⟨i.val, by omega⟩ := by
    intro x i
    rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
    · simp [augment]
    · intro j _ hj
      have : j.val ≠ i.val := fun e => hj (Fin.ext e)
      simp [augment, this]
    · simp
  have hval : ∀ z, valueFn (augment A) f b M z = f.eval (castVec (x0 z)) := by
    intro z
    unfold valueFn
    have : {v | ∃ x : Fin (0 + m) → ℤ,
        (fun i => ∑ j, augment A i j * x j) = b + M • z ∧ v = f.eval (castVec x)} =
        {f.eval (castVec (x0 z))} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        congr 2
        funext j
        have := congrFun hx ⟨j.val, by omega⟩
        simp only [hrow] at this
        simp only [x0]; rw [← this]
      · rintro rfl
        refine ⟨x0 z, ?_, rfl⟩
        funext i; rw [hrow]
    rw [this, sInf_singleton]
  refine ⟨fun y => ∑ j : Fin (0 + m), f.coord j ((b ⟨j.val, by omega⟩ : ℝ) +
      (M : ℝ) * y ⟨j.val, by omega⟩), ?_, ?_⟩
  · exact t20a_epi f.coord f.no_bot f.convex_epi
      (fun j y => (b ⟨j.val, by omega⟩ : ℝ) + (M : ℝ) * y ⟨j.val, by omega⟩)
      (fun j y1 y2 a c hac => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (-(b ⟨j.val, by omega⟩ : ℝ)) * hac)
  · intro z _
    rw [hval]
    unfold SepConvexExt.eval
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [castVec, x0]

theorem solution : ∃ c : ℕ, ∀ r s delta : ℕ, ∃ M : ℕ,
    0 < M ∧ M ≤ 2 ^ ((c * (max r 1 + s) * max delta 1) ^ (max r 1 * (max r 1 + s))) ∧
    ∀ m n (A : Matrix (Fin m) (Fin n) ℤ), (⟨m, n, A⟩ : SizedMatrix) ∈ nfold r s delta →
      ∀ (f : SepConvexExt (n + m)) (b : Fin m → ℤ) (L : AffineSubspace ℝ (Fin m → ℝ)),
        Module.finrank ℝ L.direction = 1 →
        ConvexExtensibleOnExt (valueFn (augment A) f b M) {z | castVec z ∈ L} := by
  obtain ⟨c, hc⟩ := IDPDilation.nfold_line_convexity
  refine ⟨c, fun r s delta => ?_⟩
  obtain ⟨M, hM0, hMle, hconv⟩ := hc r s (max delta 1)
  refine ⟨M, hM0, hMle, fun m n A hA f b L hL => ?_⟩
  obtain ⟨k, width, B, D, hB, hD, er, ec, her1, her2, _hec, hAeq⟩ := hA
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have hn : n = 0 := by
      have := Fintype.card_congr ec; simpa [Fintype.card_sigma] using this.symm
    subst hn
    obtain ⟨F, hF, hFeq⟩ := t20a_zero A f b M
    exact ⟨F, hF, fun z _ => hFeq z (Set.mem_univ z)⟩
  · obtain ⟨σ, hmem⟩ := t20a_regroup r s delta hk width B D hB hD A er ec her1 her2 hAeq
    let g : SepConvexExt (n + m) :=
      ⟨fun j => f.coord (σ j), fun j x => f.no_bot _ x, fun j => f.convex_epi _⟩
    have heq : valueFn ((augment A).submatrix id σ) g b M = valueFn (augment A) f b M :=
      funext fun z => IDPDilation.value_column_permutation (augment A) f g σ (fun j x => rfl) b M z
    rw [← heq]
    exact hconv m (n + m) _ hmem g b L hL
