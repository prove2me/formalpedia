-- Prove2me | solution 1 for RobustLindbladLearn.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:41:22.363622+00:00
-- url     : https://prove2.me/submissions/e58ea2e8-a9a2-4ab7-9aba-547cd2aa082a

import Mathlib
import Definitions.hex_4e.hex_2c.Def_RobustLindbladLearn_Recovery

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

open LindbladTolerant.Testing RobustLindbladLearn

namespace RLL37
variable {n : ℕ}

lemma mem_support {P : Pauli n} {j : Fin n} : j ∈ support P ↔ P j ≠ 0 := by simp [support]

lemma support_addP (P A : Pauli n) : support (addP P A) = support P ∪ support A := by
  ext j
  simp only [mem_support, addP, Finset.mem_union]
  by_cases h : A j = 0 <;> simp [h]

lemma suppPair_addP (P Q A : Pauli n) :
    suppPair (addP P A) (addP Q A) = suppPair P Q ∪ support A := by
  simp only [suppPair, support_addP]; ext j; simp only [Finset.mem_union]; tauto

lemma support_eq_empty {P : Pauli n} : support P = ∅ ↔ P = 0 := by
  constructor
  · intro h; funext j
    by_contra hj
    have : j ∈ support P := mem_support.2 hj
    rw [h] at this; simp at this
  · rintro rfl; ext j; simp [mem_support]

lemma support_zero : support (0 : Pauli n) = ∅ := support_eq_empty.2 rfl

lemma addP_zero (P : Pauli n) : addP P 0 = P := by funext j; simp [addP]

lemma mem_extSet0 {k : ℕ} {P Q A : Pauli n} : A ∈ extSet0 k P Q ↔
    Disjoint (support A) (suppPair P Q) ∧ (suppPair P Q ∪ support A).card ≤ k := by
  simp [extSet0]

lemma mem_Iok {k : ℕ} {v : Pauli n × Pauli n} : v ∈ Iok n k ↔
    (suppPair v.1 v.2).Nonempty ∧ (suppPair v.1 v.2).card ≤ k := by
  simp only [Iok, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, h2⟩
    refine ⟨?_, h2⟩
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    apply h
    simp only [suppPair, Finset.union_eq_empty, support_eq_empty] at he
    exact Prod.ext he.1 he.2
  · rintro ⟨h, h2⟩
    refine ⟨?_, h2⟩
    rintro rfl
    simp [suppPair, support_zero] at h

lemma ext_mem {k : ℕ} {u : Fin n} {v : Pauli n × Pauli n} {A : Pauli n}
    (hv : v ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2)) (hA : A ∈ extSet0 k v.1 v.2) :
    (addP v.1 A, addP v.2 A) ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2) := by
  rw [Finset.mem_filter, mem_Iok] at hv ⊢
  rw [mem_extSet0] at hA
  simp only [suppPair_addP]
  exact ⟨⟨hv.1.1.mono Finset.subset_union_left, hA.2⟩, Finset.mem_union_left _ hv.2⟩

lemma ext_mem' {k : ℕ} {v : Pauli n × Pauli n} {A : Pauli n}
    (hv : v ∈ Iok n k) (hA : A ∈ extSet0 k v.1 v.2) :
    (addP v.1 A, addP v.2 A) ∈ Iok n k := by
  rw [mem_Iok] at hv ⊢
  rw [mem_extSet0] at hA
  simp only [suppPair_addP]
  exact ⟨hv.1.mono Finset.subset_union_left, hA.2⟩

lemma addP_cancel {P P' A : Pauli n} (h : addP P A = addP P' A)
    (d : ∀ j, A j ≠ 0 → P j = 0) (d' : ∀ j, A j ≠ 0 → P' j = 0) : P = P' := by
  funext j
  by_cases hj : A j = 0
  · have := congrFun h j
    simpa [addP, hj] using this
  · rw [d j hj, d' j hj]

/-- double counting -/
lemma dc (k : ℕ) (u : Fin n) (F : Pauli n × Pauli n → ℝ) (hF : ∀ w, 0 ≤ F w) :
    ∑ v ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2),
      ∑ A ∈ extSet0 k v.1 v.2, F (addP v.1 A, addP v.2 A)
    ≤ 2 ^ k * ∑ w ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2), F w := by
  set I := (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2) with hI
  rw [Finset.sum_sigma']
  let φ : (Σ _ : Pauli n × Pauli n, Pauli n) → (Pauli n × Pauli n) × Finset (Fin n) :=
    fun x => ((addP x.1.1 x.2, addP x.1.2 x.2), support x.2)
  let t := (I ×ˢ (Finset.univ : Finset (Finset (Fin n)))).filter
    (fun y => y.2 ⊆ suppPair y.1.1 y.1.2)
  have hinj : Set.InjOn φ (I.sigma fun v => extSet0 k v.1 v.2 : Finset _) := by
    rintro ⟨v, A⟩ hx ⟨v', A'⟩ hx' he
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, mem_extSet0] at hx hx'
    simp only [φ, Prod.mk.injEq] at he
    obtain ⟨⟨h1, h2⟩, h3⟩ := he
    have hAA : A = A' := by
      funext j
      by_cases hj : A j = 0
      · have : j ∉ support A' := by rw [← h3]; simp [mem_support, hj]
        rw [hj]; symm; simpa [mem_support] using this
      · have hj' : A' j ≠ 0 := by
          have : j ∈ support A' := by rw [← h3]; exact mem_support.2 hj
          exact mem_support.1 this
        have := congrFun h1 j
        simpa [addP, hj, hj'] using this
    subst hAA
    have dis : ∀ (w : Pauli n × Pauli n), Disjoint (support A) (suppPair w.1 w.2) →
        (∀ j, A j ≠ 0 → w.1 j = 0) ∧ (∀ j, A j ≠ 0 → w.2 j = 0) := by
      intro w hd
      rw [Finset.disjoint_left] at hd
      constructor
      · intro j hj
        have := hd (mem_support.2 hj)
        simp only [suppPair, Finset.mem_union, mem_support, not_or, not_not] at this
        exact this.1
      · intro j hj
        have := hd (mem_support.2 hj)
        simp only [suppPair, Finset.mem_union, mem_support, not_or, not_not] at this
        exact this.2
    have e1 := addP_cancel h1 (dis v hx.2.1).1 (dis v' hx'.2.1).1
    have e2 := addP_cancel h2 (dis v hx.2.1).2 (dis v' hx'.2.1).2
    have : v = v' := Prod.ext e1 e2
    subst this; rfl
  have hsub : (I.sigma fun v => extSet0 k v.1 v.2).image φ ⊆ t := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨⟨v, A⟩, hx, rfl⟩ := hy
    rw [Finset.mem_sigma] at hx
    simp only [t, φ, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    refine ⟨ext_mem hx.1 hx.2, ?_⟩
    rw [suppPair_addP]; exact Finset.subset_union_right
  calc ∑ x ∈ I.sigma fun v => extSet0 k v.1 v.2, F (addP x.1.1 x.2, addP x.1.2 x.2)
      = ∑ y ∈ (I.sigma fun v => extSet0 k v.1 v.2).image φ, F y.1 :=
        (Finset.sum_image (f := fun y : (Pauli n × Pauli n) × Finset (Fin n) => F y.1) hinj).symm
    _ ≤ ∑ y ∈ t, F y.1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hF _)
    _ = ∑ w ∈ I, ∑ T ∈ (suppPair w.1 w.2).powerset, F w := by
        rw [Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro w _
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext T; simp
    _ ≤ 2 ^ k * ∑ w ∈ I, F w := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro w hw
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
        push_cast
        apply mul_le_mul_of_nonneg_right _ (hF w)
        have hc : (suppPair w.1 w.2).card ≤ k := by
          rw [hI, Finset.mem_filter, mem_Iok] at hw; exact hw.1.2
        exact pow_le_pow_right₀ (by norm_num) hc

lemma dc2 (k : ℕ) (u : Fin n) (F G : Pauli n × Pauli n → ℝ) (hF : ∀ w, 0 ≤ F w)
    (hG : ∀ w, 0 ≤ G w)
    (h : ∀ w ∈ Iok n k, F w ≤ ∑ B ∈ extSet0 k w.1 w.2, G (addP w.1 B, addP w.2 B)) :
    ∑ v ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2),
      ∑ A ∈ extSet0 k v.1 v.2, F (addP v.1 A, addP v.2 A)
    ≤ 4 ^ k * ∑ w ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2), G w := by
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  calc _ ≤ 2 ^ k * ∑ w ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2), F w := dc k u F hF
    _ ≤ 2 ^ k * ∑ w ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2),
          ∑ B ∈ extSet0 k w.1 w.2, G (addP w.1 B, addP w.2 B) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro w hw
        exact h w (Finset.mem_filter.1 hw).1
    _ ≤ 2 ^ k * (2 ^ k * ∑ w ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2), G w) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact dc k u G hG
    _ = _ := by rw [h4]; ring

lemma sumG (k : ℕ) (χ : Arr n) (τ : ℝ) (hτ : 0 < τ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : Fin n) :
    ∑ w ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2),
      (if τ < ‖χ w.1 w.2‖ then a else b * ‖χ w.1 w.2‖) ≤ a * rT k χ τ + b * betaT k χ τ := by
  rw [Finset.sum_ite]
  apply add_le_add
  · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ ha
    calc ((((Iok n k).filter (fun v => u ∈ suppPair v.1 v.2)).filter
            (fun w => τ < ‖χ w.1 w.2‖)).card : ℝ)
        = ∑ w ∈ ((Iok n k).filter (fun v => u ∈ suppPair v.1 v.2)).filter
            (fun w => τ < ‖χ w.1 w.2‖), (1 : ℝ) := by simp
      _ ≤ ∑ w ∈ ((Iok n k).filter (fun v => u ∈ suppPair v.1 v.2)).filter
            (fun w => τ < ‖χ w.1 w.2‖), min 1 (‖χ w.1 w.2‖ ^ 2 / τ ^ 2) := by
          apply Finset.sum_le_sum
          intro w hw
          have hw2 := (Finset.mem_filter.1 hw).2
          apply le_min le_rfl
          rw [one_le_div (by positivity)]
          exact pow_le_pow_left₀ hτ.le hw2.le 2
      _ ≤ ∑ w ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2),
            min 1 (‖χ w.1 w.2‖ ^ 2 / τ ^ 2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro w _ _
          exact le_min zero_le_one (by positivity)
      _ ≤ ⨆ u : Fin n, ∑ v ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2),
            min 1 (‖χ v.1 v.2‖ ^ 2 / τ ^ 2) :=
          le_ciSup (f := fun u : Fin n => ∑ v ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2),
            min 1 (‖χ v.1 v.2‖ ^ 2 / τ ^ 2)) (Set.finite_range _).bddAbove u
      _ ≤ rT k χ τ := le_max_right _ _
  · rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hb
    have : ((Iok n k).filter (fun v => u ∈ suppPair v.1 v.2)).filter
        (fun w => ¬ τ < ‖χ w.1 w.2‖) =
        ((Iok n k) \ OmegaT k χ τ).filter (fun v => u ∈ suppPair v.1 v.2) := by
      ext w; simp only [OmegaT, Finset.mem_filter, Finset.mem_sdiff]; tauto
    rw [this]
    unfold betaT
    exact le_ciSup_of_le (Set.finite_range _).bddAbove u le_rfl

def restr (C : Pauli n) (T : Finset (Fin n)) : Pauli n := fun j => if j ∈ T then C j else 0
def restr2 (C : Pauli n) (T : Finset (Fin n)) : Pauli n := fun j => if j ∈ T then 0 else C j

lemma addP_assoc (P A B : Pauli n) : addP (addP P A) B = addP P (addP A B) := by
  funext j; simp only [addP]; by_cases h : B j = 0 <;> simp [h]

lemma support_restr {C : Pauli n} {T : Finset (Fin n)} (h : T ⊆ support C) :
    support (restr C T) = T := by
  ext j; simp only [mem_support, restr]
  by_cases hj : j ∈ T
  · simpa [hj] using mem_support.1 (h hj)
  · simp [hj]

lemma support_restr2 (C : Pauli n) (T : Finset (Fin n)) :
    support (restr2 C T) = support C \ T := by
  ext j; simp only [mem_support, restr2, Finset.mem_sdiff]
  by_cases hj : j ∈ T <;> simp [hj]

lemma powsum (s : Finset (Fin n)) :
    (∑ m ∈ s.powerset, (-1 : ℂ) ^ m.card) = if s = ∅ then 1 else 0 := by
  have := congrArg (Int.cast : ℤ → ℂ) (Finset.sum_powerset_neg_one_pow_card (x := s))
  push_cast at this
  simpa using this

lemma Zinv_Zmap (k : ℕ) (χ : Arr n) (P Q : Pauli n) (hPQ : (suppPair P Q).card ≤ k) :
    Zinv k (Zmap k χ) P Q = χ P Q := by
  have key : Zinv k (Zmap k χ) P Q =
      ∑ C ∈ extSet0 k P Q, ∑ T ∈ (support C).powerset,
        (-1 : ℂ) ^ T.card * χ (addP P C) (addP Q C) := by
    simp only [Zinv, Zmap, Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij'
      (i := fun (x : Σ _ : Pauli n, Pauli n) _ =>
        (⟨addP x.1 x.2, support x.1⟩ : Σ _ : Pauli n, Finset (Fin n)))
      (j := fun (y : Σ _ : Pauli n, Finset (Fin n)) _ =>
        (⟨restr y.1 y.2, restr2 y.1 y.2⟩ : Σ _ : Pauli n, Pauli n)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨A, B⟩ hx
      simp only [Finset.mem_sigma, mem_extSet0, suppPair_addP, Finset.mem_powerset,
        support_addP] at hx ⊢
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
      rw [Finset.disjoint_union_right] at h3
      refine ⟨⟨Finset.disjoint_union_left.2 ⟨h1, h3.1⟩, ?_⟩, Finset.subset_union_left⟩
      rwa [← Finset.union_assoc]
    · rintro ⟨C, T⟩ hy
      simp only [Finset.mem_sigma, mem_extSet0, suppPair_addP, Finset.mem_powerset] at hy ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hy
      rw [support_restr h3, support_restr2]
      refine ⟨⟨Finset.disjoint_of_subset_left h3 h1, ?_⟩, ?_, ?_⟩
      · exact le_trans (Finset.card_le_card (Finset.union_subset_union_right h3)) h2
      · rw [Finset.disjoint_union_right]
        exact ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset h1, Finset.sdiff_disjoint⟩
      · refine le_trans (Finset.card_le_card ?_) h2
        intro j hj
        simp only [Finset.mem_union, Finset.mem_sdiff] at hj ⊢
        rcases hj with (hj | hj) | hj
        · exact Or.inl hj
        · exact Or.inr (h3 hj)
        · exact Or.inr hj.1
    · rintro ⟨A, B⟩ hx
      simp only [Finset.mem_sigma, mem_extSet0, suppPair_addP] at hx
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
      rw [Finset.disjoint_union_right] at h3
      obtain ⟨_, h3b⟩ := h3
      rw [Finset.disjoint_left] at h3b
      have hB : ∀ j, A j ≠ 0 → B j = 0 := by
        intro j hj
        by_contra hb
        exact h3b (mem_support.2 hb) (mem_support.2 hj)
      have e1 : restr (addP A B) (support A) = A := by
        funext j
        simp only [restr, mem_support, addP]
        by_cases hj : A j = 0
        · simp [hj]
        · simp [hj, hB j hj]
      have e2 : restr2 (addP A B) (support A) = B := by
        funext j
        simp only [restr2, mem_support, addP]
        by_cases hj : A j = 0
        · by_cases hb : B j = 0 <;> simp [hj, hb]
        · simp [hj, hB j hj]
      simp only [e1, e2]
    · rintro ⟨C, T⟩ hy
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hy
      have e1 : addP (restr C T) (restr2 C T) = C := by
        funext j
        simp only [restr, restr2, addP]
        by_cases hj : j ∈ T
        · simp [hj]
        · by_cases hc : C j = 0 <;> simp [hj, hc]
      simp only [e1, support_restr hy.2]
    · rintro ⟨A, B⟩ hx
      simp only [addP_assoc, weight]
  rw [key]
  have h0 : (0 : Pauli n) ∈ extSet0 k P Q := by
    rw [mem_extSet0, support_zero]; simpa using hPQ
  rw [Finset.sum_eq_single_of_mem 0 h0]
  · simp [support_zero, addP_zero]
  · intro C _ hC
    rw [← Finset.sum_mul, powsum, if_neg (by rw [support_eq_empty]; exact hC), zero_mul]

end RLL37

namespace RLL37
variable {n : ℕ}

lemma suppPair_zero_right (P : Pauli n) : suppPair P 0 = support P := by
  simp [suppPair, support_zero]
lemma suppPair_zero_left (P : Pauli n) : suppPair 0 P = support P := by
  simp [suppPair, support_zero]

lemma suppPair_comm (P Q : Pauli n) : suppPair P Q = suppPair Q P := by
  simp [suppPair, Finset.union_comm]

lemma mem_Gj {k : ℕ} {j : Fin n} {v : Pauli n × Pauli n} :
    v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2) ↔
      (v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ (suppPair v.1 v.2).card ≤ k) ∧ j ∈ suppPair v.1 v.2 := by
  simp [GIdx]

lemma swapG (k : ℕ) (j : Fin n) (a : Pauli n × Pauli n → ℝ) :
    ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2), a (v.2, v.1) =
      ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2), a v := by
  have hm : ∀ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2),
      (v.2, v.1) ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2) := by
    intro v hv
    rw [mem_Gj] at hv ⊢
    refine ⟨⟨hv.1.2.1, hv.1.1, ?_⟩, ?_⟩
    · show (suppPair v.2 v.1).card ≤ k
      rw [suppPair_comm]; exact hv.1.2.2
    · show j ∈ suppPair v.2 v.1
      rw [suppPair_comm]; exact hv.2
  exact Finset.sum_nbij' (fun v => (v.2, v.1)) (fun v => (v.2, v.1)) hm hm
    (fun v _ => rfl) (fun v _ => rfl) (fun v _ => rfl)

lemma split (k : ℕ) (j : Fin n) (a : Pauli n × Pauli n → ℝ) (ha : ∀ v, 0 ≤ a v) :
    ∑ P ∈ (hIdx n k).filter (fun P => j ∈ support P), (a (P, 0) + a (0, P)) +
      ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2), a v ≤
    ∑ v ∈ (Iok n k).filter (fun v => j ∈ suppPair v.1 v.2), a v := by
  set H := (hIdx n k).filter (fun P => j ∈ support P) with hH
  set G := (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2) with hG
  have h1 : ∑ P ∈ H, a (P, 0) = ∑ v ∈ H.image (fun P => (P, (0 : Pauli n))), a v :=
    (Finset.sum_image (by intro x _ y _ h; exact (Prod.mk.inj h).1)).symm
  have h2 : ∑ P ∈ H, a (0, P) = ∑ v ∈ H.image (fun P => ((0 : Pauli n), P)), a v :=
    (Finset.sum_image (by intro x _ y _ h; exact (Prod.mk.inj h).2)).symm
  have mH : ∀ P, P ∈ H ↔ (P ≠ 0 ∧ weight P ≤ k) ∧ j ∈ support P := by
    intro P; simp [hH, hIdx]
  have d12 : Disjoint (H.image (fun P => (P, (0 : Pauli n))))
      (H.image (fun P => ((0 : Pauli n), P))) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [Finset.mem_image] at hv hv'
    obtain ⟨P, hP, rfl⟩ := hv
    obtain ⟨P', hP', he⟩ := hv'
    exact ((mH P).1 hP).1.1 (Prod.mk.inj he).1.symm
  have d3 : Disjoint (H.image (fun P => (P, (0 : Pauli n))) ∪
      H.image (fun P => ((0 : Pauli n), P))) G := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [hG, GIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hv
    rcases hv with ⟨P, _, rfl⟩ | ⟨P, _, rfl⟩
    · exact hv'.1.2.1 rfl
    · exact hv'.1.1 rfl
  rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_union d12, ← Finset.sum_union d3]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ha _)
  intro v hv
  rw [Finset.mem_filter, mem_Iok]
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hv
  rcases hv with (⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩) | hv
  · rw [mH] at hP
    simp only [suppPair_zero_right]
    exact ⟨⟨⟨j, hP.2⟩, hP.1.2⟩, hP.2⟩
  · rw [mH] at hP
    simp only [suppPair_zero_left]
    exact ⟨⟨⟨j, hP.2⟩, hP.1.2⟩, hP.2⟩
  · simp only [hG, GIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨⟨⟨j, hv.2⟩, hv.1.2.2⟩, hv.2⟩

lemma cast_sup_le (f : Fin n → ℕ) (B : ℝ) (hB : 0 ≤ B) (h : ∀ j, (f j : ℝ) ≤ B) :
    ((Finset.univ.sup f : ℕ) : ℝ) ≤ B := by
  apply Finset.sup_induction (p := fun m : ℕ => (m : ℝ) ≤ B)
  · simpa using hB
  · intro a ha b hb
    rcases le_total a b with h' | h'
    · rw [sup_of_le_right h']; exact hb
    · rw [sup_of_le_left h']; exact ha
  · intro j _; exact h j

lemma err_bound (k : ℕ) (χ : Arr n) (ν : ℝ) (yh : Arr n) (v : Pauli n × Pauli n)
    (hv : v ∈ Iok n k) :
    ‖thrInvChi k ν yh v.1 v.2 - χ v.1 v.2‖ ≤ ∑ A ∈ extSet0 k v.1 v.2,
      ‖thresh ν yh (addP v.1 A) (addP v.2 A) - Zmap k χ (addP v.1 A) (addP v.2 A)‖ := by
  have hc := (mem_Iok.1 hv).2
  have e1 : thrInvChi k ν yh v.1 v.2 = Zinv k (thresh ν yh) v.1 v.2 := if_pos hv
  rw [← Zinv_Zmap k χ v.1 v.2 hc, e1]
  unfold Zinv
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro A _
  rw [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

lemma y_facts (k : ℕ) (χ : Arr n) (ν : ℝ) (yh : Arr n) (w : Pauli n × Pauli n)
    (hw : ‖yh w.1 w.2 - Zmap k χ w.1 w.2‖ ≤ ν) :
    ‖thresh ν yh w.1 w.2 - Zmap k χ w.1 w.2‖ ≤ 3 * ν ∧
    ‖thresh ν yh w.1 w.2 - Zmap k χ w.1 w.2‖ ≤ ‖Zmap k χ w.1 w.2‖ ∧
    (thresh ν yh w.1 w.2 ≠ 0 → ν < ‖Zmap k χ w.1 w.2‖) := by
  have t1 : ‖yh w.1 w.2‖ ≤ ‖yh w.1 w.2 - Zmap k χ w.1 w.2‖ + ‖Zmap k χ w.1 w.2‖ := by
    simpa using norm_add_le (yh w.1 w.2 - Zmap k χ w.1 w.2) (Zmap k χ w.1 w.2)
  have t2 : ‖Zmap k χ w.1 w.2‖ ≤ ‖yh w.1 w.2 - Zmap k χ w.1 w.2‖ + ‖yh w.1 w.2‖ := by
    have := norm_sub_le (yh w.1 w.2) (yh w.1 w.2 - Zmap k χ w.1 w.2)
    rw [sub_sub_cancel] at this; linarith
  have hν0 : 0 ≤ ν := le_trans (norm_nonneg _) hw
  by_cases h : 2 * ν < ‖yh w.1 w.2‖
  · have e : thresh ν yh w.1 w.2 = yh w.1 w.2 := if_pos h
    rw [e]
    exact ⟨by linarith, by linarith, fun _ => by linarith⟩
  · have e : thresh ν yh w.1 w.2 = 0 := if_neg h
    rw [e, zero_sub, norm_neg]
    exact ⟨by linarith, le_rfl, fun h0 => absurd rfl h0⟩

lemma d_bound (k : ℕ) (χ : Arr n) (ν : ℝ) (hν : 0 < ν) (yh : Arr n) (τ : ℝ)
    (w : Pauli n × Pauli n) (hw : ‖yh w.1 w.2 - Zmap k χ w.1 w.2‖ ≤ ν) :
    ‖thresh ν yh w.1 w.2 - Zmap k χ w.1 w.2‖ ≤ ∑ B ∈ extSet0 k w.1 w.2,
      (if τ < ‖χ (addP w.1 B) (addP w.2 B)‖ then 3 * ν
        else 1 * ‖χ (addP w.1 B) (addP w.2 B)‖) := by
  obtain ⟨f1, f2, _⟩ := y_facts k χ ν yh w hw
  have hnn : ∀ B ∈ extSet0 k w.1 w.2, 0 ≤ (if τ < ‖χ (addP w.1 B) (addP w.2 B)‖ then 3 * ν
        else 1 * ‖χ (addP w.1 B) (addP w.2 B)‖) := by
    intro B _; split_ifs <;> positivity
  by_cases hex : ∃ B ∈ extSet0 k w.1 w.2, τ < ‖χ (addP w.1 B) (addP w.2 B)‖
  · obtain ⟨B, hB, hB2⟩ := hex
    refine f1.trans (le_trans ?_ (Finset.single_le_sum hnn hB))
    rw [if_pos hB2]
  · push_neg at hex
    refine f2.trans ?_
    have : Zmap k χ w.1 w.2 = ∑ B ∈ extSet0 k w.1 w.2, χ (addP w.1 B) (addP w.2 B) := rfl
    rw [this]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro B hB
    rw [if_neg (not_lt.2 (hex B hB)), one_mul]

lemma c_bound (k : ℕ) (χ : Arr n) (ν : ℝ) (hν : 0 < ν) (yh : Arr n) (τ : ℝ)
    (w : Pauli n × Pauli n) (hw : ‖yh w.1 w.2 - Zmap k χ w.1 w.2‖ ≤ ν) :
    (if thresh ν yh w.1 w.2 ≠ 0 then (1 : ℝ) else 0) ≤ ∑ B ∈ extSet0 k w.1 w.2,
      (if τ < ‖χ (addP w.1 B) (addP w.2 B)‖ then 1
        else (1 / ν) * ‖χ (addP w.1 B) (addP w.2 B)‖) := by
  obtain ⟨_, _, f3⟩ := y_facts k χ ν yh w hw
  have hnn : ∀ B ∈ extSet0 k w.1 w.2, 0 ≤ (if τ < ‖χ (addP w.1 B) (addP w.2 B)‖ then (1 : ℝ)
        else (1 / ν) * ‖χ (addP w.1 B) (addP w.2 B)‖) := by
    intro B _; split_ifs <;> positivity
  by_cases h0 : thresh ν yh w.1 w.2 ≠ 0
  · rw [if_pos h0]
    have hy := f3 h0
    by_cases hex : ∃ B ∈ extSet0 k w.1 w.2, τ < ‖χ (addP w.1 B) (addP w.2 B)‖
    · obtain ⟨B, hB, hB2⟩ := hex
      refine le_trans ?_ (Finset.single_le_sum hnn hB)
      rw [if_pos hB2]
    · push_neg at hex
      have e : ∑ B ∈ extSet0 k w.1 w.2, (if τ < ‖χ (addP w.1 B) (addP w.2 B)‖ then (1 : ℝ)
          else (1 / ν) * ‖χ (addP w.1 B) (addP w.2 B)‖) =
          (1 / ν) * ∑ B ∈ extSet0 k w.1 w.2, ‖χ (addP w.1 B) (addP w.2 B)‖ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro B hB
        rw [if_neg (not_lt.2 (hex B hB))]
      rw [e]
      have : Zmap k χ w.1 w.2 = ∑ B ∈ extSet0 k w.1 w.2, χ (addP w.1 B) (addP w.2 B) := rfl
      have h2 : ‖Zmap k χ w.1 w.2‖ ≤ ∑ B ∈ extSet0 k w.1 w.2, ‖χ (addP w.1 B) (addP w.2 B)‖ := by
        rw [this]; exact norm_sum_le _ _
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hν]
      linarith
  · rw [if_neg h0]
    exact Finset.sum_nonneg hnn

noncomputable def dF (k : ℕ) (ν : ℝ) (yh χ : Arr n) : Pauli n × Pauli n → ℝ :=
  fun w => ‖thresh ν yh w.1 w.2 - Zmap k χ w.1 w.2‖
noncomputable def gF (χ : Arr n) (τ a b : ℝ) : Pauli n × Pauli n → ℝ :=
  fun w => if τ < ‖χ w.1 w.2‖ then a else b * ‖χ w.1 w.2‖
noncomputable def cF (ν : ℝ) (yh : Arr n) : Pauli n × Pauli n → ℝ :=
  fun w => if thresh ν yh w.1 w.2 ≠ 0 then (1 : ℝ) else 0

lemma gF_nonneg (χ : Arr n) (τ a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (w : Pauli n × Pauli n) :
    0 ≤ gF χ τ a b w := by
  unfold gF; split_ifs
  · exact ha
  · exact mul_nonneg hb (norm_nonneg _)

lemma cF_nonneg (ν : ℝ) (yh : Arr n) (w : Pauli n × Pauli n) : 0 ≤ cF ν yh w := by
  unfold cF; split_ifs <;> norm_num

lemma nz_bound (k : ℕ) (ν : ℝ) (yh : Arr n) (v : Pauli n × Pauli n) (hv' : v ∈ Iok n k) :
    (if thrInvChi k ν yh v.1 v.2 ≠ 0 then (1 : ℝ) else 0) ≤
      ∑ A ∈ extSet0 k v.1 v.2, cF ν yh (addP v.1 A, addP v.2 A) := by
  have hnn : ∀ A ∈ extSet0 k v.1 v.2, 0 ≤ cF ν yh (addP v.1 A, addP v.2 A) :=
    fun A _ => cF_nonneg _ _ _
  by_cases h0 : thrInvChi k ν yh v.1 v.2 ≠ 0
  · rw [if_pos h0]
    have e1 : thrInvChi k ν yh v.1 v.2 = Zinv k (thresh ν yh) v.1 v.2 := if_pos hv'
    rw [e1] at h0
    obtain ⟨A, hA, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    refine le_trans ?_ (Finset.single_le_sum hnn hA)
    have : cF ν yh (addP v.1 A, addP v.2 A) = 1 := if_pos (right_ne_zero_of_mul hne)
    rw [this]
  · rw [if_neg h0]; exact Finset.sum_nonneg hnn

lemma site1 (k : ℕ) (χ : Arr n) (ν : ℝ) (hν : 0 < ν) (yh : Arr n)
    (hy : ∀ v ∈ Iok n k, ‖yh v.1 v.2 - Zmap k χ v.1 v.2‖ ≤ ν) (τ : ℝ) (hτ : 0 < τ) (u : Fin n) :
    ∑ v ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2),
      ‖thrInvChi k ν yh v.1 v.2 - χ v.1 v.2‖ ≤
        3 * 4 ^ k * rT k χ τ * ν + 4 ^ k * betaT k χ τ := by
  have s1 : ∑ v ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2),
      ‖thrInvChi k ν yh v.1 v.2 - χ v.1 v.2‖ ≤
      ∑ v ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2), ∑ A ∈ extSet0 k v.1 v.2,
        dF k ν yh χ (addP v.1 A, addP v.2 A) :=
    Finset.sum_le_sum (fun v hv => err_bound k χ ν yh v (Finset.mem_filter.1 hv).1)
  have s2 := dc2 k u (dF k ν yh χ) (gF χ τ (3 * ν) 1) (fun _ => norm_nonneg _)
    (gF_nonneg χ τ _ _ (by positivity) zero_le_one)
    (fun w hw => d_bound k χ ν hν yh τ w (hy w hw))
  have s3 : ∑ w ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2), gF χ τ (3 * ν) 1 w ≤
      3 * ν * rT k χ τ + 1 * betaT k χ τ := sumG k χ τ hτ _ _ (by positivity) zero_le_one u
  have h4 : (0 : ℝ) ≤ 4 ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left s3 h4]

lemma site2 (k : ℕ) (χ : Arr n) (ν : ℝ) (hν : 0 < ν) (yh : Arr n)
    (hy : ∀ v ∈ Iok n k, ‖yh v.1 v.2 - Zmap k χ v.1 v.2‖ ≤ ν) (τ : ℝ) (hτ : 0 < τ) (u : Fin n) :
    ∑ v ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2),
      (if thrInvChi k ν yh v.1 v.2 ≠ 0 then (1 : ℝ) else 0) ≤
        4 ^ k * (rT k χ τ + betaT k χ τ / ν) := by
  have s1 : ∑ v ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2),
      (if thrInvChi k ν yh v.1 v.2 ≠ 0 then (1 : ℝ) else 0) ≤
      ∑ v ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2), ∑ A ∈ extSet0 k v.1 v.2,
        cF ν yh (addP v.1 A, addP v.2 A) :=
    Finset.sum_le_sum (fun v hv => nz_bound k ν yh v (Finset.mem_filter.1 hv).1)
  have s2 := dc2 k u (cF ν yh) (gF χ τ 1 (1 / ν)) (cF_nonneg _ _)
    (gF_nonneg χ τ _ _ zero_le_one (by positivity))
    (fun w hw => c_bound k χ ν hν yh τ w (hy w hw))
  have s3 : ∑ w ∈ (Iok n k).filter (fun v => u ∈ suppPair v.1 v.2), gF χ τ 1 (1 / ν) w ≤
      1 * rT k χ τ + (1 / ν) * betaT k χ τ := sumG k χ τ hτ _ _ zero_le_one (by positivity) u
  have h4 : (0 : ℝ) ≤ 4 ^ k := by positivity
  have h5 := mul_le_mul_of_nonneg_left s3 h4
  have h6 : (4 : ℝ) ^ k * (1 * rT k χ τ + (1 / ν) * betaT k χ τ) =
      4 ^ k * (rT k χ τ + betaT k χ τ / ν) := by ring
  linarith

end RLL37

open RLL37

theorem solution (n k : ℕ) (χ : Arr n) (ν : ℝ) (hν : 0 < ν) (yh : Arr n)
    (hy : ∀ v ∈ Iok n k, ‖yh v.1 v.2 - Zmap k χ v.1 v.2‖ ≤ ν) (τ : ℝ) (hτ : 0 < τ) :
    locNormChi k (thrInvChi k ν yh - χ) ≤
        3 * 4 ^ k * rT k χ τ * ν + 4 ^ k * betaT k χ τ ∧
    (degChi k (thrInvChi k ν yh) : ℝ) ≤ 4 ^ k * (rT k χ τ + betaT k χ τ / ν) ∧
    ((∀ P ∈ hIdx n k, ((extract χ).1 P).im = 0) →
      (∀ v ∈ GIdx n k, (extract χ).2 v.2 v.1 = star ((extract χ).2 v.1 v.2)) →
      locNorm k (dblH ((thrInvert k ν yh).2 - extract χ)) ≤
          3 * 4 ^ k * rT k χ τ * ν + 4 ^ k * betaT k χ τ ∧
      (cdeg k (thrInvert k ν yh).2 : ℝ) ≤ 2 * 4 ^ k * (rT k χ τ + betaT k χ τ / ν)) := by
  have hr : 1 ≤ rT k χ τ := le_max_left _ _
  have hb : 0 ≤ betaT k χ τ :=
    Real.iSup_nonneg (fun u => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hr0 : 0 ≤ rT k χ τ := le_trans zero_le_one hr
  have hB1n : 0 ≤ 3 * 4 ^ k * rT k χ τ * ν + 4 ^ k * betaT k χ τ := by positivity
  have hB2n : 0 ≤ (4 : ℝ) ^ k * (rT k χ τ + betaT k χ τ / ν) := by positivity
  have site1 := RLL37.site1 k χ ν hν yh hy τ hτ
  have site2 := RLL37.site2 k χ ν hν yh hy τ hτ
  refine ⟨?_, ?_, fun hre hherm => ⟨?_, ?_⟩⟩
  · exact Real.iSup_le (fun u => site1 u) hB1n
  · apply cast_sup_le _ _ hB2n
    intro j
    rw [← Finset.filter_filter, ← Finset.sum_boole]
    exact site2 j
  · apply Real.iSup_le _ hB1n
    intro j
    let a : Pauli n × Pauli n → ℝ := fun v => ‖thrInvChi k ν yh v.1 v.2 - χ v.1 v.2‖
    have hH : ∀ P ∈ (hIdx n k).filter (fun P => j ∈ support P),
        ‖(dblH ((thrInvert k ν yh).2 - extract χ)).1 P‖ ≤ a (P, 0) + a (0, P) := by
      intro P hP
      have hP' := (Finset.mem_filter.1 hP).1
      set hhat := (extract (thrInvChi k ν yh)).1 P with hhat_def
      set h0 := (extract χ).1 P with h0_def
      have hh : ((h0.re : ℝ) : ℂ) = h0 :=
        Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact (hre P hP').symm)
      have e : (dblH ((thrInvert k ν yh).2 - extract χ)).1 P =
          2 * (((hhat - h0).re : ℝ) : ℂ) := by
        rw [Complex.sub_re, Complex.ofReal_sub, hh]; rfl
      have e2 : hhat - h0 = (Complex.I / 2) *
          ((thrInvChi k ν yh P 0 - χ P 0) - (thrInvChi k ν yh 0 P - χ 0 P)) := by
        simp only [hhat_def, h0_def, extract]; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h3 : |(hhat - h0).re| ≤ ‖hhat - h0‖ := Complex.abs_re_le_norm _
      have h4 : ‖hhat - h0‖ = ‖(thrInvChi k ν yh P 0 - χ P 0) - (thrInvChi k ν yh 0 P - χ 0 P)‖ / 2 := by
        rw [e2, norm_mul]; simp; ring
      have h5 := norm_sub_le (thrInvChi k ν yh P 0 - χ P 0) (thrInvChi k ν yh 0 P - χ 0 P)
      have h6 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [h6]
      show _ ≤ ‖thrInvChi k ν yh P 0 - χ P 0‖ + ‖thrInvChi k ν yh 0 P - χ 0 P‖
      linarith
    have hGb : ∀ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2),
        ‖(dblH ((thrInvert k ν yh).2 - extract χ)).2 v.1 v.2‖ ≤ (a v + a (v.2, v.1)) / 2 := by
      intro v hv
      have hs : χ v.2 v.1 = star (χ v.1 v.2) := hherm v (Finset.mem_filter.1 hv).1
      have e : (dblH ((thrInvert k ν yh).2 - extract χ)).2 v.1 v.2 =
          ((thrInvChi k ν yh v.1 v.2 - χ v.1 v.2) +
            star (thrInvChi k ν yh v.2 v.1 - χ v.2 v.1)) / 2 := by
        rw [hs, star_sub, star_star]
        show (thrInvChi k ν yh v.1 v.2 + star (thrInvChi k ν yh v.2 v.1)) / 2 - χ v.1 v.2 = _
        ring
      rw [e, norm_div]
      have h6 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [h6]
      have := norm_add_le (thrInvChi k ν yh v.1 v.2 - χ v.1 v.2)
        (star (thrInvChi k ν yh v.2 v.1 - χ v.2 v.1))
      rw [norm_star] at this
      show _ ≤ (‖thrInvChi k ν yh v.1 v.2 - χ v.1 v.2‖ + ‖thrInvChi k ν yh v.2 v.1 - χ v.2 v.1‖) / 2
      linarith
    calc _ ≤ ∑ P ∈ (hIdx n k).filter (fun P => j ∈ support P), (a (P, 0) + a (0, P)) +
          ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2), (a v + a (v.2, v.1)) / 2 :=
          add_le_add (Finset.sum_le_sum hH) (Finset.sum_le_sum hGb)
      _ = ∑ P ∈ (hIdx n k).filter (fun P => j ∈ support P), (a (P, 0) + a (0, P)) +
          ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2), a v := by
          congr 1
          rw [← Finset.sum_div, Finset.sum_add_distrib, swapG]; ring
      _ ≤ ∑ v ∈ (Iok n k).filter (fun v => j ∈ suppPair v.1 v.2), a v :=
          split k j a (fun _ => norm_nonneg _)
      _ ≤ _ := site1 j
  · have hB3 : 0 ≤ 2 * (4 : ℝ) ^ k * (rT k χ τ + betaT k χ τ / ν) := by positivity
    apply cast_sup_le _ _ hB3
    intro j
    let b : Pauli n × Pauli n → ℝ := fun v => if thrInvChi k ν yh v.1 v.2 ≠ 0 then (1 : ℝ) else 0
    have hbn : ∀ v, 0 ≤ b v := fun v => by dsimp only [b]; split_ifs <;> norm_num
    have hH : ∀ P ∈ (hIdx n k).filter (fun P => j ∈ support P),
        (if (thrInvert k ν yh).2.1 P ≠ 0 then (1 : ℝ) else 0) ≤ b (P, 0) + b (0, P) := by
      intro P _
      by_cases h1 : thrInvChi k ν yh P 0 = 0
      · by_cases h2 : thrInvChi k ν yh 0 P = 0
        · have : (thrInvert k ν yh).2.1 P = 0 := by
            simp [thrInvert, realHerm, extract, h1, h2]
          rw [if_neg (not_not.2 this)]
          exact add_nonneg (hbn _) (hbn _)
        · have : b (0, P) = 1 := if_pos h2
          rw [this]; have := hbn (P, 0); split_ifs <;> linarith
      · have : b (P, 0) = 1 := if_pos h1
        rw [this]; have := hbn (0, P); split_ifs <;> linarith
    have hGb : ∀ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2),
        (if (thrInvert k ν yh).2.2 v.1 v.2 ≠ 0 then (1 : ℝ) else 0) ≤ b v + b (v.2, v.1) := by
      intro v _
      by_cases h1 : thrInvChi k ν yh v.1 v.2 = 0
      · by_cases h2 : thrInvChi k ν yh v.2 v.1 = 0
        · have : (thrInvert k ν yh).2.2 v.1 v.2 = 0 := by
            simp [thrInvert, realHerm, extract, h1, h2]
          rw [if_neg (not_not.2 this)]
          exact add_nonneg (hbn _) (hbn _)
        · have : b (v.2, v.1) = 1 := if_pos h2
          rw [this]; have := hbn v; split_ifs <;> linarith
      · have : b v = 1 := if_pos h1
        rw [this]; have := hbn (v.2, v.1); split_ifs <;> linarith
    have hsp := split k j b hbn
    have hGle : ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2), b v ≤
        ∑ v ∈ (Iok n k).filter (fun v => j ∈ suppPair v.1 v.2), b v := by
      refine le_trans ?_ hsp
      exact le_add_of_nonneg_left (Finset.sum_nonneg (fun P _ => add_nonneg (hbn _) (hbn _)))
    push_cast
    rw [← Finset.filter_filter, ← Finset.filter_filter, ← Finset.sum_boole, ← Finset.sum_boole]
    have s2 := site2 j
    calc _ ≤ ∑ P ∈ (hIdx n k).filter (fun P => j ∈ support P), (b (P, 0) + b (0, P)) +
          ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2), (b v + b (v.2, v.1)) :=
          add_le_add (Finset.sum_le_sum hH) (Finset.sum_le_sum hGb)
      _ = (∑ P ∈ (hIdx n k).filter (fun P => j ∈ support P), (b (P, 0) + b (0, P)) +
          ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2), b v) +
          ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2), b v := by
          have hsw : ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2), (b v + b (v.2, v.1)) =
              ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2), b v +
              ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2), b v := by
            rw [Finset.sum_add_distrib, swapG]
          rw [hsw]; ring
      _ ≤ _ := by
          have : ∑ v ∈ (Iok n k).filter (fun v => j ∈ suppPair v.1 v.2), b v ≤
              4 ^ k * (rT k χ τ + betaT k χ τ / ν) := s2
          linarith
