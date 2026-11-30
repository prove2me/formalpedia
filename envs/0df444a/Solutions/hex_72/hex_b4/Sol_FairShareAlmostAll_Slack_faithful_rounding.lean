-- Prove2me | solution 1 for FairShareAlmostAll.Slack.faithful_rounding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:53:46.384051+00:00
-- url     : https://prove2.me/submissions/f778bac1-b0e5-4cc8-941d-b6b937161159

import Mathlib
import Definitions.hex_87.hex_4d.Def_FairShareAlmostAll_Slack_FiniteAllocation

open FairShareAlmostAll.Slack

namespace FSAA_ROUND

noncomputable def phi (x : ℝ) (k : ℕ) : ℝ := min (max (x - k) 0) 1

lemma phi_nonneg (x : ℝ) (k : ℕ) : 0 ≤ phi x k := le_min (le_max_right _ _) zero_le_one

lemma phi_le_one (x : ℝ) (k : ℕ) : phi x k ≤ 1 := min_le_right _ _

lemma phi_mono {x y : ℝ} (h : x ≤ y) (k : ℕ) : phi x k ≤ phi y k := by
  unfold phi; exact min_le_min_right _ (max_le_max_right _ (by linarith))

lemma phi_eq_one {x : ℝ} {k : ℕ} (h : (k : ℝ) + 1 ≤ x) : phi x k = 1 := by
  unfold phi; rw [min_eq_right]; exact le_max_of_le_left (by linarith)

lemma phi_eq_zero {x : ℝ} {k : ℕ} (h : x ≤ k) : phi x k = 0 := by
  unfold phi; rw [max_eq_right (by linarith)]; simp

lemma phi_of_mem {x : ℝ} {k : ℕ} (h0 : (k : ℝ) ≤ x) (h1 : x ≤ k + 1) : phi x k = x - k := by
  unfold phi; rw [max_eq_left (by linarith), min_eq_left (by linarith)]

lemma sum_phi_big (N : ℕ) (x : ℝ) (hx : (N : ℝ) ≤ x) :
    ∑ k ∈ Finset.range N, phi x k = N := by
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
  · simp
  · intro k hk
    apply phi_eq_one
    have h1 := Finset.mem_range.mp hk
    have h2 : (k : ℝ) + 1 ≤ N := by exact_mod_cast h1
    linarith

lemma sum_phi (N : ℕ) (x : ℝ) (h0 : 0 ≤ x) (hN : x ≤ N) :
    ∑ k ∈ Finset.range N, phi x k = x := by
  induction N with
  | zero => simp at hN ⊢; linarith
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases hx : x ≤ N
    · rw [ih hx, phi_eq_zero hx, add_zero]
    · have hx' := (not_le.mp hx).le
      push_cast at hN
      rw [sum_phi_big N x hx', phi_of_mem hx' hN]; ring


noncomputable def push {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (D : FiniteLaw α) (F : α → β) : FiniteLaw β where
  weight b := ∑ a, if F a = b then D.weight a else 0
  nonneg b := Finset.sum_nonneg (fun a _ => by split_ifs <;> simp [D.nonneg a])
  total := by
    rw [Finset.sum_comm]
    simp [D.total]

lemma prob_push {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (D : FiniteLaw α) (F : α → β) (E : β → Prop) :
    probability (push D F) E = probability D (fun a => E (F a)) := by
  classical
  unfold probability push
  simp only
  have h1 : ∀ b, (if E b then ∑ a, (if F a = b then D.weight a else 0) else 0) =
      ∑ a, (if F a = b then (if E b then D.weight a else 0) else 0) := by
    intro b
    split_ifs with hb
    · rfl
    · symm; apply Finset.sum_eq_zero; intro a _; split_ifs <;> rfl
  rw [Finset.sum_congr rfl (fun b _ => h1 b), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_ite_eq]
  simp

lemma pos_push {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (D : FiniteLaw α) (F : α → β) (b : β) (h : 0 < (push D F).weight b) :
    ∃ a, F a = b ∧ 0 < D.weight a := by
  by_contra hne
  have : (push D F).weight b = 0 := by
    unfold push
    simp only
    apply Finset.sum_eq_zero
    intro a _
    split_ifs with hab
    · have := D.nonneg a
      by_contra h'
      exact hne ⟨a, hab, lt_of_le_of_ne this (Ne.symm h')⟩
    · rfl
  linarith

lemma sum_ite_unique {K : Type} [Fintype K] (P : K → Prop) [DecidablePred P]
    (huniq : ∀ k k', P k → P k' → k = k') (a : ℝ) [Decidable (∃ k, P k)] :
    ∑ k, (if P k then a else 0) = if ∃ k, P k then a else 0 := by
  split_ifs with hex
  · obtain ⟨k0, hk0⟩ := hex
    rw [Finset.sum_eq_single k0]
    · simp [hk0]
    · intro k _ hk
      have : ¬ P k := fun hp => hk (huniq k k0 hp hk0)
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro k _
    have : ¬ P k := fun hp => hex ⟨k, hp⟩
    simp [this]


section matching
variable {R U : Type} [Fintype R] [Fintype U] [DecidableEq R] [DecidableEq U]

noncomputable def padM (Z : R → U → ℝ) : Matrix (R ⊕ U) (R ⊕ U) ℝ :=
  Matrix.of fun a b =>
    match a, b with
    | Sum.inl r, Sum.inl r' => if r = r' then 1 - ∑ g, Z r g else 0
    | Sum.inl r, Sum.inr g => Z r g
    | Sum.inr g, Sum.inl r => Z r g
    | Sum.inr g, Sum.inr g' => if g = g' then 1 - ∑ r, Z r g else 0

@[simp] lemma padM_ll (Z : R → U → ℝ) (r r' : R) :
    padM Z (Sum.inl r) (Sum.inl r') = if r = r' then 1 - ∑ g, Z r g else 0 := rfl
@[simp] lemma padM_lr (Z : R → U → ℝ) (r : R) (g : U) :
    padM Z (Sum.inl r) (Sum.inr g) = Z r g := rfl
@[simp] lemma padM_rl (Z : R → U → ℝ) (r : R) (g : U) :
    padM Z (Sum.inr g) (Sum.inl r) = Z r g := rfl
@[simp] lemma padM_rr (Z : R → U → ℝ) (g g' : U) :
    padM Z (Sum.inr g) (Sum.inr g') = if g = g' then 1 - ∑ r, Z r g else 0 := rfl

lemma padM_mem (Z : R → U → ℝ) (hZ : ∀ r g, 0 ≤ Z r g) (hrow : ∀ r, ∑ g, Z r g ≤ 1)
    (hcol : ∀ g, ∑ r, Z r g ≤ 1) : padM Z ∈ doublyStochastic ℝ (R ⊕ U) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · rintro (r | g) (r' | g')
    · simp only [padM_ll]; split_ifs <;> linarith [hrow r]
    · simp [hZ]
    · simp [hZ]
    · simp only [padM_rr]; split_ifs <;> linarith [hcol g]
  · rintro (r | g)
    · rw [Fintype.sum_sum_type]; simp
    · rw [Fintype.sum_sum_type]; simp
  · rintro (r | g)
    · rw [Fintype.sum_sum_type]; simp
    · rw [Fintype.sum_sum_type]; simp

lemma matching (Z : R → U → ℝ) (hZ : ∀ r g, 0 ≤ Z r g) (hrow : ∀ r, ∑ g, Z r g ≤ 1)
    (hcol : ∀ g, ∑ r, Z r g ≤ 1) :
    ∃ w : Equiv.Perm (R ⊕ U) → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧
      (∀ r g, ∑ σ, (if σ (Sum.inl r) = Sum.inr g then w σ else 0) = Z r g) ∧
      (∀ σ, 0 < w σ → ∀ r g, σ (Sum.inl r) = Sum.inr g → 0 < Z r g) ∧
      (∀ σ, 0 < w σ → ∀ r, ∑ g, Z r g = 1 → ∃ g, σ (Sum.inl r) = Sum.inr g) := by
  obtain ⟨w, hw0, hw1, hw⟩ :=
    exists_eq_sum_perm_of_mem_doublyStochastic (padM_mem Z hZ hrow hcol)
  have hentry : ∀ a b, padM Z a b = ∑ σ, (if σ a = b then w σ else 0) := by
    intro a b
    rw [← hw, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro σ _
    simp [Equiv.toPEquiv_apply]
  have hpos : ∀ σ, 0 < w σ → ∀ a b, σ a = b → 0 < padM Z a b := by
    intro σ hσ a b hab
    rw [hentry]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun τ => if τ a = b then w τ else 0)
      (fun τ _ => by split_ifs <;> simp [hw0 τ]) (Finset.mem_univ σ))
    simp [hab, hσ]
  refine ⟨w, hw0, hw1, ?_, ?_, ?_⟩
  · intro r g
    rw [← padM_lr Z r g, hentry]
  · intro σ hσ r g h
    have := hpos σ hσ _ _ h
    simpa using this
  · intro σ hσ r hr
    rcases hσr : σ (Sum.inl r) with r' | g
    · have := hpos σ hσ _ _ hσr
      simp only [padM_ll] at this
      split_ifs at this <;> linarith
    · exact ⟨g, rfl⟩

end matching


section slots
set_option linter.unusedSectionVars false
variable {U : Type} [Fintype U] [DecidableEq U]

lemma exists_antitone_order (v : U → ℝ) :
    ∃ e : Fin (Fintype.card U) ≃ U, ∀ p q : Fin (Fintype.card U), p ≤ q → v (e q) ≤ v (e p) := by
  let e0 := (Fintype.equivFin U).symm
  let f : Fin (Fintype.card U) → ℝ := fun p => - v (e0 p)
  refine ⟨(Tuple.sort f).trans e0, fun p q hpq => ?_⟩
  have := Tuple.monotone_sort f hpq
  simp only [Function.comp, Equiv.trans_apply, f] at this ⊢
  linarith

noncomputable def Spre (e : Fin (Fintype.card U) ≃ U) (yi : U → ℝ) (p : ℕ) : ℝ :=
  ∑ q : Fin (Fintype.card U), if q.val < p then yi (e q) else 0

noncomputable def zslot (e : Fin (Fintype.card U) ≃ U) (yi : U → ℝ) (k : ℕ) (g : U) : ℝ :=
  phi (Spre e yi ((e.symm g).val + 1)) k - phi (Spre e yi (e.symm g).val) k

variable (e : Fin (Fintype.card U) ≃ U) (yi : U → ℝ)

lemma Spre_mono (hy : ∀ g, 0 ≤ yi g) {p p' : ℕ} (h : p ≤ p') : Spre e yi p ≤ Spre e yi p' := by
  unfold Spre
  apply Finset.sum_le_sum
  intro q _
  by_cases h1 : q.val < p
  · simp [h1, show q.val < p' by omega]
  · simp only [h1, if_false]; split_ifs <;> simp [hy]

lemma Spre_nonneg (hy : ∀ g, 0 ≤ yi g) (p : ℕ) : 0 ≤ Spre e yi p := by
  unfold Spre
  exact Finset.sum_nonneg (fun q _ => by split_ifs <;> simp [hy])

lemma Spre_le (hy : ∀ g, 0 ≤ yi g) (hy1 : ∀ g, yi g ≤ 1) (p : ℕ) :
    Spre e yi p ≤ Fintype.card U := by
  unfold Spre
  calc (∑ q : Fin (Fintype.card U), if q.val < p then yi (e q) else 0)
      ≤ ∑ _q : Fin (Fintype.card U), (1 : ℝ) := by
        apply Finset.sum_le_sum; intro q _; split_ifs <;> simp [hy1]
    _ = Fintype.card U := by simp

lemma Spre_succ (p : ℕ) (h : p < Fintype.card U) :
    Spre e yi (p + 1) = Spre e yi p + yi (e ⟨p, h⟩) := by
  unfold Spre
  have hs : ∑ q : Fin (Fintype.card U), (if q = ⟨p, h⟩ then yi (e q) else 0) = yi (e ⟨p, h⟩) := by
    simp
  rw [← hs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h2 : q = ⟨p, h⟩
  · subst h2; simp
  · have h3 : q.val ≠ p := fun h' => h2 (Fin.ext h')
    by_cases h1 : q.val < p
    · simp [h1, h2, show q.val < p + 1 by omega]
    · simp [h1, h2, show ¬ q.val < p + 1 by omega]

lemma Spre_zero : Spre e yi 0 = 0 := by simp [Spre]

lemma Spre_top : Spre e yi (Fintype.card U) = ∑ g, yi g := by
  unfold Spre
  simp only [Fin.is_lt, if_true]
  exact Equiv.sum_comp e yi

lemma Spre_pos_succ (g : U) :
    Spre e yi ((e.symm g).val + 1) = Spre e yi (e.symm g).val + yi g := by
  rw [Spre_succ e yi _ (e.symm g).isLt]
  simp

lemma zslot_nonneg (hy : ∀ g, 0 ≤ yi g) (k : ℕ) (g : U) : 0 ≤ zslot e yi k g := by
  unfold zslot
  have := phi_mono (Spre_mono e yi hy (Nat.le_succ (e.symm g).val)) k
  linarith

lemma zslot_sum_k (hy : ∀ g, 0 ≤ yi g) (hy1 : ∀ g, yi g ≤ 1) (g : U) :
    ∑ k ∈ Finset.range (Fintype.card U), zslot e yi k g = yi g := by
  unfold zslot
  rw [Finset.sum_sub_distrib, sum_phi _ _ (Spre_nonneg e yi hy _) (Spre_le e yi hy hy1 _),
    sum_phi _ _ (Spre_nonneg e yi hy _) (Spre_le e yi hy hy1 _), Spre_pos_succ]
  ring

lemma zslot_sum_g (k : ℕ) : ∑ g, zslot e yi k g = phi (∑ g, yi g) k := by
  rw [← Equiv.sum_comp e]
  unfold zslot
  simp only [Equiv.symm_apply_apply]
  rw [Fin.sum_univ_eq_sum_range (fun p => phi (Spre e yi (p + 1)) k - phi (Spre e yi p) k),
    Finset.sum_range_sub (fun p => phi (Spre e yi p) k), Spre_top, Spre_zero, phi_eq_zero (by positivity : (0:ℝ) ≤ k)]
  ring

lemma zslot_pos_y (k : ℕ) (g : U) (h : 0 < zslot e yi k g) : 0 < yi g := by
  by_contra hy
  have : yi g = 0 ∨ yi g < 0 := by
    rcases lt_trichotomy (yi g) 0 with h' | h' | h'
    · exact Or.inr h'
    · exact Or.inl h'
    · exact absurd h' hy
  unfold zslot at h
  rw [Spre_pos_succ] at h
  rcases this with h0 | h0
  · rw [h0, add_zero, sub_self] at h; exact lt_irrefl _ h
  · have := phi_mono (show Spre e yi (e.symm g).val + yi g ≤ Spre e yi (e.symm g).val by linarith) k
    linarith

lemma zslot_top (hy : ∀ g, 0 ≤ yi g) (hy1 : ∀ g, yi g ≤ 1) (g : U) :
    zslot e yi (Fintype.card U) g = 0 := by
  unfold zslot
  rw [phi_eq_zero (Spre_le e yi hy hy1 _), phi_eq_zero (Spre_le e yi hy hy1 _), sub_self]

lemma zslot_order (hy : ∀ g, 0 ≤ yi g) (v : U → ℝ)
    (hv : ∀ p q : Fin (Fintype.card U), p ≤ q → v (e q) ≤ v (e p))
    (k : ℕ) (g g' : U) (h1 : 0 < zslot e yi k g) (h2 : 0 < zslot e yi (k + 1) g') :
    v g' ≤ v g := by
  set a := (e.symm g).val with ha
  set b := (e.symm g').val with hb
  have hA : Spre e yi a < (k : ℝ) + 1 := by
    by_contra hc
    have hc' := not_lt.mp hc
    unfold zslot at h1
    rw [← ha, phi_eq_one hc', phi_eq_one (le_trans hc' (Spre_mono e yi hy (Nat.le_succ a)))] at h1
    linarith
  have hB : (k : ℝ) + 1 < Spre e yi (b + 1) := by
    by_contra hc
    have hc' : Spre e yi (b + 1) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; exact not_lt.mp hc
    unfold zslot at h2
    rw [← hb, phi_eq_zero hc', phi_eq_zero (le_trans (Spre_mono e yi hy (Nat.le_succ b)) hc')] at h2
    linarith
  have hab : a ≤ b := by
    by_contra hc
    have := Spre_mono e yi hy (show b + 1 ≤ a by omega)
    linarith
  have := hv (e.symm g) (e.symm g') (by rw [Fin.le_def]; exact hab)
  simpa using this

end slots

end FSAA_ROUND

open FSAA_ROUND in
theorem solution {J U : Type} [Fintype J] [Fintype U] [DecidableEq J] [DecidableEq U]
    (u : J → U → ℝ) (hu : ∀ i g, 0 ≤ u i g)
    (y : J → U → ℝ) (hy : FractionalAllocation y)
    (loss : J → ℝ) (hloss : ∀ i, 0 ≤ loss i)
    (hbound : ∀ i g, 0 < y i g → u i g ≤ loss i) :
    ∃ D : FiniteLaw (J → Finset U),
      (∀ i g, probability D (fun A => g ∈ A i) = y i g) ∧
      ∀ A, 0 < D.weight A → PartialAllocation A ∧
        ∀ i, (∀ g ∈ A i, 0 < y i g) ∧
          (∑ g, y i g * u i g) - loss i ≤ ∑ g ∈ A i, u i g := by
  classical
  obtain ⟨hy0, hycol⟩ := hy
  have hy1 : ∀ i g, y i g ≤ 1 := by
    intro i g
    exact le_trans (Finset.single_le_sum (f := fun j => y j g) (fun j _ => hy0 j g)
      (Finset.mem_univ i)) (hycol g)
  set N := Fintype.card U with hN
  choose e he using fun i => exists_antitone_order (u i)
  let Z : J × Fin N → U → ℝ := fun r g => zslot (e r.1) (y r.1) r.2.val g
  have hZ0 : ∀ r g, 0 ≤ Z r g := fun r g => zslot_nonneg _ _ (hy0 r.1) _ _
  have hZrow : ∀ r, ∑ g, Z r g = phi (∑ g, y r.1 g) r.2.val := fun r => zslot_sum_g _ _ _
  have hZcolk : ∀ i g, ∑ k : Fin N, Z (i, k) g = y i g := by
    intro i g
    rw [Fin.sum_univ_eq_sum_range (fun k => zslot (e i) (y i) k g) N]
    exact zslot_sum_k _ _ (hy0 i) (hy1 i) g
  have hZcol : ∀ g, ∑ r, Z r g ≤ 1 := by
    intro g
    rw [Fintype.sum_prod_type]
    simp only [hZcolk]
    exact hycol g
  obtain ⟨w, hw0, hw1, hwm, hwpos, hwfull⟩ :=
    matching Z hZ0 (fun r => by rw [hZrow]; exact phi_le_one _ _) hZcol
  let Dσ : FiniteLaw (Equiv.Perm ((J × Fin N) ⊕ U)) := ⟨w, hw0, hw1⟩
  let out : Equiv.Perm ((J × Fin N) ⊕ U) → J → Finset U := fun σ i =>
    Finset.univ.filter (fun g => ∃ k : Fin N, σ (Sum.inl (i, k)) = Sum.inr g)
  have huniq : ∀ (σ : Equiv.Perm ((J × Fin N) ⊕ U)) i g (k k' : Fin N),
      σ (Sum.inl (i, k)) = Sum.inr g → σ (Sum.inl (i, k')) = Sum.inr g → k = k' := by
    intro σ i g k k' h h'
    have := σ.injective (h.trans h'.symm)
    simp only [Sum.inl.injEq, Prod.mk.injEq] at this
    exact this.2
  refine ⟨push Dσ out, ?_, ?_⟩
  · intro i g
    rw [prob_push]
    unfold probability
    simp only [out, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hZcolk i g]
    simp only [← hwm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [sum_ite_unique (fun k : Fin N => σ (Sum.inl (i, k)) = Sum.inr g)
      (fun k k' h h' => huniq σ i g k k' h h')]
  · intro A hA
    obtain ⟨σ, rfl, hσ⟩ := pos_push Dσ out A hA
    have hσ' : 0 < w σ := hσ
    refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
    · intro i i' hii'
      rw [Finset.disjoint_left]
      intro g hg hg'
      simp only [out, Finset.mem_filter, Finset.mem_univ, true_and] at hg hg'
      obtain ⟨k, hk⟩ := hg
      obtain ⟨k', hk'⟩ := hg'
      have := σ.injective (hk.trans hk'.symm)
      simp only [Sum.inl.injEq, Prod.mk.injEq] at this
      exact hii' this.1
    · intro g hg
      simp only [out, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      obtain ⟨k, hk⟩ := hg
      exact zslot_pos_y _ _ _ _ (hwpos σ hσ' (i, k) g hk)
    · -- value bound
      let V : ℕ → ℝ := fun k => ∑ g, zslot (e i) (y i) k g * u i g
      have hV1 : ∑ g, y i g * u i g = ∑ k ∈ Finset.range N, V k := by
        simp only [V]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro g _
        rw [← Finset.sum_mul, zslot_sum_k _ _ (hy0 i) (hy1 i)]
      have hVN : V N = 0 := by
        show ∑ g, zslot (e i) (y i) (Fintype.card U) g * u i g = 0
        simp [zslot_top _ _ (hy0 i) (hy1 i)]
      have hV2 : ∑ k ∈ Finset.range N, V (k + 1) = ∑ g, y i g * u i g - V 0 := by
        have h1 := Finset.sum_range_succ' V N
        have h2 := Finset.sum_range_succ V N
        rw [hVN, add_zero] at h2
        rw [hV1]; linarith
      have hV0 : V 0 ≤ loss i := by
        calc V 0 ≤ ∑ g, zslot (e i) (y i) 0 g * loss i := by
              apply Finset.sum_le_sum
              intro g _
              rcases (zslot_nonneg (e i) (y i) (hy0 i) 0 g).lt_or_eq with hpos | hzero
              · exact mul_le_mul_of_nonneg_left (hbound i g (zslot_pos_y _ _ _ _ hpos)) hpos.le
              · rw [← hzero]; simp
          _ = phi (∑ g, y i g) 0 * loss i := by rw [← Finset.sum_mul, zslot_sum_g]
          _ ≤ loss i := by
              have := phi_le_one (∑ g, y i g) 0
              nlinarith [hloss i]
      let val : Fin N → ℝ := fun k => ∑ g, if σ (Sum.inl (i, k)) = Sum.inr g then u i g else 0
      have hval : ∀ k : Fin N, V (k.val + 1) ≤ val k := by
        intro k
        by_cases hfull : ∑ g, Z (i, k) g = 1
        · obtain ⟨g0, hg0⟩ := hwfull σ hσ' (i, k) hfull
          have hz0 : 0 < zslot (e i) (y i) k.val g0 := hwpos σ hσ' (i, k) g0 hg0
          have hvalk : val k = u i g0 := by
            simp only [val, hg0, Sum.inr.injEq]
            rw [Finset.sum_ite_eq]; simp
          rw [hvalk]
          calc V (k.val + 1) ≤ ∑ g, zslot (e i) (y i) (k.val + 1) g * u i g0 := by
                apply Finset.sum_le_sum
                intro g _
                rcases (zslot_nonneg (e i) (y i) (hy0 i) (k.val + 1) g).lt_or_eq with hpos | hzero
                · exact mul_le_mul_of_nonneg_left
                    (zslot_order (e i) (y i) (hy0 i) (u i) (he i) k.val g0 g hz0 hpos) hpos.le
                · rw [← hzero]; simp
            _ = phi (∑ g, y i g) (k.val + 1) * u i g0 := by rw [← Finset.sum_mul, zslot_sum_g]
            _ ≤ u i g0 := by
                have := phi_le_one (∑ g, y i g) (k.val + 1)
                nlinarith [hu i g0]
        · have hT : ∑ g, y i g < (k.val : ℝ) + 1 := by
            by_contra hc
            apply hfull
            rw [hZrow]
            exact phi_eq_one (not_lt.mp hc)
          have hrow0 : ∑ g, zslot (e i) (y i) (k.val + 1) g = 0 := by
            rw [zslot_sum_g]; apply phi_eq_zero; push_cast; linarith
          have hzero : ∀ g, zslot (e i) (y i) (k.val + 1) g = 0 := by
            intro g
            exact (Finset.sum_eq_zero_iff_of_nonneg
              (fun g _ => zslot_nonneg (e i) (y i) (hy0 i) _ g)).mp hrow0 g (Finset.mem_univ g)
          have hV : V (k.val + 1) = 0 := by simp [V, hzero]
          rw [hV]
          exact Finset.sum_nonneg (fun g _ => by split_ifs <;> simp [hu i g])
      have hsumval : ∑ k : Fin N, val k = ∑ g ∈ out σ i, u i g := by
        simp only [val]
        rw [Finset.sum_comm, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro g _
        exact sum_ite_unique (fun k : Fin N => σ (Sum.inl (i, k)) = Sum.inr g)
          (fun k k' h h' => huniq σ i g k k' h h') (u i g)
      have hfin : ∑ k ∈ Finset.range N, V (k + 1) ≤ ∑ k : Fin N, val k := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => V (k + 1)) N]
        exact Finset.sum_le_sum (fun k _ => hval k)
      linarith
