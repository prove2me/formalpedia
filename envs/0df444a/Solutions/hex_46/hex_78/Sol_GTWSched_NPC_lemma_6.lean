-- Prove2me | solution 1 for GTWSched.NPC.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-10-13T05:13:16.882794+00:00
-- url     : https://prove2.me/submissions/7f9c6025-19d1-42e5-a5c4-cecef3869eea

import Mathlib
import Definitions.hex_7d.hex_eb.Def_GTWSched_NPC_Schedules



namespace GTWSched.NPC


lemma sumIcc_bot (f : ℕ → ℝ) (a b : ℕ) (h : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, f k = f a + ∑ k ∈ Finset.Icc (a+1) b, f k := by
  have : Finset.Icc a b = insert a (Finset.Icc (a+1) b) := by
    ext x; simp; omega
  rw [this, Finset.sum_insert (by simp)]

noncomputable def eSlack (Y L : ℕ → ℝ) (k : ℕ) : ℝ := Y (k+1) - Y k - (L k + L (k+1))/2

noncomputable def wsum (L : ℕ → ℝ) (r a : ℕ) : ℝ := ∑ q ∈ Finset.Icc a (a + 2*r), L q

noncomputable def gfun (L : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | r+1, a => gfun L r (a+1) + (wsum L r (a+1) + wsum L (r+1) a)/2

lemma telescope_aux (Y L : ℕ → ℝ) (a : ℕ) : ∀ j : ℕ,
    Y (a+j+1) - Y a = (L a + L (a+j+1))/2 + ∑ q ∈ Finset.Icc (a+1) (a+j), L q
      + ∑ k ∈ Finset.Ico a (a+j+1), eSlack Y L k := by
  intro j
  induction j with
  | zero => simp [eSlack]
  | succ j ih =>
    have h1 : ∑ q ∈ Finset.Icc (a+1) (a+(j+1)), L q = ∑ q ∈ Finset.Icc (a+1) (a+j), L q + L (a+j+1) := by
      rw [show a + (j+1) = (a+j)+1 by ring]
      exact Finset.sum_Icc_succ_top (by omega) L
    have h2 : ∑ k ∈ Finset.Ico a (a+(j+1)+1), eSlack Y L k = ∑ k ∈ Finset.Ico a (a+j+1), eSlack Y L k + eSlack Y L (a+j+1) := by
      rw [show a + (j+1) + 1 = (a+j+1)+1 by ring]
      exact Finset.sum_Ico_succ_top (by omega) _
    rw [h1, h2]
    have : eSlack Y L (a+j+1) = Y (a+j+1+1) - Y (a+j+1) - (L (a+j+1) + L (a+j+1+1))/2 := rfl
    rw [show a + (j+1) + 1 = a+j+1+1 by ring]
    linarith

lemma telescope (Y L : ℕ → ℝ) (a r : ℕ) :
    Y (a + 2*r + 2) - Y a = (L a + L (a+2*r+2))/2 + wsum L r (a+1)
      + ∑ k ∈ Finset.Ico a (a+2*r+2), eSlack Y L k := by
  have := telescope_aux Y L a (2*r+1)
  unfold wsum
  rw [show a + 2*r + 2 = a + (2*r+1) + 1 by ring]
  rw [show a + 1 + 2*r = a + (2*r+1) by ring]
  exact this

lemma window_bound (Y L : ℕ → ℝ) (M : ℝ) (N : ℕ) (he : ∀ k, k + 1 < N → 0 ≤ eSlack Y L k) :
    ∀ r a, a + 2*r < N →
      gfun L r a + |M - Y (a+r)| + ∑ k ∈ Finset.Ico a (a+2*r), eSlack Y L k
        ≤ ∑ q ∈ Finset.Icc a (a+2*r), |M - Y q| := by
  intro r
  induction r with
  | zero => intro a _; simp [gfun]
  | succ r ih =>
    intro a ha
    have ih' := ih (a+1) (by omega)
    have tel := telescope Y L a r
    -- decompositions
    have hs : ∑ q ∈ Finset.Icc a (a+2*(r+1)), |M - Y q| =
        |M - Y a| + ∑ q ∈ Finset.Icc (a+1) (a+1+2*r), |M - Y q| + |M - Y (a+2*(r+1))| := by
      rw [sumIcc_bot _ a _ (by omega)]
      rw [show a + 2*(r+1) = (a+1+2*r)+1 by ring]
      rw [Finset.sum_Icc_succ_top (by omega)]
      try ring_nf
    have he1 : ∑ k ∈ Finset.Ico a (a+2*(r+1)), eSlack Y L k =
        eSlack Y L a + ∑ k ∈ Finset.Ico (a+1) (a+1+2*r), eSlack Y L k + eSlack Y L (a+1+2*r) := by
      rw [show a + 2*(r+1) = (a+1+2*r)+1 by ring]
      rw [Finset.sum_Ico_succ_top (by omega)]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      try ring
    have hnn : 0 ≤ ∑ k ∈ Finset.Ico (a+1) (a+1+2*r), eSlack Y L k :=
      Finset.sum_nonneg (fun k hk => he k (by simp at hk; omega))
    have hws : wsum L (r+1) a = L a + wsum L r (a+1) + L (a+2*(r+1)) := by
      unfold wsum
      rw [sumIcc_bot _ a _ (by omega)]
      rw [show a + 2*(r+1) = (a+1+2*r)+1 by ring]
      rw [Finset.sum_Icc_succ_top (by omega)]
      try ring_nf
    have htri : Y (a+2*(r+1)) - Y a ≤ |M - Y a| + |M - Y (a+2*(r+1))| := by
      linarith [le_abs_self (M - Y a), neg_le_abs (M - Y (a + 2*(r+1)))]
    have hcen : a + 1 + r = a + (r+1) := by ring
    rw [hcen] at ih'
    rw [show a + 2*r + 2 = a + 2*(r+1) by ring] at tel
    rw [he1] at tel
    have hg : gfun L (r+1) a = gfun L r (a+1) + (wsum L r (a+1) + wsum L (r+1) a)/2 := rfl
    have he0 : 0 ≤ eSlack Y L (a+1+2*r) := he _ (by omega)
    have he00 : 0 ≤ eSlack Y L a := he _ (by omega)
    rw [hg, hs, he1, hws]
    linarith


noncomputable def Lsum (l' : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, l' i

noncomputable def Gstar (l' : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | r+1 => Gstar l' r + (Lsum l' (2*r+1) + Lsum l' (2*r+3))/2

lemma layer (l' : ℕ → ℝ) (N k : ℕ) (hk : k ≤ N) (hmono : ∀ i j, i < j → j < N → l' i < l' j)
    (U : Finset ℕ) (hU : ∀ i ∈ U, i < N) (hc : U.card = k) :
    Lsum l' k ≤ ∑ i ∈ U, l' i ∧ (∑ i ∈ U, l' i = Lsum l' k → U = Finset.range k) := by
  unfold Lsum
  set T := Finset.range k with hT
  have hTc : T.card = k := by simp [hT]
  have hcard : (U \ T).card = (T \ U).card := by
    have h1 := Finset.card_sdiff_add_card_inter U T
    have h2 := Finset.card_sdiff_add_card_inter T U
    rw [Finset.inter_comm] at h2
    omega
  have hdiff : ∑ i ∈ U, l' i - ∑ i ∈ T, l' i = ∑ i ∈ U \ T, l' i - ∑ i ∈ T \ U, l' i :=
    (Finset.sum_sdiff_sub_sum_sdiff).symm
  by_cases hemp : U \ T = ∅
  · have hsub : U ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have : U = T := Finset.eq_of_subset_of_card_le hsub (by omega)
    subst this
    exact ⟨le_refl _, fun _ => rfl⟩
  · have hne : (U \ T).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨u0, hu0⟩ := hne
    have hu0' := Finset.mem_sdiff.mp hu0
    have hu0N := hU u0 hu0'.1
    have hku0 : k ≤ u0 := by
      by_contra h; exact hu0'.2 (by simp [hT]; omega)
    have hcpos : 0 < (U \ T).card := Finset.card_pos.mpr ⟨u0, hu0⟩
    have hk1 : 1 ≤ k := by
      have : 0 < (T \ U).card := by omega
      obtain ⟨t0, ht0⟩ := Finset.card_pos.mp this
      have := Finset.mem_sdiff.mp ht0
      simp [hT] at this
      omega
    have hup : ∀ u ∈ U \ T, l' k ≤ l' u := by
      intro u hu
      have hu' := Finset.mem_sdiff.mp hu
      have huN := hU u hu'.1
      have : k ≤ u := by
        by_contra h; exact hu'.2 (by simp [hT]; omega)
      rcases this.lt_or_eq with h | h
      · exact (hmono k u h huN).le
      · rw [h]
    have hlo : ∀ t ∈ T \ U, l' t ≤ l' (k-1) := by
      intro t ht
      have ht' := Finset.mem_sdiff.mp ht
      have : t < k := by simpa [hT] using ht'.1
      rcases (show t ≤ k-1 by omega).lt_or_eq with h | h
      · exact (hmono t (k-1) h (by omega)).le
      · rw [h]
    have h1 := Finset.card_nsmul_le_sum (U \ T) l' (l' k) hup
    have h2 := Finset.sum_le_card_nsmul (T \ U) l' (l' (k-1)) hlo
    have hstep : l' (k-1) < l' k := hmono (k-1) k (by omega) (by omega)
    rw [← hcard] at h2
    have hc' : (0:ℝ) < ((U \ T).card : ℝ) := by exact_mod_cast hcpos
    simp only [nsmul_eq_mul] at h1 h2
    have : 0 < ∑ i ∈ U, l' i - ∑ i ∈ T, l' i := by
      rw [hdiff]; nlinarith
    constructor
    · linarith
    · intro h; linarith


lemma gfun_ge (Λ l' : ℕ → ℝ) (N : ℕ)
    (hS : ∀ r b, b + 2*r < N → Lsum l' (2*r+1) ≤ wsum Λ r b) :
    ∀ r a, a + 2*r < N → Gstar l' r ≤ gfun Λ r a ∧
      (gfun Λ r a = Gstar l' r → 1 ≤ r → ∀ r', r' ≤ r → wsum Λ r' (a + r - r') = Lsum l' (2*r'+1)) := by
  intro r
  induction r with
  | zero => intro a _; simp [Gstar, gfun]
  | succ r ih =>
    intro a ha
    obtain ⟨ih1, ih2⟩ := ih (a+1) (by omega)
    have h0 := hS r (a+1) (by omega)
    have h1 := hS (r+1) a (by omega)
    have hG : Gstar l' (r+1) = Gstar l' r + (Lsum l' (2*r+1) + Lsum l' (2*r+3))/2 := rfl
    have hg : gfun Λ (r+1) a = gfun Λ r (a+1) + (wsum Λ r (a+1) + wsum Λ (r+1) a)/2 := rfl
    have h1' : Lsum l' (2*r+3) ≤ wsum Λ (r+1) a := by
      have := h1; rwa [show 2*(r+1)+1 = 2*r+3 by ring] at this
    refine ⟨by rw [hG, hg]; linarith, ?_⟩
    intro heq _ r' hr'
    rw [hG, hg] at heq
    have e1 : gfun Λ r (a+1) = Gstar l' r := by linarith
    have e2 : wsum Λ r (a+1) = Lsum l' (2*r+1) := by linarith
    have e3 : wsum Λ (r+1) a = Lsum l' (2*r+3) := by linarith
    rcases (show r' = r+1 ∨ r' = r ∨ r' < r by omega) with h | h | h
    · subst h
      rw [show a + (r+1) - (r+1) = a by omega, e3]
      rw [show 2*(r+1)+1 = 2*r+3 by ring]
    · subst h
      rw [show a + (r'+1) - r' = a + 1 by omega, e2]
    · have := ih2 e1 (by omega) r' (by omega)
      rw [show a + (r+1) - r' = a + 1 + r - r' by omega]
      exact this


lemma Lsum_odd (l' : ℕ → ℝ) (n : ℕ) :
    Lsum l' (2*n+1) = l' 0 + ∑ j ∈ Finset.range n, (l' (2*j+1) + l' (2*j+2)) := by
  induction n with
  | zero => simp [Lsum]
  | succ n ih =>
    have : Lsum l' (2*(n+1)+1) = Lsum l' (2*n+1) + l' (2*n+1) + l' (2*n+2) := by
      unfold Lsum
      rw [show 2*(n+1)+1 = (2*n+1)+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
      try ring_nf
    rw [this, ih, Finset.sum_range_succ]
    ring

lemma Gstar_eq (l' : ℕ → ℝ) (n : ℕ) :
    Gstar l' n = (∑ j ∈ Finset.range n, (l' (2*j+2) + l' (2*j+1)) * ((n:ℝ) - j - 1/2)) + l' 0 * n := by
  induction n with
  | zero => simp [Gstar]
  | succ n ih =>
    have h1 : Gstar l' (n+1) = Gstar l' n + (Lsum l' (2*n+1) + Lsum l' (2*n+3))/2 := rfl
    have h3 : Lsum l' (2*n+3) = Lsum l' (2*n+1) + l' (2*n+1) + l' (2*n+2) := by
      unfold Lsum
      rw [show 2*n+3 = (2*n+1)+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [h1, h3, ih, Lsum_odd, Finset.sum_range_succ]
    have : ∑ j ∈ Finset.range n, (l' (2*j+2) + l' (2*j+1)) * (((n+1:ℕ):ℝ) - j - 1/2) =
        ∑ j ∈ Finset.range n, (l' (2*j+2) + l' (2*j+1)) * ((n:ℝ) - j - 1/2) +
        ∑ j ∈ Finset.range n, (l' (2*j+1) + l' (2*j+2)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    rw [this]
    push_cast
    ring


lemma main_nat (n : ℕ) (l' m' : ℕ → ℝ) (π : ℕ → ℕ) (M : ℝ)
    (hmono : ∀ i j, i < j → j < 2*n+1 → l' i < l' j)
    (hinj : Function.Injective π) (hlt : ∀ q, q < 2*n+1 → π q < 2*n+1)
    (hgap : ∀ k, k + 1 < 2*n+1 → (l' (π k) + l' (π (k+1)))/2 ≤ m' (π (k+1)) - m' (π k)) :
    Gstar l' n ≤ ∑ q ∈ Finset.Icc 0 (2*n), |M - m' (π q)| ∧
    (∑ q ∈ Finset.Icc 0 (2*n), |M - m' (π q)| = Gstar l' n →
      m' (π n) = M ∧
      (∀ k, k < 2*n → m' (π (k+1)) - m' (π k) = (l' (π k) + l' (π (k+1))) / 2) ∧
      (1 ≤ n → ∀ r, r ≤ n → (Finset.Icc (n-r) (n+r)).image π = Finset.range (2*r+1))) := by
  set Y : ℕ → ℝ := fun q => m' (π q) with hY
  set Λ : ℕ → ℝ := fun q => l' (π q) with hΛ
  have he : ∀ k, k + 1 < 2*n+1 → 0 ≤ eSlack Y Λ k := by
    intro k hk; have := hgap k hk; simp only [eSlack, hY, hΛ]; linarith
  have hlayer : ∀ r b, b + 2*r < 2*n+1 →
      Lsum l' (2*r+1) ≤ wsum Λ r b ∧
      (wsum Λ r b = Lsum l' (2*r+1) → (Finset.Icc b (b+2*r)).image π = Finset.range (2*r+1)) := by
    intro r b hb
    have hU := layer l' (2*n+1) (2*r+1) (by omega) hmono ((Finset.Icc b (b+2*r)).image π)
      (by
        intro i hi
        simp only [Finset.mem_image, Finset.mem_Icc] at hi
        obtain ⟨q, hq, rfl⟩ := hi
        exact hlt q (by omega))
      (by rw [Finset.card_image_of_injective _ hinj]; simp; omega)
    rw [Finset.sum_image (fun x _ y _ h => hinj h)] at hU
    exact hU
  have hS : ∀ r b, b + 2*r < 2*n+1 → Lsum l' (2*r+1) ≤ wsum Λ r b := fun r b hb => (hlayer r b hb).1
  have hwb := window_bound Y Λ M (2*n+1) he n 0 (by omega)
  have hgf := gfun_ge Λ l' (2*n+1) hS n 0 (by omega)
  simp only [zero_add] at hwb hgf
  have hEnn : 0 ≤ ∑ k ∈ Finset.Ico 0 (2*n), eSlack Y Λ k :=
    Finset.sum_nonneg (fun k hk => he k (by simp at hk; omega))
  have habs : 0 ≤ |M - Y n| := abs_nonneg _
  refine ⟨by linarith [hgf.1], ?_⟩
  intro hcost
  have hg : gfun Λ n 0 = Gstar l' n := by linarith [hgf.1]
  have hY0 : |M - Y n| = 0 := by linarith [hgf.1]
  have hMY : m' (π n) = M := by
    have := abs_eq_zero.mp hY0
    simp only [hY] at this
    linarith
  have hE0 : ∑ k ∈ Finset.Ico 0 (2*n), eSlack Y Λ k = 0 := by
    apply le_antisymm _ hEnn
    linarith [hgf.1]
  have hEk := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k hk => he k (by simp at hk; omega))).mp hE0
  refine ⟨hMY, ?_, ?_⟩
  · intro k hk
    have := hEk k (by simp; omega)
    simp only [eSlack, hY, hΛ] at this
    linarith
  intro hn r hr
  have hw := hgf.2 hg hn r hr
  have := (hlayer r (n-r) (by omega)).2 hw
  rwa [show n - r + 2*r = n + r by omega] at this

noncomputable def extF {N : ℕ} (f : Fin N → ℝ) (i : ℕ) : ℝ := if h : i < N then f ⟨i, h⟩ else 0

def extP {N : ℕ} (σ : Equiv.Perm (Fin N)) (q : ℕ) : ℕ := if h : q < N then (σ ⟨q, h⟩).val else q

lemma extF_val {N : ℕ} (f : Fin N → ℝ) (x : Fin N) : extF f x.val = f x := by
  simp [extF, x.isLt]

lemma extP_lt {N : ℕ} (σ : Equiv.Perm (Fin N)) (q : ℕ) (h : q < N) : extP σ q = (σ ⟨q, h⟩).val := by
  simp [extP, h]

lemma extP_inj {N : ℕ} (σ : Equiv.Perm (Fin N)) : Function.Injective (extP σ) := by
  intro a b hab
  by_cases ha : a < N <;> by_cases hb : b < N
  · rw [extP_lt σ a ha, extP_lt σ b hb] at hab
    have := σ.injective (Fin.ext hab)
    simpa using congrArg Fin.val this
  · rw [extP_lt σ a ha] at hab
    have := (σ ⟨a, ha⟩).isLt
    simp [extP, hb] at hab; omega
  · rw [extP_lt σ b hb] at hab
    have := (σ ⟨b, hb⟩).isLt
    simp [extP, ha] at hab; omega
  · simp [extP, ha, hb] at hab; exact hab

lemma kStar_eq_Gstar {n : ℕ} (l : Fin (2 * n + 1) → ℝ) : kStar l = Gstar (extF l) n := by
  rw [Gstar_eq]
  unfold kStar
  congr 1
  · rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro j _
    have h1 : extF l (2 * (j:ℕ) + 2) = l (evenTask j) := by
      have := extF_val l (evenTask j)
      simpa [evenTask] using this
    have h2 : extF l (2 * (j:ℕ) + 1) = l (oddTask j) := by
      have := extF_val l (oddTask j)
      simpa [oddTask] using this
    rw [h1, h2]

lemma gap_of_lt {n : ℕ} (l : Fin (2 * n + 1) → ℝ) (hl0 : 0 < l 0) (hmono : StrictMono l)
    (s : Fin (2 * n + 1) → ℝ)
    (hns : ∀ i j, i ≠ j → s i + l i ≤ s j ∨ s j + l j ≤ s i) (i j : Fin (2 * n + 1))
    (h : mid l s i < mid l s j) : (l i + l j) / 2 ≤ mid l s j - mid l s i := by
  have hne : i ≠ j := by intro e; subst e; exact lt_irrefl _ h
  have hpi : 0 < l i := lt_of_lt_of_le hl0 (hmono.monotone (Fin.zero_le _))
  have hpj : 0 < l j := lt_of_lt_of_le hl0 (hmono.monotone (Fin.zero_le _))
  unfold mid at *
  rcases hns i j hne with h1 | h1
  · linarith
  · linarith

lemma mid_inj {n : ℕ} (l : Fin (2 * n + 1) → ℝ) (hl0 : 0 < l 0) (hmono : StrictMono l)
    (s : Fin (2 * n + 1) → ℝ)
    (hns : ∀ i j, i ≠ j → s i + l i ≤ s j ∨ s j + l j ≤ s i) : Function.Injective (mid l s) := by
  intro i j hij
  by_contra hne
  have hpi : 0 < l i := lt_of_lt_of_le hl0 (hmono.monotone (Fin.zero_le _))
  have hpj : 0 < l j := lt_of_lt_of_le hl0 (hmono.monotone (Fin.zero_le _))
  unfold mid at hij
  rcases hns i j hne with h1 | h1 <;> linarith

theorem core_pos {n : ℕ} (l : Fin (2 * n + 1) → ℝ) (hl0 : 0 < l 0) (hmono : StrictMono l)
    (M : ℝ) (s : Fin (2 * n + 1) → ℝ)
    (hns : ∀ i j, i ≠ j → s i + l i ≤ s j ∨ s j + l j ≤ s i) :
    kStar l ≤ commonCost l M s ∧
    (commonCost l M s = kStar l → ∃ σ : Equiv.Perm (Fin (2 * n + 1)),
      (∀ a b : Fin (2 * n + 1), a < b → mid l s (σ a) < mid l s (σ b)) ∧
      (∀ a b : Fin (2 * n + 1), a.val + 1 = b.val →
        mid l s (σ b) - mid l s (σ a) = (l (σ a) + l (σ b)) / 2) ∧
      σ ⟨n, by omega⟩ = 0 ∧ mid l s 0 = M ∧
      (∀ q : Fin (2 * n + 1), n < q.val →
        (σ q).val = 2 * (q.val - n) - 1 ∨ (σ q).val = 2 * (q.val - n)) ∧
      (∀ q : Fin (2 * n + 1), q.val < n →
        (σ q).val = 2 * (n - q.val) - 1 ∨ (σ q).val = 2 * (n - q.val))) := by
  classical
  set m : Fin (2 * n + 1) → ℝ := mid l s with hm
  set σ : Equiv.Perm (Fin (2 * n + 1)) := Tuple.sort m with hσ
  have hmono_s : Monotone (m ∘ σ) := Tuple.monotone_sort m
  have hinj := mid_inj l hl0 hmono s hns
  have hstrict : ∀ a b : Fin (2 * n + 1), a < b → m (σ a) < m (σ b) := by
    intro a b hab
    have h1 := hmono_s hab.le
    have h2 : σ a ≠ σ b := fun e => absurd (σ.injective e) (ne_of_lt hab)
    exact lt_of_le_of_ne h1 (fun e => h2 (hinj e))
  have hY : ∀ q (h : q < 2 * n + 1), extF m (extP σ q) = m (σ ⟨q, h⟩) := by
    intro q h
    rw [extP_lt σ q h, extF_val m (σ ⟨q, h⟩)]
  have hL : ∀ q (h : q < 2 * n + 1), extF l (extP σ q) = l (σ ⟨q, h⟩) := by
    intro q h
    rw [extP_lt σ q h, extF_val l (σ ⟨q, h⟩)]
  have hgap : ∀ k, k + 1 < 2 * n + 1 →
      (extF l (extP σ k) + extF l (extP σ (k + 1))) / 2 ≤
        extF m (extP σ (k + 1)) - extF m (extP σ k) := by
    intro k hk
    rw [hY k (by omega), hY (k+1) hk, hL k (by omega), hL (k+1) hk]
    exact gap_of_lt l hl0 hmono s hns _ _ (hstrict ⟨k, by omega⟩ ⟨k+1, hk⟩ (by simp [Fin.lt_def]))
  have hmono' : ∀ i j, i < j → j < 2 * n + 1 → extF l i < extF l j := by
    intro i j hij hj
    simp only [extF, dif_pos hj, dif_pos (lt_trans hij hj)]
    exact hmono (by simp [Fin.lt_def, hij])
  have hlt : ∀ q, q < 2 * n + 1 → extP σ q < 2 * n + 1 := by
    intro q hq
    rw [extP_lt σ q hq]; exact (σ ⟨q, hq⟩).isLt
  have hmain := main_nat n (extF l) (extF m) (extP σ) M hmono' (extP_inj σ) hlt hgap
  have hcost : ∑ q ∈ Finset.Icc 0 (2 * n), |M - extF m (extP σ q)| = commonCost l M s := by
    have : Finset.Icc 0 (2 * n) = Finset.range (2 * n + 1) := by ext; simp
    rw [this, Finset.sum_range (fun q => |M - extF m (extP σ q)|)]
    unfold commonCost
    rw [← Equiv.sum_comp σ (fun i => |M - mid l s i|)]
    apply Finset.sum_congr rfl
    intro q _
    rw [hY q.val q.isLt]
  rw [kStar_eq_Gstar, ← hcost]
  refine ⟨hmain.1, ?_⟩
  intro heq
  obtain ⟨hMy, hgp, hlay⟩ := hmain.2 heq
  have side : 1 ≤ n → ∀ q, q < 2 * n + 1 → ∀ d, 1 ≤ d → d ≤ n → (q = n + d ∨ q + d = n) →
      2 * d - 1 ≤ extP σ q ∧ extP σ q < 2 * d + 1 := by
    intro hn q hq d hd1 hdn hqd
    have h1 := hlay hn d hdn
    have hq1 : extP σ q ∈ Finset.range (2 * d + 1) := by
      rw [← h1]; exact Finset.mem_image_of_mem _ (by simp; omega)
    have h2 := hlay hn (d - 1) (by omega)
    have hq2 : extP σ q ∉ Finset.range (2 * (d - 1) + 1) := by
      rw [← h2]
      intro hmem
      obtain ⟨q', hq', hq'e⟩ := Finset.mem_image.mp hmem
      have := extP_inj σ hq'e
      subst this
      simp at hq'; omega
    simp at hq1 hq2; omega
  have hn0 : σ ⟨n, by omega⟩ = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; apply Fin.ext; have := (σ ⟨0, by omega⟩).isLt; simp at this ⊢
    · have h1 := hlay h 0 (Nat.zero_le _)
      have hq1 : extP σ n ∈ Finset.range (2 * 0 + 1) := by
        rw [← h1]; exact Finset.mem_image_of_mem _ (by simp)
      rw [extP_lt σ n (by omega)] at hq1
      simp at hq1
      exact hq1
  refine ⟨σ, hstrict, ?_, hn0, ?_, ?_, ?_⟩
  · intro a b hab
    have := hgp a.val (by omega)
    rw [hY a.val a.isLt, hY (a.val + 1) (by omega), hL a.val a.isLt, hL (a.val+1) (by omega)] at this
    have e1 : (⟨a.val, a.isLt⟩ : Fin (2 * n + 1)) = a := rfl
    have e2 : (⟨a.val + 1, by omega⟩ : Fin (2 * n + 1)) = b := Fin.ext hab
    rw [e1, e2] at this
    exact this
  · have := hY n (by omega)
    rw [hMy] at this
    rw [← hn0]
    exact this.symm
  · intro q hq
    have hn : 1 ≤ n := by omega
    have := side hn q.val q.isLt (q.val - n) (by omega) (by have := q.isLt; omega) (Or.inl (by omega))
    rw [extP_lt σ q.val q.isLt] at this
    simp only [Fin.eta] at this
    omega
  · intro q hq
    have hn : 1 ≤ n := by omega
    have := side hn q.val q.isLt (n - q.val) (by omega) (by omega) (Or.inr (by omega))
    rw [extP_lt σ q.val q.isLt] at this
    simp only [Fin.eta] at this
    omega

lemma l_pos {n : ℕ} (l : Fin (2 * n + 1) → ℝ) (hl0 : 0 < l 0) (hmono : StrictMono l) (i : Fin (2*n+1)) :
    0 < l i := lt_of_lt_of_le hl0 (hmono.monotone (Fin.zero_le _))

lemma card_lt_n (n : ℕ) : (Finset.univ.filter (fun q : Fin (2*n+1) => q.val < n)).card = n := by
  have : (Finset.univ.filter (fun q : Fin (2*n+1) => q.val < n)).map Fin.valEmbedding = Finset.range n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  have h := congrArg Finset.card this
  simpa using h

lemma card_gt_n (n : ℕ) : (Finset.univ.filter (fun q : Fin (2*n+1) => n < q.val)).card = n := by
  have : (Finset.univ.filter (fun q : Fin (2*n+1) => n < q.val)).map Fin.valEmbedding = Finset.Ioo n (2*n+1) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ioo]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨ha, a.isLt⟩
    · intro hx; exact ⟨⟨x, hx.2⟩, hx.1, rfl⟩
  have h := congrArg Finset.card this
  rw [Finset.card_map, Nat.card_Ioo] at h
  omega

theorem struct_eq {n : ℕ} (l : Fin (2 * n + 1) → ℝ) (hl0 : 0 < l 0) (hmono : StrictMono l)
    (M : ℝ) (s : Fin (2 * n + 1) → ℝ)
    (hns : ∀ i j, i ≠ j → s i + l i ≤ s j ∨ s j + l j ≤ s i)
    (hc : commonCost l M s = kStar l) :
    Ordered l M s ∧ NoGaps l s ∧ mid l s 0 = M ∧
      (∀ i : Fin n,
        (oddTask i ∈ setA l M s ∧ evenTask i ∈ setB l M s) ∨
          (evenTask i ∈ setA l M s ∧ oddTask i ∈ setB l M s)) ∧
      (setA l M s).card = n ∧ (setB l M s).card = n := by
  classical
  obtain ⟨σ, hst, htight, hn0, hmid0, hodd, hlow⟩ := (core_pos l hl0 hmono M s hns).2 hc
  have hMeq : mid l s (σ ⟨n, by omega⟩) = M := by rw [hn0]; exact hmid0
  have hA : ∀ i, i ∈ setA l M s ↔ (σ.symm i).val < n := by
    intro i
    simp only [setA, Finset.mem_filter, Finset.mem_univ, true_and]
    have e : i = σ (σ.symm i) := (σ.apply_symm_apply i).symm
    constructor
    · intro h
      by_contra hn
      push_neg at hn
      rcases hn.lt_or_eq with h1 | h1
      · have := hst ⟨n, by omega⟩ (σ.symm i) h1
        rw [hMeq, ← e] at this; linarith
      · have : σ.symm i = ⟨n, by omega⟩ := Fin.ext h1.symm
        rw [e, this, hMeq] at h; exact lt_irrefl _ h
    · intro h
      have := hst (σ.symm i) ⟨n, by omega⟩ (by simp [Fin.lt_def, h])
      rw [hMeq, ← e] at this; exact this
  have hB : ∀ i, i ∈ setB l M s ↔ n < (σ.symm i).val := by
    intro i
    simp only [setB, Finset.mem_filter, Finset.mem_univ, true_and]
    have e : i = σ (σ.symm i) := (σ.apply_symm_apply i).symm
    constructor
    · intro h
      by_contra hn
      push_neg at hn
      rcases hn.lt_or_eq with h1 | h1
      · have := hst (σ.symm i) ⟨n, by omega⟩ h1
        rw [hMeq, ← e] at this; linarith
      · have : σ.symm i = ⟨n, by omega⟩ := Fin.ext h1
        rw [e, this, hMeq] at h; exact lt_irrefl _ h
    · intro h
      have := hst ⟨n, by omega⟩ (σ.symm i) (by simp [Fin.lt_def, h])
      rw [hMeq, ← e] at this; exact this
  -- value facts for each task
  have hvalA : ∀ i, (σ.symm i).val < n →
      i.val = 2 * (n - (σ.symm i).val) - 1 ∨ i.val = 2 * (n - (σ.symm i).val) := by
    intro i h
    have := hlow (σ.symm i) h
    simpa using this
  have hvalB : ∀ i, n < (σ.symm i).val →
      i.val = 2 * ((σ.symm i).val - n) - 1 ∨ i.val = 2 * ((σ.symm i).val - n) := by
    intro i h
    have := hodd (σ.symm i) h
    simpa using this
  refine ⟨⟨?_, ?_⟩, ?_, hmid0, ?_, ?_, ?_⟩
  · -- Ordered A
    intro i j hi hj hlij
    rw [hA] at hi hj
    have hij : i.val < j.val := by
      have := hmono.lt_iff_lt.mp hlij
      exact this
    have hqq : (σ.symm j).val < (σ.symm i).val := by
      by_contra hcon
      push_neg at hcon
      have a1 := hvalA i hi
      have a2 := hvalA j hj
      rcases hcon.lt_or_eq with h1 | h1
      · omega
      · have : σ.symm j = σ.symm i := Fin.ext h1.symm
        have := σ.symm.injective this
        subst this; exact lt_irrefl _ hij
    have := hst (σ.symm j) (σ.symm i) hqq
    simpa using this
  · -- Ordered B
    intro i j hi hj hlij
    rw [hB] at hi hj
    have hij : i.val < j.val := hmono.lt_iff_lt.mp hlij
    have hqq : (σ.symm i).val < (σ.symm j).val := by
      by_contra hcon
      push_neg at hcon
      have a1 := hvalB i hi
      have a2 := hvalB j hj
      rcases hcon.lt_or_eq with h1 | h1
      · omega
      · have : σ.symm j = σ.symm i := Fin.ext h1
        have := σ.symm.injective this
        subst this; exact lt_irrefl _ hij
    have := hst (σ.symm i) (σ.symm j) hqq
    simpa using this
  · -- NoGaps
    intro i
    set q := σ.symm i with hq
    have e : i = σ q := (σ.apply_symm_apply i).symm
    by_cases hq0 : q.val = 0
    · left
      intro j
      by_cases hji : j = i
      · rw [hji]
      · have hqj : q < σ.symm j := by
          have hne : σ.symm j ≠ q := fun h => hji (by have h5 := congrArg σ h; rw [σ.apply_symm_apply] at h5; exact h5.trans e.symm)
          have : (σ.symm j).val ≠ q.val := fun h => hne (Fin.ext h)
          simp only [Fin.lt_def]; omega
        have h1 := hst q (σ.symm j) hqj
        rw [← e] at h1
        have h2 : σ (σ.symm j) = j := σ.apply_symm_apply j
        rw [h2] at h1
        rcases hns i j (Ne.symm hji) with h3 | h3
        · have := l_pos l hl0 hmono i
          unfold mid at h1; linarith
        · have := l_pos l hl0 hmono j
          have := l_pos l hl0 hmono i
          unfold mid at h1; linarith
    · right
      have hq1 : q.val - 1 < 2 * n + 1 := by have := q.isLt; omega
      refine ⟨σ ⟨q.val - 1, hq1⟩, ?_, ?_⟩
      · intro h
        have h' := σ.injective (h.trans e)
        have := congrArg Fin.val h'
        simp at this; omega
      · have := htight ⟨q.val - 1, hq1⟩ q (by simp; omega)
        rw [← e] at this
        unfold mid at this
        linarith
  · -- pairs
    intro i
    have hov : (oddTask i).val = 2 * i.val + 1 := rfl
    have hev : (evenTask i).val = 2 * i.val + 2 := rfl
    have hne1 : (σ.symm (oddTask i)).val ≠ (σ.symm (evenTask i)).val := by
      intro h
      have := σ.symm.injective (Fin.ext h)
      have := congrArg Fin.val this
      omega
    have hn1 : (σ.symm (oddTask i)).val ≠ n := by
      intro h
      have : σ.symm (oddTask i) = ⟨n, by omega⟩ := Fin.ext h
      have h2 : oddTask i = σ ⟨n, by omega⟩ := by rw [← this]; simp
      rw [hn0] at h2
      have h3 : (oddTask i).val = 0 := by rw [h2]; simp
      omega
    have hn2 : (σ.symm (evenTask i)).val ≠ n := by
      intro h
      have : σ.symm (evenTask i) = ⟨n, by omega⟩ := Fin.ext h
      have h2 : evenTask i = σ ⟨n, by omega⟩ := by rw [← this]; simp
      rw [hn0] at h2
      have h3 : (evenTask i).val = 0 := by rw [h2]; simp
      omega
    have a1 := hvalA (oddTask i)
    have a2 := hvalB (oddTask i)
    have a3 := hvalA (evenTask i)
    have a4 := hvalB (evenTask i)
    simp only [hA, hB]
    have hlt1 := (σ.symm (oddTask i)).isLt
    have hlt2 := (σ.symm (evenTask i)).isLt
    omega
  · -- card A
    refine Eq.trans ?_ (card_lt_n n)
    exact Finset.card_equiv σ.symm (fun i => by simp [hA])
  · refine Eq.trans ?_ (card_gt_n n)
    exact Finset.card_equiv σ.symm (fun i => by simp [hB])

noncomputable def Rs (l' : ℕ → ℝ) (p : ℕ) : ℝ := ∑ t ∈ Finset.range p, l' (2*t+1)
noncomputable def Ls (l' : ℕ → ℝ) (p : ℕ) : ℝ := ∑ t ∈ Finset.range p, l' (2*t+2)
noncomputable def Sx (l' : ℕ → ℝ) (M : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then M - l' 0 / 2 else if k % 2 = 1 then M + l' 0 / 2 + Rs l' (k / 2)
  else M - l' 0 / 2 - Ls l' (k / 2)

lemma Sx_zero (l' : ℕ → ℝ) (M : ℝ) : Sx l' M 0 = M - l' 0 / 2 := by simp [Sx]
lemma Sx_odd (l' : ℕ → ℝ) (M : ℝ) (p : ℕ) : Sx l' M (2*p+1) = M + l' 0 / 2 + Rs l' p := by
  unfold Sx; rw [if_neg (by omega), if_pos (by omega), show (2*p+1)/2 = p by omega]
lemma Sx_even (l' : ℕ → ℝ) (M : ℝ) (p : ℕ) : Sx l' M (2*p+2) = M - l' 0 / 2 - Ls l' (p+1) := by
  unfold Sx; rw [if_neg (by omega), if_neg (by omega), show (2*p+2)/2 = p+1 by omega]

lemma Rs_succ (l' : ℕ → ℝ) (p : ℕ) : Rs l' (p+1) = Rs l' p + l' (2*p+1) := by
  unfold Rs; rw [Finset.sum_range_succ]
lemma Ls_succ (l' : ℕ → ℝ) (p : ℕ) : Ls l' (p+1) = Ls l' p + l' (2*p+2) := by
  unfold Ls; rw [Finset.sum_range_succ]

lemma Rs_nonneg (l' : ℕ → ℝ) (hnn : ∀ i, 0 ≤ l' i) (p : ℕ) : 0 ≤ Rs l' p :=
  Finset.sum_nonneg (fun t _ => hnn _)
lemma Ls_nonneg (l' : ℕ → ℝ) (hnn : ∀ i, 0 ≤ l' i) (p : ℕ) : 0 ≤ Ls l' p :=
  Finset.sum_nonneg (fun t _ => hnn _)
lemma Rs_mono (l' : ℕ → ℝ) (hnn : ∀ i, 0 ≤ l' i) {a b : ℕ} (h : a ≤ b) : Rs l' a ≤ Rs l' b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ => hnn _)
lemma Ls_mono (l' : ℕ → ℝ) (hnn : ∀ i, 0 ≤ l' i) {a b : ℕ} (h : a ≤ b) : Ls l' a ≤ Ls l' b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ => hnn _)

lemma Sx_before (l' : ℕ → ℝ) (M : ℝ) (hnn : ∀ i, 0 ≤ l' i) (k k' : ℕ) (hne : k ≠ k') :
    Sx l' M k + l' k ≤ Sx l' M k' ∨ Sx l' M k' + l' k' ≤ Sx l' M k := by
  have hb0r : ∀ p, Sx l' M 0 + l' 0 ≤ Sx l' M (2*p+1) := by
    intro p; rw [Sx_zero, Sx_odd]; linarith [Rs_nonneg l' hnn p]
  have hbl0 : ∀ p, Sx l' M (2*p+2) + l' (2*p+2) ≤ Sx l' M 0 := by
    intro p; rw [Sx_zero, Sx_even, Ls_succ]; linarith [Ls_nonneg l' hnn p]
  have hblr : ∀ p q, Sx l' M (2*p+2) + l' (2*p+2) ≤ Sx l' M (2*q+1) := by
    intro p q; rw [Sx_odd, Sx_even, Ls_succ]
    linarith [Ls_nonneg l' hnn p, Rs_nonneg l' hnn q, hnn 0]
  have hbrr : ∀ p q, p < q → Sx l' M (2*p+1) + l' (2*p+1) ≤ Sx l' M (2*q+1) := by
    intro p q h; rw [Sx_odd, Sx_odd]
    have := Rs_mono l' hnn (show p + 1 ≤ q by omega)
    rw [Rs_succ] at this; linarith
  have hbll : ∀ p q, q < p → Sx l' M (2*p+2) + l' (2*p+2) ≤ Sx l' M (2*q+2) := by
    intro p q h; rw [Sx_even, Sx_even, Ls_succ]
    have := Ls_mono l' hnn (show q + 1 ≤ p by omega)
    linarith
  by_cases h0 : k = 0
  · subst h0
    obtain ⟨q, rfl | rfl⟩ : ∃ q, k' = 2*q+1 ∨ k' = 2*q+2 := ⟨(k'-1)/2, by omega⟩
    · exact Or.inl (hb0r q)
    · exact Or.inr (hbl0 q)
  by_cases h0' : k' = 0
  · subst h0'
    obtain ⟨p, rfl | rfl⟩ : ∃ p, k = 2*p+1 ∨ k = 2*p+2 := ⟨(k-1)/2, by omega⟩
    · exact Or.inr (hb0r p)
    · exact Or.inl (hbl0 p)
  obtain ⟨p, rfl | rfl⟩ : ∃ p, k = 2*p+1 ∨ k = 2*p+2 := ⟨(k-1)/2, by omega⟩ <;>
  obtain ⟨q, rfl | rfl⟩ : ∃ q, k' = 2*q+1 ∨ k' = 2*q+2 := ⟨(k'-1)/2, by omega⟩
  · rcases lt_trichotomy p q with h | h | h
    · exact Or.inl (hbrr p q h)
    · exact absurd (by omega) hne
    · exact Or.inr (hbrr q p h)
  · exact Or.inr (hblr q p)
  · exact Or.inl (hblr p q)
  · rcases lt_trichotomy p q with h | h | h
    · exact Or.inr (hbll q p h)
    · exact absurd (by omega) hne
    · exact Or.inl (hbll p q h)

lemma sum_range_sum_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ Finset.range n, ∑ t ∈ Finset.range p, f t = ∑ t ∈ Finset.range n, ((n:ℝ) - 1 - t) * f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have : ∑ t ∈ Finset.range n, (((n+1:ℕ):ℝ) - 1 - t) * f t =
        ∑ t ∈ Finset.range n, ((n:ℝ) - 1 - t) * f t + ∑ t ∈ Finset.range n, f t := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro t _; push_cast; ring
    rw [this]; push_cast; ring

lemma sum_range_odd_even (g : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (2*n+1), g k = g 0 + ∑ p ∈ Finset.range n, (g (2*p+1) + g (2*p+2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring_nf

theorem exists_opt {n : ℕ} (l : Fin (2 * n + 1) → ℝ) (hl0 : 0 < l 0) (hmono : StrictMono l)
    (M : ℝ) (hM : ∑ i, l i < M) :
    ∃ s, IsSchedule l s ∧ commonCost l M s = kStar l := by
  set l' := extF l with hl'
  have hnn : ∀ i, 0 ≤ l' i := by
    intro i; show 0 ≤ extF l i; unfold extF
    split_ifs with h
    · exact (l_pos l hl0 hmono _).le
    · exact le_refl _
  have hl0' : l' 0 = l 0 := by have := extF_val l 0; simpa using this
  have hli : ∀ i : Fin (2 * n + 1), l' i.val = l i := fun i => extF_val l i
  have hsum : ∑ k ∈ Finset.range (2 * n + 1), l' k = ∑ i, l i := by
    rw [Finset.sum_range]; exact Finset.sum_congr rfl (fun i _ => hli i)
  have hl0M : l 0 ≤ ∑ i, l i :=
    Finset.single_le_sum (f := l) (fun i _ => (l_pos l hl0 hmono i).le) (Finset.mem_univ 0)
  refine ⟨fun i => Sx l' M i.val, ⟨?_, ?_⟩, ?_⟩
  · intro i
    show 0 ≤ Sx l' M i.val
    have hik := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0, Sx_zero]; rw [hl0']; linarith
    · obtain ⟨p, hp | hp⟩ : ∃ p, i.val = 2*p+1 ∨ i.val = 2*p+2 := ⟨(i.val-1)/2, by omega⟩
      · rw [hp, Sx_odd]; linarith [Rs_nonneg l' hnn p, hnn 0]
      · rw [hp, Sx_even]
        have h1 : ∑ t ∈ Finset.range (p+2), l' (2*t) ≤ ∑ k ∈ Finset.range (2 * n + 1), l' k := by
          rw [← Finset.sum_image (f := l') (s := Finset.range (p+2)) (g := fun t => 2*t)
            (fun x _ y _ h => by simpa using h)]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
            obtain ⟨t, ht, rfl⟩ := hx
            omega
          · intro i _ _; exact hnn i
        have h2 : ∑ t ∈ Finset.range (p+2), l' (2*t) = l' 0 + Ls l' (p+1) := by
          rw [Finset.sum_range_succ']
          unfold Ls
          simp only [mul_zero]
          rw [add_comm]
          congr 1
        rw [h2, hsum] at h1
        linarith [hnn 0]
  · intro i j hij
    have := Sx_before l' M hnn i.val j.val (fun h => hij (Fin.ext h))
    simpa [hli] using this
  · -- cost
    have hcost : commonCost l M (fun i => Sx l' M i.val) =
        ∑ k ∈ Finset.range (2 * n + 1), |M - (Sx l' M k + l' k / 2)| := by
      unfold commonCost
      rw [Finset.sum_range (fun k => |M - (Sx l' M k + l' k / 2)|)]
      apply Finset.sum_congr rfl
      intro i _
      simp [mid, hli]
    rw [hcost, sum_range_odd_even, kStar_eq_Gstar, Gstar_eq]
    have g0 : |M - (Sx l' M 0 + l' 0 / 2)| = 0 := by rw [Sx_zero]; simp
    have g1 : ∀ p, |M - (Sx l' M (2*p+1) + l' (2*p+1) / 2)| = l' 0 / 2 + Rs l' p + l' (2*p+1) / 2 := by
      intro p
      rw [Sx_odd, abs_of_nonpos (by linarith [Rs_nonneg l' hnn p, hnn 0, hnn (2*p+1)])]
      ring
    have g2 : ∀ p, |M - (Sx l' M (2*p+2) + l' (2*p+2) / 2)| = l' 0 / 2 + Ls l' p + l' (2*p+2) / 2 := by
      intro p
      rw [Sx_even, Ls_succ, abs_of_nonneg (by linarith [Ls_nonneg l' hnn p, hnn 0, hnn (2*p+2)])]
      ring
    rw [g0]
    simp only [g1, g2]
    have e1 : ∑ p ∈ Finset.range n, (l' 0 / 2 + Rs l' p + l' (2*p+1) / 2 + (l' 0 / 2 + Ls l' p + l' (2*p+2) / 2))
        = ∑ p ∈ Finset.range n, (l' 0) + ∑ p ∈ Finset.range n, Rs l' p + ∑ p ∈ Finset.range n, Ls l' p
          + ∑ p ∈ Finset.range n, (l' (2*p+1) + l' (2*p+2)) / 2 := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro p _; ring
    rw [e1]
    have e2 : ∑ p ∈ Finset.range n, Rs l' p = ∑ t ∈ Finset.range n, ((n:ℝ) - 1 - t) * l' (2*t+1) :=
      sum_range_sum_range (fun t => l' (2*t+1)) n
    have e3 : ∑ p ∈ Finset.range n, Ls l' p = ∑ t ∈ Finset.range n, ((n:ℝ) - 1 - t) * l' (2*t+2) :=
      sum_range_sum_range (fun t => l' (2*t+2)) n
    have e4 : ∑ j ∈ Finset.range n, (l' (2*j+2) + l' (2*j+1)) * ((n:ℝ) - j - 1/2) =
        ∑ t ∈ Finset.range n, ((n:ℝ) - 1 - t) * l' (2*t+1) + ∑ t ∈ Finset.range n, ((n:ℝ) - 1 - t) * l' (2*t+2)
        + ∑ p ∈ Finset.range n, (l' (2*p+1) + l' (2*p+2)) / 2 := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro p _; ring
    rw [e2, e3, e4]
    simp
    ring

theorem smin_core {n : ℕ} (l : Fin (2 * n + 1) → ℝ) (M : ℝ) (hl0 : 0 < l 0)
    (hmono : StrictMono l) (hM : ∑ i, l i < M) (s : Fin (2 * n + 1) → ℝ)
    (hs : IsMinCost l M s) :
    commonCost l M s = kStar l ∧ Ordered l M s ∧ NoGaps l s ∧ mid l s 0 = M ∧
      (setA l M s).card = (setB l M s).card := by
  obtain ⟨s0, hs0, hc0⟩ := exists_opt l hl0 hmono M hM
  have h1 : commonCost l M s ≤ kStar l := by rw [← hc0]; exact hs.2 s0 hs0
  have h2 := (core_pos l hl0 hmono M s hs.1.2).1
  have hc : commonCost l M s = kStar l := le_antisymm h1 h2
  obtain ⟨a, b, c, _, e1, e2⟩ := struct_eq l hl0 hmono M s hs.1.2 hc
  exact ⟨hc, a, b, c, by rw [e1, e2]⟩

lemma cent_zero {n : ℕ} (l : Fin (2 * n + 1) → ℝ) (M : ℝ) (A B : Fin n → Fin (2 * n + 1))
    (hAB : IsBracket A B) : centered l M A B 0 = M - l 0 / 2 := by
  unfold centered
  have h1 : ¬ ∃ k, A k = 0 := fun ⟨k, hk⟩ => (hAB.2.2.2 k).1 hk
  have h2 : ¬ ∃ k, B k = 0 := fun ⟨k, hk⟩ => (hAB.2.2.2 k).2 hk
  rw [dif_neg h1, dif_neg h2]

lemma cent_A {n : ℕ} (l : Fin (2 * n + 1) → ℝ) (M : ℝ) (A B : Fin n → Fin (2 * n + 1))
    (hAB : IsBracket A B) (k : Fin n) :
    centered l M A B (A k) = M - l 0 / 2 - ∑ j ∈ Finset.univ.filter (fun j => j ≤ k), l (A j) := by
  unfold centered
  have hex : ∃ k', A k' = A k := ⟨k, rfl⟩
  rw [dif_pos hex]
  have : hex.choose = k := hAB.1 hex.choose_spec
  rw [this]

lemma cent_B {n : ℕ} (l : Fin (2 * n + 1) → ℝ) (M : ℝ) (A B : Fin n → Fin (2 * n + 1))
    (hAB : IsBracket A B) (k : Fin n) :
    centered l M A B (B k) = M + l 0 / 2 + ∑ j ∈ Finset.univ.filter (fun j => j < k), l (B j) := by
  unfold centered
  have h1 : ¬ ∃ k', A k' = B k := fun ⟨k', hk'⟩ => hAB.2.2.1 k' k hk'
  have hex : ∃ k', B k' = B k := ⟨k, rfl⟩
  rw [dif_neg h1, dif_pos hex]
  have : hex.choose = k := hAB.2.1 hex.choose_spec
  rw [this]

lemma sum_bracket {n : ℕ} (A B : Fin n → Fin (2 * n + 1)) (hAB : IsBracket A B)
    (f : Fin (2 * n + 1) → ℝ) :
    ∑ t, f t = f 0 + ∑ k, f (A k) + ∑ k, f (B k) := by
  classical
  have hdisj : Disjoint (Finset.univ.image A) (Finset.univ.image B) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ht ht'
    obtain ⟨i, rfl⟩ := ht
    obtain ⟨j, hj⟩ := ht'
    exact hAB.2.2.1 i j hj.symm
  have h0 : (0 : Fin (2 * n + 1)) ∉ (Finset.univ.image A ∪ Finset.univ.image B) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    constructor
    · rintro ⟨i, hi⟩; exact (hAB.2.2.2 i).1 hi
    · rintro ⟨i, hi⟩; exact (hAB.2.2.2 i).2 hi
  have hcard : (insert (0 : Fin (2 * n + 1)) (Finset.univ.image A ∪ Finset.univ.image B)).card
      = Fintype.card (Fin (2 * n + 1)) := by
    rw [Finset.card_insert_of_notMem h0, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hAB.1, Finset.card_image_of_injective _ hAB.2.1]
    simp; ring
  have hS := Finset.eq_univ_of_card _ hcard
  rw [← hS, Finset.sum_insert h0, Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => hAB.1 h),
    Finset.sum_image (fun x _ y _ h => hAB.2.1 h)]
  ring

lemma filter_le_split {n : ℕ} (f : Fin n → ℝ) (k : Fin n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ k), f j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < k), f j + f k := by
  have : Finset.univ.filter (fun j : Fin n => j ≤ k) = insert k (Finset.univ.filter (fun j : Fin n => j < k)) := by
    ext j; simp [le_iff_lt_or_eq, or_comm, eq_comm]
  rw [this, Finset.sum_insert (by simp), add_comm]

theorem bracket_cost {n : ℕ} (l : Fin (2 * n + 1) → ℝ) (hl0 : 0 < l 0) (hmono : StrictMono l)
    (M : ℝ) (A B : Fin n → Fin (2 * n + 1)) (hAB : IsBracket A B) :
    commonCost l M (centered l M A B) = ∑ k : Fin n,
      (l 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < k), (l (A j) + l (B j)) +
        (l (A k) + l (B k)) / 2) := by
  unfold commonCost
  rw [sum_bracket A B hAB]
  have hpos := l_pos l hl0 hmono
  have e0 : |M - mid l (centered l M A B) 0| = 0 := by
    unfold mid; rw [cent_zero l M A B hAB]; simp
  have eA : ∀ k, |M - mid l (centered l M A B) (A k)| =
      l 0 / 2 + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < k), l (A j) + l (A k) / 2 := by
    intro k
    unfold mid
    rw [cent_A l M A B hAB k, filter_le_split (fun j => l (A j)) k]
    have : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < k), l (A j) :=
      Finset.sum_nonneg (fun j _ => (hpos _).le)
    rw [abs_of_nonneg (by linarith [hpos (A k)])]
    ring
  have eB : ∀ k, |M - mid l (centered l M A B) (B k)| =
      l 0 / 2 + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < k), l (B j) + l (B k) / 2 := by
    intro k
    unfold mid
    rw [cent_B l M A B hAB k]
    have : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < k), l (B j) :=
      Finset.sum_nonneg (fun j _ => (hpos _).le)
    rw [abs_of_nonpos (by linarith [hpos (B k)])]
    ring
  rw [e0]
  simp only [eA, eB]
  rw [zero_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_add_distrib]
  ring

lemma bracket_swap {n : ℕ} (A B : Fin n → Fin (2 * n + 1)) (hAB : IsBracket A B) (i : Fin n) :
    IsBracket (Function.update A i (B i)) (Function.update B i (A i)) := by
  obtain ⟨hAi, hBi, hdis, hne⟩ := hAB
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b h
    simp only [Function.update_apply] at h
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
    · rw [if_pos ha, if_neg hb] at h; exact absurd h.symm (hdis b i)
    · rw [if_neg ha, if_pos hb] at h; exact absurd h (hdis a i)
    · rw [if_neg ha, if_neg hb] at h; exact hAi h
  · intro a b h
    simp only [Function.update_apply] at h
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
    · rw [if_pos ha, if_neg hb] at h; exact absurd h (hdis i b)
    · rw [if_neg ha, if_pos hb] at h; exact absurd h.symm (hdis i a)
    · rw [if_neg ha, if_neg hb] at h; exact hBi h
  · intro a b
    simp only [Function.update_apply]
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [if_pos ha, if_pos hb]; exact fun h => hdis i i h.symm
    · rw [if_pos ha, if_neg hb]; exact fun h => hb (hBi h).symm
    · rw [if_neg ha, if_pos hb]; exact fun h => ha (hAi h)
    · rw [if_neg ha, if_neg hb]; exact hdis a b
  · intro k
    simp only [Function.update_apply]
    by_cases hk : k = i
    · rw [if_pos hk, if_pos hk]; exact ⟨(hne i).2, (hne i).1⟩
    · rw [if_neg hk, if_neg hk]; exact hne k

theorem lemma5_core {n : ℕ} (l : Fin (2 * n + 1) → ℝ) (M : ℝ) (hl0 : 0 < l 0)
    (hmono : StrictMono l)
    (A B : Fin n → Fin (2 * n + 1)) (hAB : IsBracket A B) (i : Fin n) :
    commonCost l M (centered l M (Function.update A i (B i)) (Function.update B i (A i))) =
      commonCost l M (centered l M A B) := by
  rw [bracket_cost l hl0 hmono M _ _ (bracket_swap A B hAB i), bracket_cost l hl0 hmono M A B hAB]
  have hc : ∀ j, l (Function.update A i (B i) j) + l (Function.update B i (A i) j) = l (A j) + l (B j) := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [Function.update_apply, add_comm]
    · simp [Function.update_apply, hj]
  simp only [hc]

def Vset (n r : ℕ) : Finset (Fin n) := Finset.univ.filter (fun j => j.val < r)

def Uset {n : ℕ} (A B : Fin n → Fin (2 * n + 1)) (r : ℕ) : Finset (Fin (2 * n + 1)) :=
  insert 0 ((Vset n r).image A ∪ (Vset n r).image B)

lemma Vset_card (n r : ℕ) (h : r ≤ n) : (Vset n r).card = r := by
  have : (Vset n r).map Fin.valEmbedding = Finset.range r := by
    ext x
    simp only [Vset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  have h2 := congrArg Finset.card this
  simpa using h2

lemma Uset_zero_not {n : ℕ} (A B : Fin n → Fin (2 * n + 1)) (hAB : IsBracket A B) (r : ℕ) :
    (0 : Fin (2 * n + 1)) ∉ ((Vset n r).image A ∪ (Vset n r).image B) := by
  simp only [Finset.mem_union, Finset.mem_image, not_or]
  constructor
  · rintro ⟨i, _, hi⟩; exact (hAB.2.2.2 i).1 hi
  · rintro ⟨i, _, hi⟩; exact (hAB.2.2.2 i).2 hi

lemma Uset_disj {n : ℕ} (A B : Fin n → Fin (2 * n + 1)) (hAB : IsBracket A B) (r : ℕ) :
    Disjoint ((Vset n r).image A) ((Vset n r).image B) := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  simp only [Finset.mem_image] at ht ht'
  obtain ⟨i, _, rfl⟩ := ht
  obtain ⟨j, _, hj⟩ := ht'
  exact hAB.2.2.1 i j hj.symm

lemma Uset_card {n : ℕ} (A B : Fin n → Fin (2 * n + 1)) (hAB : IsBracket A B) (r : ℕ) (h : r ≤ n) :
    (Uset A B r).card = 2 * r + 1 := by
  unfold Uset
  rw [Finset.card_insert_of_notMem (Uset_zero_not A B hAB r), Finset.card_union_of_disjoint (Uset_disj A B hAB r),
    Finset.card_image_of_injective _ hAB.1, Finset.card_image_of_injective _ hAB.2.1, Vset_card n r h]
  ring

lemma Uset_sum {n : ℕ} (A B : Fin n → Fin (2 * n + 1)) (hAB : IsBracket A B) (r : ℕ)
    (f : Fin (2 * n + 1) → ℝ) :
    ∑ t ∈ Uset A B r, f t = f 0 + ∑ j ∈ Vset n r, (f (A j) + f (B j)) := by
  unfold Uset
  rw [Finset.sum_insert (Uset_zero_not A B hAB r), Finset.sum_union (Uset_disj A B hAB r),
    Finset.sum_image (fun x _ y _ h => hAB.1 h), Finset.sum_image (fun x _ y _ h => hAB.2.1 h),
    Finset.sum_add_distrib]

lemma extF_mono {n : ℕ} (l : Fin (2 * n + 1) → ℝ) (hmono : StrictMono l) :
    ∀ i j, i < j → j < 2 * n + 1 → extF l i < extF l j := by
  intro i j hij hj
  simp only [extF, dif_pos hj, dif_pos (lt_trans hij hj)]
  exact hmono (by simp [Fin.lt_def, hij])

lemma Gstar_sum (l' : ℕ → ℝ) (n : ℕ) :
    Gstar l' n = ∑ k ∈ Finset.range n, (Lsum l' (2*k+1) + Lsum l' (2*k+3)) / 2 := by
  induction n with
  | zero => simp [Gstar]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

lemma Uset_layer {n : ℕ} (l : Fin (2 * n + 1) → ℝ) (hl0 : 0 < l 0) (hmono : StrictMono l)
    (A B : Fin n → Fin (2 * n + 1)) (hAB : IsBracket A B) (r : ℕ) (h : r ≤ n) :
    Lsum (extF l) (2 * r + 1) ≤ l 0 + ∑ j ∈ Vset n r, (l (A j) + l (B j)) ∧
    (l 0 + ∑ j ∈ Vset n r, (l (A j) + l (B j)) = Lsum (extF l) (2 * r + 1) →
      (Uset A B r).image Fin.val = Finset.range (2 * r + 1)) := by
  have hcard : ((Uset A B r).image Fin.val).card = 2 * r + 1 := by
    rw [Finset.card_image_of_injective _ Fin.val_injective, Uset_card A B hAB r h]
  have hsum : ∑ i ∈ (Uset A B r).image Fin.val, extF l i = l 0 + ∑ j ∈ Vset n r, (l (A j) + l (B j)) := by
    rw [Finset.sum_image (fun x _ y _ h => Fin.val_injective h), ← Uset_sum A B hAB r l]
    exact Finset.sum_congr rfl (fun t _ => extF_val l t)
  have := layer (extF l) (2 * n + 1) (2 * r + 1) (by omega) (extF_mono l hmono)
    ((Uset A B r).image Fin.val)
    (by intro i hi; simp only [Finset.mem_image] at hi; obtain ⟨t, _, rfl⟩ := hi; exact t.isLt) hcard
  rw [hsum] at this
  exact ⟨this.1, fun heq => this.2 heq⟩

lemma Vset_succ (n r : ℕ) (hr : r < n) : Vset n (r + 1) = insert ⟨r, hr⟩ (Vset n r) := by
  ext j
  simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    rcases (show j.val = r ∨ j.val < r by omega) with h1 | h1
    · left; exact Fin.ext h1
    · right; exact h1
  · rintro (h | h)
    · rw [h]; simp
    · omega

theorem lemma6_core {n : ℕ} (l : Fin (2 * n + 1) → ℝ) (M : ℝ) (hl0 : 0 < l 0)
    (hmono : StrictMono l) (hM : ∑ i, l i < M) (A B : Fin n → Fin (2 * n + 1))
    (hAB : IsBracket A B) (hmin : IsMinCost l M (centered l M A B)) (i : Fin n) :
    ({A i, B i} : Finset (Fin (2 * n + 1))) = {evenTask i, oddTask i} := by
  classical
  have hc := (smin_core l M hl0 hmono hM _ hmin).1
  rw [bracket_cost l hl0 hmono M A B hAB, kStar_eq_Gstar, Gstar_sum] at hc
  set Sf : ℕ → ℝ := fun r => l 0 + ∑ j ∈ Vset n r, (l (A j) + l (B j)) with hSf
  set Lf : ℕ → ℝ := fun r => Lsum (extF l) (2 * r + 1) with hLf
  have hterm : ∀ k : Fin n, (l 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < k), (l (A j) + l (B j)) +
      (l (A k) + l (B k)) / 2) = (Sf k.val + Sf (k.val + 1)) / 2 := by
    intro k
    have e1 : Finset.univ.filter (fun j : Fin n => j < k) = Vset n k.val := by
      ext j; simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl
    have e2 : Sf (k.val + 1) = Sf k.val + (l (A k) + l (B k)) := by
      simp only [hSf]
      rw [Vset_succ n k.val k.isLt, Finset.sum_insert (by simp [Vset])]
      ring
    rw [e2, e1]
    simp only [hSf]
    ring
  have hL : ∀ k, Lsum (extF l) (2 * k + 3) = Lf (k + 1) := by
    intro k; simp only [hLf]; rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring]
  simp only [hterm] at hc
  rw [Fin.sum_univ_eq_sum_range (fun k => (Sf k + Sf (k + 1)) / 2) n] at hc
  simp only [hL] at hc
  have hD : ∀ r, r ≤ n → 0 ≤ Sf r - Lf r := by
    intro r hr
    have := (Uset_layer l hl0 hmono A B hAB r hr).1
    simp only [hSf, hLf]; linarith
  have hsum0 : ∑ k ∈ Finset.range n, ((Sf k - Lf k) + (Sf (k + 1) - Lf (k + 1))) / 2 = 0 := by
    have : ∑ k ∈ Finset.range n, ((Sf k - Lf k) + (Sf (k + 1) - Lf (k + 1))) / 2 =
        ∑ k ∈ Finset.range n, (Sf k + Sf (k + 1)) / 2 - ∑ k ∈ Finset.range n, (Lf k + Lf (k + 1)) / 2 := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _; ring
    rw [this, hc]; ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k hk => by
    have hk' := Finset.mem_range.mp hk
    have := hD k (by omega); have := hD (k+1) (by omega); linarith)).mp hsum0 i.val (by simp)
  have hi1 := hD i.val i.isLt.le
  have hi2 := hD (i.val + 1) i.isLt
  have hE1 : Sf i.val = Lf i.val := by linarith
  have hE2 : Sf (i.val + 1) = Lf (i.val + 1) := by linarith
  have hU1 := (Uset_layer l hl0 hmono A B hAB i.val i.isLt.le).2 hE1
  have hU2 := (Uset_layer l hl0 hmono A B hAB (i.val + 1) i.isLt).2 hE2
  rw [show 2 * (i.val + 1) + 1 = 2 * i.val + 3 by ring] at hU2
  -- A i and B i lie in the (i+1)-st layer but not in the i-th layer
  have hAin : A i ∈ Uset A B (i.val + 1) := by
    simp only [Uset, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Vset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    right; left; exact ⟨i, by omega, rfl⟩
  have hBin : B i ∈ Uset A B (i.val + 1) := by
    simp only [Uset, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Vset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    right; right; exact ⟨i, by omega, rfl⟩
  have hAnot : A i ∉ Uset A B i.val := by
    simp only [Uset, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Vset, Finset.mem_filter,
      Finset.mem_univ, true_and, not_or]
    refine ⟨(hAB.2.2.2 i).1, ?_, ?_⟩
    · rintro ⟨j, hj, hjA⟩
      have := hAB.1 hjA
      subst this; omega
    · rintro ⟨j, _, hjB⟩
      exact hAB.2.2.1 i j hjB.symm
  have hBnot : B i ∉ Uset A B i.val := by
    simp only [Uset, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Vset, Finset.mem_filter,
      Finset.mem_univ, true_and, not_or]
    refine ⟨(hAB.2.2.2 i).2, ?_, ?_⟩
    · rintro ⟨j, _, hjA⟩
      exact hAB.2.2.1 j i hjA
    · rintro ⟨j, hj, hjB⟩
      have := hAB.2.1 hjB
      subst this; omega
  have hval : ∀ t : Fin (2 * n + 1), t ∈ Uset A B (i.val + 1) → t ∉ Uset A B i.val →
      t.val = 2 * i.val + 1 ∨ t.val = 2 * i.val + 2 := by
    intro t h1 h2
    have m1 : t.val ∈ Finset.range (2 * i.val + 3) := by
      rw [← hU2]; exact Finset.mem_image_of_mem _ h1
    have m2 : t.val ∉ Finset.range (2 * i.val + 1) := by
      rw [← hU1]
      intro hm
      obtain ⟨t', ht', htt⟩ := Finset.mem_image.mp hm
      have : t' = t := Fin.val_injective htt
      exact h2 (this ▸ ht')
    simp only [Finset.mem_range] at m1 m2
    omega
  have hAv := hval _ hAin hAnot
  have hBv := hval _ hBin hBnot
  have hABne : A i ≠ B i := fun h => hAB.2.2.1 i i h
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    have hmem : ∀ u : Fin (2 * n + 1), (u.val = 2 * i.val + 1 ∨ u.val = 2 * i.val + 2) →
        u = evenTask i ∨ u = oddTask i := by
      intro u hu
      rcases hu with h | h
      · right; exact Fin.ext (by simp [oddTask, h])
      · left; exact Fin.ext (by simp [evenTask, h])
    rcases ht with rfl | rfl
    · exact hmem _ hAv
    · exact hmem _ hBv
  · rw [Finset.card_pair hABne]
    exact Finset.card_le_two

end GTWSched.NPC

open GTWSched.NPC


theorem solution {n : ℕ} (l : Fin (2 * n + 1) → ℝ) (M : ℝ) (hl0 : 0 < l 0)
    (hmono : StrictMono l) (hM : ∑ i, l i < M) (A B : Fin n → Fin (2 * n + 1))
    (hAB : IsBracket A B) (hmin : IsMinCost l M (centered l M A B)) (i : Fin n) :
    ({A i, B i} : Finset (Fin (2 * n + 1))) = {evenTask i, oddTask i} := by
  exact lemma6_core l M hl0 hmono hM A B hAB hmin i
