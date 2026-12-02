-- Prove2me | solution 1 for NonadaptiveSFT.lemma_31
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:20:07.224176+00:00
-- url     : https://prove2.me/submissions/bb996f18-36c5-4d30-8460-e5b01502df1b

import Mathlib
import Definitions.hex_14.hex_4f.Def_NonadaptiveSFT_Fourier

section
open scoped BigOperators

namespace NonadaptiveSFT.Dev.Lemma31

open NonadaptiveSFT

variable {ι : Type*} [Fintype ι]

open Classical in
/-- Beaters of `f`. -/
noncomputable def beat (key : ι → ℕ) (Y : ι → ℂ) (f : ι) : Finset ι :=
  Finset.univ.filter fun g => ‖Y f‖ < ‖Y g‖ ∨ (‖Y g‖ = ‖Y f‖ ∧ key g < key f)

lemma mem_selected (key : ι → ℕ) (k : ℕ) (Y : ι → ℂ) (f : ι) :
    f ∈ selected key k Y ↔ (beat key Y f).card < k := by
  classical
  unfold selected beat
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma beat_subset (key : ι → ℕ) (Y : ι → ℂ) (i j : ι) (h : ‖Y i‖ < ‖Y j‖) :
    beat key Y j ⊆ beat key Y i := by
  classical
  intro g hg
  unfold beat at *
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
  rcases hg with hg | ⟨hg, _⟩
  · exact Or.inl (lt_trans h hg)
  · exact Or.inl (hg ▸ h)

lemma sel_mono (key : ι → ℕ) (k : ℕ) (Y : ι → ℂ) (i j : ι)
    (hi : i ∈ selected key k Y) (hj : j ∉ selected key k Y) : ‖Y j‖ ≤ ‖Y i‖ := by
  by_contra h
  rw [not_le] at h
  rw [mem_selected] at hi hj
  have := Finset.card_le_card (beat_subset key Y i j h)
  omega

lemma beat_total (key : ι → ℕ) (hkey : Function.Injective key) (Y : ι → ℂ) (f g : ι)
    (hfg : f ≠ g) : g ∈ beat key Y f ∨ f ∈ beat key Y g := by
  classical
  unfold beat
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hk : key f ≠ key g := fun h => hfg (hkey h)
  rcases lt_trichotomy ‖Y f‖ ‖Y g‖ with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_or_gt_of_ne hk with h2 | h2
    · exact Or.inr (Or.inr ⟨h, h2⟩)
    · exact Or.inl (Or.inr ⟨h.symm, h2⟩)
  · exact Or.inr (Or.inl h)

lemma beat_trans (key : ι → ℕ) (Y : ι → ℂ) (f g : ι) (h : g ∈ beat key Y f) :
    beat key Y g ⊆ beat key Y f := by
  classical
  intro x hx
  unfold beat at *
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
  rcases h with h | ⟨h1, h2⟩ <;> rcases hx with hx | ⟨hx1, hx2⟩
  · exact Or.inl (lt_trans h hx)
  · exact Or.inl (hx1 ▸ h)
  · exact Or.inl (h1 ▸ hx)
  · exact Or.inr ⟨hx1.trans h1, lt_trans hx2 h2⟩

lemma beat_self (key : ι → ℕ) (Y : ι → ℂ) (f : ι) : f ∉ beat key Y f := by
  classical
  unfold beat
  simp

lemma beat_inj (key : ι → ℕ) (hkey : Function.Injective key) (Y : ι → ℂ) :
    Function.Injective fun f => (beat key Y f).card := by
  intro f g hfg
  by_contra hne
  simp only at hfg
  rcases beat_total key hkey Y f g hne with h | h
  · have hs : beat key Y g ⊂ beat key Y f :=
      Finset.ssubset_iff_subset_ne.2 ⟨beat_trans key Y f g h, fun e => by
        rw [← e] at h; exact beat_self key Y g h⟩
    have := Finset.card_lt_card hs
    omega
  · have hs : beat key Y f ⊂ beat key Y g :=
      Finset.ssubset_iff_subset_ne.2 ⟨beat_trans key Y g f h, fun e => by
        rw [← e] at h; exact beat_self key Y f h⟩
    have := Finset.card_lt_card hs
    omega

lemma card_selected (key : ι → ℕ) (hkey : Function.Injective key) (Y : ι → ℂ) (k : ℕ)
    (hk : k ≤ Fintype.card ι) : (selected key k Y).card = k := by
  classical
  set r : ι → ℕ := fun f => (beat key Y f).card with hr
  have hinj : Function.Injective r := beat_inj key hkey Y
  have hlt : ∀ f, r f < Fintype.card ι := by
    intro f
    have : beat key Y f ⊆ Finset.univ.erase f := fun g hg => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl; exact beat_self key Y _ hg
    have h2 := Finset.card_le_card this
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h2
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨f⟩
    simp only [hr]; omega
  have himg : Finset.univ.image r = Finset.range (Fintype.card ι) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨f, rfl⟩ := hx
      exact Finset.mem_range.2 (hlt f)
    · rw [Finset.card_image_of_injective _ hinj]; simp
  have : (selected key k Y).image r = Finset.range k := by
    ext x
    simp only [Finset.mem_image, mem_selected, Finset.mem_range]
    constructor
    · rintro ⟨f, hf, rfl⟩; exact hf
    · intro hx
      have : x ∈ Finset.univ.image r := by rw [himg]; exact Finset.mem_range.2 (by omega)
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at this
      obtain ⟨f, rfl⟩ := this
      exact ⟨f, hx, rfl⟩
  have h2 := congrArg Finset.card this
  rw [Finset.card_image_of_injective _ hinj] at h2
  simpa using h2

lemma l2_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) : l2 v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  unfold l2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]

lemma norm_le_linf {ι : Type*} [Fintype ι] (v : ι → ℂ) (i : ι) : ‖v i‖ ≤ linf v := by
  unfold linf
  have : (‖v i‖₊ : NNReal) ≤ Finset.univ.sup fun i => ‖v i‖₊ := Finset.le_sup (f := fun i => ‖v i‖₊) (Finset.mem_univ i)
  exact_mod_cast this

lemma linf_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ linf v := by
  unfold linf; exact NNReal.coe_nonneg _

theorem main (key : ι → ℕ) (hkey : Function.Injective key)
    (Y Z : ι → ℂ) (k : ℕ) (hk : 1 ≤ k) (hkN : k < Fintype.card ι) :
    l2 (Y - Hk key k Z) ^ 2 ≤
      sigma key k Y ^ 2 + 4 * Real.sqrt k * sigma key k Y * linf (Y - Z) +
        5 * k * linf (Y - Z) ^ 2 := by
  classical
  set S := selected key k Z with hS
  set T := selected key k Y with hT
  set Δ := linf (Y - Z) with hΔ
  have hΔ0 : 0 ≤ Δ := linf_nonneg _
  have hSc : S.card = k := card_selected key hkey Z k hkN.le
  have hTc : T.card = k := card_selected key hkey Y k hkN.le
  have hYZ : ∀ i, ‖Y i - Z i‖ ≤ Δ := fun i => norm_le_linf (Y - Z) i
  -- sigma
  have hsig : sigma key k Y ^ 2 = ∑ i ∈ Tᶜ, ‖Y i‖ ^ 2 := by
    unfold sigma
    rw [l2_sq, ← Finset.sum_compl_add_sum T]
    have h1 : ∑ i ∈ T, ‖(Y - Hk key k Y) i‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [Hk, ← hT, hi]
    rw [h1, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have : i ∉ T := by simpa using hi
    simp [Hk, ← hT, this]
  -- error
  have hE : l2 (Y - Hk key k Z) ^ 2 =
      ∑ i ∈ Sᶜ, ‖Y i‖ ^ 2 + ∑ i ∈ S, ‖Y i - Z i‖ ^ 2 := by
    rw [l2_sq, ← Finset.sum_compl_add_sum S]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have : i ∉ S := by simpa using hi
      simp [Hk, ← hS, this]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [Hk, ← hS, hi]
  have hE2 : ∑ i ∈ S, ‖Y i - Z i‖ ^ 2 ≤ k * Δ ^ 2 := by
    calc ∑ i ∈ S, ‖Y i - Z i‖ ^ 2 ≤ ∑ i ∈ S, Δ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hYZ i) 2
      _ = k * Δ ^ 2 := by simp [hSc]
  -- rearrangement
  set σ2 := ∑ i ∈ Tᶜ, ‖Y i‖ ^ 2 with hσ2
  have hrear : ∑ i ∈ Sᶜ, ‖Y i‖ ^ 2 =
      σ2 - ∑ i ∈ S \ T, ‖Y i‖ ^ 2 + ∑ i ∈ T \ S, ‖Y i‖ ^ 2 := by
    have e1 := Finset.sum_inter_add_sum_sdiff (Sᶜ) T (fun i => ‖Y i‖ ^ 2)
    have e2 := Finset.sum_inter_add_sum_sdiff (Tᶜ) S (fun i => ‖Y i‖ ^ 2)
    have h1 : Sᶜ ∩ T = T \ S := by ext; simp [and_comm]
    have h2 : Tᶜ ∩ S = S \ T := by ext; simp [and_comm]
    have h3 : Sᶜ \ T = Tᶜ \ S := by ext; simp; tauto
    rw [h1, h3] at e1
    rw [h2] at e2
    rw [hσ2]; linarith
  have hm : (S \ T).card = (T \ S).card := Finset.card_sdiff_comm (by rw [hSc, hTc])
  have hm2 : (S \ T).card ≤ k := hSc ▸ Finset.card_le_card Finset.sdiff_subset
  have hsub : ∑ i ∈ S \ T, ‖Y i‖ ^ 2 ≤ σ2 := by
    rw [hσ2]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi; simp at hi ⊢; exact hi.2
    · intros; positivity
  have hcore : ∑ i ∈ T \ S, ‖Y i‖ ^ 2 - ∑ i ∈ S \ T, ‖Y i‖ ^ 2 ≤
      4 * Real.sqrt k * Real.sqrt σ2 * Δ + 4 * k * Δ ^ 2 := by
    rcases (S \ T).eq_empty_or_nonempty with he | hne
    · have : T \ S = ∅ := by
        rw [← Finset.card_eq_zero, ← hm, he]; rfl
      rw [he, this]; simp
      positivity
    · obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image (S \ T) (fun i => ‖Y i‖) hne
      set a0 := ‖Y i0‖ with ha0
      have hpair : ∀ j ∈ T \ S, ‖Y j‖ ≤ a0 + 2 * Δ := by
        intro j hj
        simp only [Finset.mem_sdiff] at hj hi0
        have h1 := sel_mono key k Z i0 j hi0.1 hj.2
        have h2 := hYZ j
        have h3 := hYZ i0
        have h4 : ‖Y j‖ ≤ ‖Z j‖ + ‖Y j - Z j‖ := by
          calc ‖Y j‖ = ‖Z j + (Y j - Z j)‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        have h5 : ‖Z i0‖ ≤ ‖Y i0‖ + ‖Y i0 - Z i0‖ := by
          calc ‖Z i0‖ = ‖Y i0 + (Z i0 - Y i0)‖ := by ring_nf
            _ ≤ ‖Y i0‖ + ‖Z i0 - Y i0‖ := norm_add_le _ _
            _ = _ := by rw [norm_sub_rev]
        linarith
      have ha00 : 0 ≤ a0 := norm_nonneg _
      set m : ℕ := (S \ T).card with hmdef
      have hb : ∑ i ∈ T \ S, ‖Y i‖ ^ 2 ≤ m * (a0 + 2 * Δ) ^ 2 := by
        calc ∑ i ∈ T \ S, ‖Y i‖ ^ 2 ≤ ∑ i ∈ T \ S, (a0 + 2 * Δ) ^ 2 :=
              Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _) (hpair j hj) 2
          _ = m * (a0 + 2 * Δ) ^ 2 := by simp [← hm]
      have ha : (m : ℝ) * a0 ^ 2 ≤ ∑ i ∈ S \ T, ‖Y i‖ ^ 2 := by
        calc (m : ℝ) * a0 ^ 2 = ∑ i ∈ S \ T, a0 ^ 2 := by simp [hmdef]
          _ ≤ _ := Finset.sum_le_sum fun i hi =>
              pow_le_pow_left₀ ha00 (hmin i hi) 2
      have hsum : (m : ℝ) * a0 ≤ ∑ i ∈ S \ T, ‖Y i‖ := by
        calc (m : ℝ) * a0 = ∑ i ∈ S \ T, a0 := by simp [hmdef]
          _ ≤ _ := Finset.sum_le_sum fun i hi => hmin i hi
      have hcs : (∑ i ∈ S \ T, ‖Y i‖) ^ 2 ≤ m * ∑ i ∈ S \ T, ‖Y i‖ ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := S \ T) (f := fun i => ‖Y i‖)
        simpa [hmdef] using this
      have hmk : (m : ℝ) ≤ k := by exact_mod_cast hm2
      have hm0 : (0 : ℝ) ≤ m := by positivity
      have hsq0 : 0 ≤ Real.sqrt σ2 := Real.sqrt_nonneg _
      have hσ20 : 0 ≤ σ2 := Finset.sum_nonneg fun i _ => by positivity
      -- m a0 ≤ sqrt k sqrt σ2
      have hma : (m : ℝ) * a0 ≤ Real.sqrt k * Real.sqrt σ2 := by
        rw [← Real.sqrt_mul (by positivity)]
        apply Real.le_sqrt_of_sq_le
        have hs0 : 0 ≤ ∑ i ∈ S \ T, ‖Y i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
        have : ((m : ℝ) * a0) ^ 2 ≤ (∑ i ∈ S \ T, ‖Y i‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsum 2
        have h6 : (m : ℝ) * ∑ i ∈ S \ T, ‖Y i‖ ^ 2 ≤ k * σ2 :=
          mul_le_mul hmk hsub (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
        linarith
      nlinarith [mul_nonneg hΔ0 ha00, mul_nonneg hΔ0 hm0, mul_nonneg (mul_nonneg hΔ0 hΔ0) hm0,
        mul_le_mul_of_nonneg_left hma hΔ0, mul_le_mul_of_nonneg_right hmk (sq_nonneg Δ)]
  have hs0 : 0 ≤ sigma key k Y := by unfold sigma l2; exact Real.sqrt_nonneg _
  have hs2 : sigma key k Y ^ 2 = σ2 := hsig
  have hsqrt : Real.sqrt σ2 = sigma key k Y := by
    rw [← hs2, Real.sqrt_sq hs0]
  rw [hsqrt] at hcore
  rw [hE, hrear]
  rw [← hs2]
  linarith [hcore, hE2]

end NonadaptiveSFT.Dev.Lemma31

namespace NonadaptiveSFT

theorem chk_lemma_31 {ι : Type*} [Fintype ι] (key : ι → ℕ) (hkey : Function.Injective key)
    (Y Ypre : ι → ℂ) (k : ℕ) (hk : 1 ≤ k) (hkN : k < Fintype.card ι) :
    l2 (Y - Hk key k Ypre) ^ 2 ≤
      sigma key k Y ^ 2 + 4 * Real.sqrt k * sigma key k Y * linf (Y - Ypre) +
        5 * k * linf (Y - Ypre) ^ 2 :=
  Dev.Lemma31.main key hkey Y Ypre k hk hkN

end NonadaptiveSFT
end

theorem solution : type_of% @NonadaptiveSFT.chk_lemma_31 := @NonadaptiveSFT.chk_lemma_31
