-- Prove2me | solution 1 for AlmostLinSubsetSum.Main.lemma_9_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T05:20:33.357542+00:00
-- url     : https://prove2.me/submissions/5aa0ffca-c700-4983-b430-fcbf1b8f5f92
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_e2.hex_2d.Thm_AlmostLinSubsetSum_Main_theorem_9_A

set_option autoImplicit false

open scoped BigOperators

namespace AlmostLinSubsetSum.Main

private noncomputable def interval (a b : ℤ) (u : ℝ) : Finset ℤ :=
  Finset.Icc ⌈u * (a : ℝ)⌉ ⌊u * (b : ℝ)⌋

private lemma mem_interval {a b x : ℤ} {u : ℝ} :
    x ∈ interval a b u ↔ u * (a : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ u * (b : ℝ) := by
  simp [interval, Int.ceil_le, Int.le_floor]

private lemma interval_bounds {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) {u : ℝ} (hu : 0 ≤ u) :
    let N : ℝ := (interval a b u).card
    1 ≤ N ∧ N ≤ u * ((b : ℝ) - (a : ℝ)) + 1 ∧ u * ((b : ℝ) - (a : ℝ)) ≤ 2 * N := by
  have haR : (a : ℝ) ≤ 0 := by exact_mod_cast ha
  have hbR : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hz : (0 : ℤ) ∈ interval a b u := mem_interval.mpr
    ⟨by simpa using mul_nonpos_of_nonneg_of_nonpos hu haR, by simpa using mul_nonneg hu hbR⟩
  have hcard : 1 ≤ (interval a b u).card :=
    Finset.one_le_card.mpr ⟨0, hz⟩
  have hcardR : (1 : ℝ) ≤ (interval a b u).card := by exact_mod_cast hcard
  have hz' := Finset.mem_Icc.mp (show (0 : ℤ) ∈ Finset.Icc _ _ from hz)
  have hab : ⌈u * (a : ℝ)⌉ ≤ ⌊u * (b : ℝ)⌋ + 1 := by omega
  have hN : ((interval a b u).card : ℝ) =
      (⌊u * (b : ℝ)⌋ : ℝ) + 1 - (⌈u * (a : ℝ)⌉ : ℝ) := by
    have hN' := Int.card_Icc_of_le _ _ hab
    exact_mod_cast hN'
  have hf₁ := Int.floor_le (u * (b : ℝ))
  have hf₂ := Int.lt_floor_add_one (u * (b : ℝ))
  have hc₁ := Int.le_ceil (u * (a : ℝ))
  have hc₂ := Int.ceil_lt_add_one (u * (a : ℝ))
  exact ⟨hcardR, by linarith [mul_sub u (b : ℝ) (a : ℝ)],
    by linarith [mul_sub u (b : ℝ) (a : ℝ)]⟩

private lemma interval_growth {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {c s t : ℝ} (hc : 0 < c) (hs : 0 < s) (hst : s ≤ t) :
    ((interval a b t).card : ℝ) ≤
      ((1 + 2 / c) * (t / s)) * (interval a b (c * s)).card := by
  have ht : 0 ≤ t := le_trans hs.le hst
  obtain ⟨hmin, _, hwidth⟩ := interval_bounds ha hb (mul_nonneg hc.le hs.le)
  obtain ⟨_, hmax, _⟩ := interval_bounds ha hb ht
  have hscale : 0 ≤ t / (c * s) := div_nonneg ht (mul_nonneg hc.le hs.le)
  have hwidth' := mul_le_mul_of_nonneg_left hwidth hscale
  have heq : t / (c * s) * (c * s * ((b : ℝ) - (a : ℝ))) =
      t * ((b : ℝ) - (a : ℝ)) := by
    field_simp
  have hone : 1 ≤ t / s := (le_div_iff₀ hs).2 (by simpa using hst)
  have hN := mul_le_mul_of_nonneg_right hone
    (show (0 : ℝ) ≤ (interval a b (c * s)).card by positivity)
  have hscale' : t / (c * s) * 2 = (2 / c) * (t / s) := by
    field_simp
  rw [heq, ← mul_assoc, hscale'] at hwidth'
  rw [add_mul, one_mul, add_mul]
  linarith

private noncomputable def grid (P : GAP) (u : ℝ) : Finset (Fin P.rank → ℤ) :=
  Fintype.piFinset fun j => interval ⌈P.lo j⌉ ⌊P.hi j⌋ u

private lemma mem_grid {P : GAP} {u : ℝ} {x : Fin P.rank → ℤ} :
    x ∈ grid P u ↔ ∀ j,
      u * (⌈P.lo j⌉ : ℤ) ≤ (x j : ℝ) ∧ (x j : ℝ) ≤ u * (⌊P.hi j⌋ : ℤ) := by
  simp [grid, Fintype.mem_piFinset, mem_interval]

private lemma mem_dilatedPoints {P : GAP} {u : ℝ} (hu : 0 < u) {x : Fin P.rank → ℤ} :
    x ∈ P.dilatedPoints u ↔ ∀ j,
      u * P.lo j ≤ (x j : ℝ) ∧ (x j : ℝ) ≤ u * P.hi j := by
  change (∃ y ∈ P.coeffBox, u • y = toReal x) ↔ _
  constructor
  · rintro ⟨y, hy, heq⟩ j
    have hj : u * y j = (x j : ℝ) := congrFun heq j
    obtain ⟨hl, hh⟩ := hy j
    rw [← hj]
    exact ⟨mul_le_mul_of_nonneg_left hl hu.le, mul_le_mul_of_nonneg_left hh hu.le⟩
  · intro h
    refine ⟨fun j => (x j : ℝ) / u, ?_, ?_⟩
    · intro j
      exact ⟨(le_div_iff₀ hu).2 (by simpa [mul_comm] using (h j).1),
        (div_le_iff₀ hu).2 (by simpa [mul_comm] using (h j).2)⟩
    · funext j
      change u * ((x j : ℝ) / u) = (x j : ℝ)
      field_simp

private lemma grid_subset {P : GAP} {u : ℝ} (hu : 0 < u) :
    (grid P u : Set (Fin P.rank → ℤ)) ⊆ P.dilatedPoints u := by
  intro x hx
  rw [mem_dilatedPoints hu]
  intro j
  obtain ⟨hl, hh⟩ := mem_grid.mp hx j
  exact ⟨(mul_le_mul_of_nonneg_left (Int.le_ceil _) hu.le).trans hl,
    hh.trans (mul_le_mul_of_nonneg_left (Int.floor_le _) hu.le)⟩

private lemma kFold_subset_gridImage {P : GAP} (hP : P.IsCentered)
    {A : Set ℤ} (hA : A ⊆ P.carrier) {t : ℕ} :
    kFold t A ⊆ P.ρ '' (grid P t : Set (Fin P.rank → ℤ)) := by
  classical
  intro x hx
  obtain ⟨f, hf, rfl⟩ := hx
  have hy : ∀ i, ∃ y ∈ P.dilatedPoints 1, P.ρ y = f i := by
    intro i
    obtain ⟨y, hy, heq⟩ := hA (hf i)
    exact ⟨y, hy, by simpa [hP.1] using heq⟩
  choose y hy heq using hy
  refine ⟨∑ i, y i, ?_, ?_⟩
  · change (∑ i, y i) ∈ grid P t
    rw [mem_grid]
    intro j
    have hyj : ∀ i, ⌈P.lo j⌉ ≤ y i j ∧ y i j ≤ ⌊P.hi j⌋ := by
      intro i
      have hj := (mem_dilatedPoints (by norm_num : (0 : ℝ) < 1)).1 (hy i) j
      exact ⟨Int.ceil_le.mpr (by simpa using hj.1), Int.le_floor.mpr (by simpa using hj.2)⟩
    have hlo := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t)))
      (fun i _ => (hyj i).1)
    have hhi := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t)))
      (fun i _ => (hyj i).2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlo hhi
    rw [Finset.sum_apply]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => heq i

private lemma finite_kFold {L t : ℕ} {A : Set ℤ} (hA : A ⊆ Set.Icc (0 : ℤ) L) :
    (kFold t A).Finite := by
  refine (Set.finite_Icc (0 : ℤ) ((t : ℤ) * L)).subset ?_
  rintro x ⟨f, hf, rfl⟩
  constructor
  · exact Finset.sum_nonneg (fun i _ => (hA (hf i)).1)
  · calc
      ∑ i, f i ≤ ∑ _i : Fin t, (L : ℤ) :=
        Finset.sum_le_sum fun i _ => (hA (hf i)).2
      _ = (t : ℤ) * L := by simp

private lemma grid_growth {P : GAP} (hP : P.IsCentered) {c s t : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hst : s ≤ t) {r : ℕ} (hr : P.rank ≤ r) :
    ((grid P t).card : ℝ) ≤ ((1 + 2 / c) * (t / s)) ^ r * (grid P (c * s)).card := by
  have hq : (1 : ℝ) ≤ (1 + 2 / c) * (t / s) := by
    have h₁ : (1 : ℝ) ≤ 1 + 2 / c := by have := div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc.le; linarith
    have h₂ : (1 : ℝ) ≤ t / s := (le_div_iff₀ hs).2 (by simpa using hst)
    simpa using mul_le_mul h₁ h₂ (by norm_num) (by linarith)
  unfold grid
  simp only [Fintype.card_piFinset, Nat.cast_prod]
  calc
    _ ≤ ∏ j : Fin P.rank, ((1 + 2 / c) * (t / s)) *
        ((interval ⌈P.lo j⌉ ⌊P.hi j⌋ (c * s)).card : ℝ) := by
      apply Finset.prod_le_prod
      · intro j _
        positivity
      · intro j _
        exact interval_growth (Int.ceil_le.mpr (by simpa using (hP.2 j).1))
          (Int.le_floor.mpr (by simpa using (hP.2 j).2)) hc hs hst
    _ = ((1 + 2 / c) * (t / s)) ^ P.rank *
        ∏ j : Fin P.rank, ((interval ⌈P.lo j⌉ ⌊P.hi j⌋ (c * s)).card : ℝ) := by
      rw [Finset.prod_mul_distrib]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq hr) (by positivity)


private lemma sumset_growth {P : GAP} (hP : P.IsCentered) {L s t r : ℕ} {c : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hst : s ≤ t) (hr : P.rank ≤ r)
    {A : Set ℤ} (hA : A ⊆ Set.Icc (0 : ℤ) L) (hcover : A ⊆ P.carrier)
    (hinj : P.IsDilateProper (c * s))
    {z : ℤ} (htranslate : intTranslate z (P.dilateSet (c * s)) ⊆ kFold s A) :
    ((kFold t A).ncard : ℝ) ≤ ((1 + 2 / c) * ((t : ℝ) / s)) ^ r * (kFold s A).ncard := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hstR : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hupper : (kFold t A).ncard ≤ (grid P t).card :=
    (Set.ncard_le_ncard (kFold_subset_gridImage hP hcover)
      ((grid P t).finite_toSet.image P.ρ)).trans (by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_image_le (grid P t).finite_toSet)
  have hsmall : (grid P (c * s) : Set (Fin P.rank → ℤ)) ⊆ P.dilatedPoints (c * s) :=
    grid_subset (mul_pos hc hsR)
  have hlower : (grid P (c * s)).card ≤ (kFold s A).ncard := by
    let f : (Fin P.rank → ℤ) → ℤ := fun x => z + P.ρ x
    have hInj : Set.InjOn f (grid P (c * s) : Set (Fin P.rank → ℤ)) := by
      intro x hx y hy heq
      exact hinj (hsmall hx) (hsmall hy) (Int.add_left_cancel heq)
    have hSub : f '' (grid P (c * s) : Set (Fin P.rank → ℤ)) ⊆ kFold s A := by
      rintro _ ⟨x, hx, rfl⟩
      exact htranslate ⟨P.ρ x, ⟨x, hsmall hx, rfl⟩, rfl⟩
    rw [← Set.ncard_coe_finset, ← hInj.ncard_image]
    exact Set.ncard_le_ncard hSub (finite_kFold hA)
  have hu : ((kFold t A).ncard : ℝ) ≤ (grid P t).card := by exact_mod_cast hupper
  have hl : ((grid P (c * s)).card : ℝ) ≤ (kFold s A).ncard := by exact_mod_cast hlower
  exact hu.trans ((grid_growth hP hc hsR hstR hr).trans
    (mul_le_mul_of_nonneg_left hl (by positivity)))


theorem _root_.solution :
    ∀ α : ℝ, 0 < α →
    ∃ rα : ℕ, ∃ c' : ℝ, 0 < c' ∧ ∃ cα : ℝ, 0 < cα ∧ cα ≤ c' ∧ ∃ s₀ : ℕ,
    (∀ (L : ℕ) (X : Set ℤ), X ⊆ Set.Icc (0 : ℤ) L → (0 : ℤ) ∈ X →
      ∀ s : ℕ, s₀ ≤ s → (L : ℝ) ^ α ≤ (s : ℝ) →
        ∃ P : GAP, P.IsCentered ∧ P.rank ≤ rα ∧ X ⊆ P.carrier ∧
          P.IsDilateProper (c' * s) ∧
          ∃ z : ℤ, intTranslate z (P.dilateSet (c' * s)) ⊆ kFold s X) ∧
    (∀ b : ℕ, 1 ≤ b → ∃ Cb : ℝ,
      ∀ (L : ℕ) (A : Set ℤ), A ⊆ Set.Icc (0 : ℤ) L → (0 : ℤ) ∈ A →
      ∀ s : ℕ, s₀ ≤ s → (L : ℝ) ^ α ≤ (s : ℝ) →
        ((kFold (b * s) A).ncard : ℝ) ≤ Cb * (kFold s A).ncard) ∧
    (∀ (L : ℕ) (A : Set ℤ), A ⊆ Set.Icc (0 : ℤ) L → (0 : ℤ) ∈ A →
      ∀ s : ℕ, s₀ ≤ s → (L : ℝ) ^ α ≤ (s : ℝ) →
      ∀ t : ℕ, s ≤ t →
        cα * ((s : ℝ) / t) ^ rα * (kFold t A).ncard ≤ ((kFold s A).ncard : ℝ)) := by
  intro α hα
  obtain ⟨r, c, hc, s₀, hstructure⟩ := theorem_9_A α hα
  let K : ℝ := 1 + 2 / c
  have hK : 0 < K := by dsimp [K]; positivity
  let cα := min c (K ^ r)⁻¹
  have hcα : 0 < cα := lt_min hc (by positivity)
  have hcαK : cα * K ^ r ≤ 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
      (inv_mul_cancel₀ (pow_ne_zero _ hK.ne'))
  have growth :
      ∀ (L : ℕ) (A : Set ℤ), A ⊆ Set.Icc (0 : ℤ) L → (0 : ℤ) ∈ A →
        ∀ s : ℕ, max s₀ 1 ≤ s → (L : ℝ) ^ α ≤ (s : ℝ) →
        ∀ t : ℕ, s ≤ t →
          cα * ((s : ℝ) / t) ^ r * (kFold t A).ncard ≤ ((kFold s A).ncard : ℝ) := by
    intro L A hA hzero s hs hpow t hst
    have hspos : 0 < s := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hs)
    obtain ⟨P, hP, hr, hcover, hinj, z, htranslate⟩ :=
      hstructure L A hA hzero s ((le_max_left _ _).trans hs) hpow
    have hgrowth := sumset_growth hP hc hspos hst hr hA hcover hinj htranslate
    have hsR : (0 : ℝ) < s := by exact_mod_cast hspos
    have htR : (0 : ℝ) < t := by exact_mod_cast (hspos.trans_le hst)
    have hrCancel : ((s : ℝ) / t) ^ r * (K * ((t : ℝ) / s)) ^ r = K ^ r := by
      rw [← mul_pow]
      congr 1
      field_simp
    calc
      _ ≤ cα * ((s : ℝ) / t) ^ r *
          ((K * ((t : ℝ) / s)) ^ r * (kFold s A).ncard) :=
        mul_le_mul_of_nonneg_left hgrowth (by positivity)
      _ = (cα * K ^ r) * (kFold s A).ncard := by
        rw [mul_assoc cα, ← mul_assoc (((s : ℝ) / t) ^ r), hrCancel, mul_assoc]
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hcαK
          (show (0 : ℝ) ≤ (kFold s A).ncard by positivity)
  refine ⟨r, c, hc, cα, hcα, min_le_left _ _, max s₀ 1, ?_, ?_, growth⟩
  · intro L X hX hzero s hs
    exact hstructure L X hX hzero s ((le_max_left _ _).trans hs)
  · intro b hb
    have hbR : (0 : ℝ) < b := by exact_mod_cast (Nat.zero_lt_one.trans_le hb)
    refine ⟨(cα * (b : ℝ)⁻¹ ^ r)⁻¹, ?_⟩
    intro L A hA hzero s hs hpow
    have hsR : (0 : ℝ) < s := by
      exact_mod_cast (Nat.zero_lt_one.trans_le ((le_max_right _ _).trans hs))
    have hst : s ≤ b * s := by simpa using Nat.mul_le_mul_right s hb
    have hg := growth L A hA hzero s hs hpow (b * s) hst
    have hrCancel : (s : ℝ) / ((b * s : ℕ) : ℝ) = (b : ℝ)⁻¹ := by
      push_cast
      field_simp
    rw [hrCancel] at hg
    exact (le_inv_mul_iff₀ (by positivity : 0 < cα * (b : ℝ)⁻¹ ^ r)).2 hg

end AlmostLinSubsetSum.Main

