-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_curve_piecewise_affine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:57:11.454613+00:00
-- url     : https://prove2.me/submissions/22cfa225-e5c3-4c40-8f99-b5468fcd8f6a

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Theorems.hex_8c.hex_fe.Thm_CarbonPricingTraffic_section_7_affine_curve_lipschitz
import Theorems.hex_a5.hex_9f.Thm_CarbonPricingTraffic_section_7_affine_strictly_monotone_curve

namespace CarbonPricingTraffic.CPA

/-- A map that respects convex combinations on `I` is affine on `I`. -/
lemma affine_of_interval {ι : Type} (x : ℝ → ι → ℝ) (I : Set ℝ) (s₁ s₂ : ℝ) (h₁ : s₁ ∈ I)
    (h₂ : s₂ ∈ I) (hlt : s₁ < s₂)
    (hP : ∀ t₁ ∈ I, ∀ t₂ ∈ I, ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      x (μ * t₁ + (1 - μ) * t₂) = μ • x t₁ + (1 - μ) • x t₂) :
    ∃ α β : ι → ℝ, ∀ t ∈ I, x t = α + t • β := by
  set D := s₂ - s₁ with hD
  have hDpos : 0 < D := sub_pos.mpr hlt
  refine ⟨x s₁ - s₁ • (D⁻¹ • (x s₂ - x s₁)), D⁻¹ • (x s₂ - x s₁), fun t ht => ?_⟩
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rcases le_or_gt s₁ t with h1t | ht1
  · rcases le_or_gt t s₂ with ht2 | h2t
    · -- t between s₁ and s₂
      set μ := (s₂ - t) / D with hμ
      have hμ0 : 0 ≤ μ := div_nonneg (by linarith) hDpos.le
      have hμ1 : μ ≤ 1 := by rw [hμ, div_le_one hDpos]; linarith
      have e : μ * s₁ + (1 - μ) * s₂ = t := by rw [hμ]; field_simp; ring
      have h := congrFun (hP s₁ h₁ s₂ h₂ μ hμ0 hμ1) i
      rw [e] at h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [h, hμ]; field_simp; ring
    · -- t beyond s₂: s₂ is a combination of s₁ and t
      set μ := (t - s₂) / (t - s₁) with hμ
      have hE : 0 < t - s₁ := by linarith
      have hμ0 : 0 ≤ μ := div_nonneg (by linarith) hE.le
      have hμ1 : μ ≤ 1 := by rw [hμ, div_le_one hE]; linarith
      have e : μ * s₁ + (1 - μ) * t = s₂ := by rw [hμ]; field_simp; ring
      have h := congrFun (hP s₁ h₁ t ht μ hμ0 hμ1) i
      rw [e] at h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [hμ] at h
      field_simp at h
      field_simp
      linear_combination (-1 : ℝ) * h
  · -- t before s₁: s₁ is a combination of t and s₂
    set μ := (s₂ - s₁) / (s₂ - t) with hμ
    have hE : 0 < s₂ - t := by linarith
    have hμ0 : 0 ≤ μ := div_nonneg hDpos.le hE.le
    have hμ1 : μ ≤ 1 := by rw [hμ, div_le_one hE]; linarith
    have e : μ * t + (1 - μ) * s₂ = s₁ := by rw [hμ]; field_simp; ring
    have h := congrFun (hP t ht s₂ h₂ μ hμ0 hμ1) i
    rw [e] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [hμ] at h
    field_simp at h
    field_simp
    linear_combination (-1 : ℝ) * h

/-- An affine identity on a set extends to its closure for a continuous map. -/
lemma affine_closure {ι : Type} [Fintype ι] (x : ℝ → ι → ℝ) (hx : Continuous x) (I : Set ℝ)
    (α β : ι → ℝ) (h : ∀ t ∈ I, x t = α + t • β) : ∀ t ∈ closure I, x t = α + t • β := by
  have hcl : IsClosed {t : ℝ | x t = α + t • β} :=
    isClosed_eq hx (continuous_const.add (continuous_id.smul continuous_const))
  exact fun t ht => closure_minimal (fun s hs => h s hs) hcl ht


/-- Between two prices of the same class, the class is the same. -/
lemma class_between {σ : Type} (S : ℝ → σ) (F : Finset σ)
    (hconv : ∀ S₀ ∈ F, ∀ l₁ l₂ μ : ℝ, 0 ≤ l₁ → 0 ≤ l₂ → 0 ≤ μ → μ ≤ 1 → S l₁ = S₀ →
      S l₂ = S₀ → S (μ * l₁ + (1 - μ) * l₂) = S₀)
    (S₀ : σ) (hS₀ : S₀ ∈ F) (l₁ l₂ t : ℝ) (h1 : 0 ≤ l₁) (h2 : 0 ≤ l₂) (e1 : S l₁ = S₀)
    (e2 : S l₂ = S₀) (ht1 : l₁ ≤ t) (ht2 : t ≤ l₂) : S t = S₀ := by
  rcases eq_or_lt_of_le ht1 with h | h
  · rw [← h]; exact e1
  have hlt : l₁ < l₂ := lt_of_lt_of_le h ht2
  set μ := (l₂ - t) / (l₂ - l₁) with hμ
  have hE : 0 < l₂ - l₁ := by linarith
  have hμ0 : 0 ≤ μ := div_nonneg (by linarith) hE.le
  have hμ1 : μ ≤ 1 := by rw [hμ, div_le_one hE]; linarith
  have e : μ * l₁ + (1 - μ) * l₂ = t := by rw [hμ]; field_simp; ring
  have := hconv S₀ hS₀ l₁ l₂ μ h1 h2 hμ0 hμ1 e1 e2
  rwa [e] at this

/-- A continuous curve whose price classes are finitely many convex sets on which it is affine
is continuous piecewise affine with at most `2 |F|` breakpoints beyond `0`. -/
lemma cpa_of_classes {ι σ : Type} [Fintype ι] (x : ℝ → ι → ℝ) (hx : Continuous x) (S : ℝ → σ)
    (F : Finset σ) (hF : ∀ l, 0 ≤ l → S l ∈ F)
    (hconv : ∀ S₀ ∈ F, ∀ l₁ l₂ μ : ℝ, 0 ≤ l₁ → 0 ≤ l₂ → 0 ≤ μ → μ ≤ 1 → S l₁ = S₀ →
      S l₂ = S₀ → S (μ * l₁ + (1 - μ) * l₂) = S₀ ∧
        x (μ * l₁ + (1 - μ) * l₂) = μ • x l₁ + (1 - μ) • x l₂) :
    ∃ n : ℕ, n ≤ 2 * F.card ∧ IsContPiecewiseAffine x n := by
  classical
  have hconvS := fun S₀ hS₀ l₁ l₂ μ h1 h2 h3 h4 h5 h6 =>
    (hconv S₀ hS₀ l₁ l₂ μ h1 h2 h3 h4 h5 h6).1
  let C : σ → Set ℝ := fun S₀ => {t | 0 ≤ t ∧ S t = S₀}
  let E : Finset ℝ := insert 0 (F.image (fun S₀ => sInf (C S₀)) ∪ F.image (fun S₀ => sSup (C S₀)))
  have hCnn : ∀ S₀, ∀ t ∈ C S₀, 0 ≤ t := fun S₀ t ht => ht.1
  have hEnn : ∀ e ∈ E, 0 ≤ e := by
    intro e he
    simp only [E, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at he
    rcases he with h | ⟨S₀, -, rfl⟩ | ⟨S₀, -, rfl⟩
    · rw [h]
    · exact Real.sInf_nonneg (hCnn S₀)
    · exact Real.sSup_nonneg (hCnn S₀)
  -- key: no breakpoint in (a, max s t] forces S t = S s
  have key : ∀ a : ℝ, 0 ≤ a → ∀ s t : ℝ, a < s → a < t →
      (∀ e ∈ E, ¬ (a < e ∧ e ≤ max s t)) → S t = S s := by
    intro a ha s t hs ht hE
    have hs0 : 0 ≤ s := by linarith
    have ht0 : 0 ≤ t := by linarith
    have hSs : S s ∈ F := hF s hs0
    rcases lt_trichotomy s t with hst | rfl | hts
    · by_contra hne
      have hbdd : ∀ u ∈ C (S s), u ≤ t := by
        intro u hu
        by_contra hut
        push Not at hut
        exact hne (class_between S F hconvS (S s) hSs s u t hs0 hu.1 rfl hu.2 hst.le hut.le)
      have hmem : s ∈ C (S s) := ⟨hs0, rfl⟩
      have h1 : s ≤ sSup (C (S s)) := le_csSup ⟨t, hbdd⟩ hmem
      have h2 : sSup (C (S s)) ≤ t := csSup_le ⟨s, hmem⟩ hbdd
      apply hE (sSup (C (S s)))
      · simp only [E, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        exact Or.inr (Or.inr ⟨S s, hSs, rfl⟩)
      · exact ⟨by linarith, h2.trans (le_max_right _ _)⟩
    · rfl
    · by_contra hne
      have hbdd : ∀ u ∈ C (S s), t ≤ u := by
        intro u hu
        by_contra hut
        push Not at hut
        exact hne (class_between S F hconvS (S s) hSs u s t hu.1 hs0 hu.2 rfl hut.le hts.le)
      have hmem : s ∈ C (S s) := ⟨hs0, rfl⟩
      have h1 : sInf (C (S s)) ≤ s := csInf_le ⟨t, hbdd⟩ hmem
      have h2 : t ≤ sInf (C (S s)) := le_csInf ⟨s, hmem⟩ hbdd
      apply hE (sInf (C (S s)))
      · simp only [E, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        exact Or.inr (Or.inl ⟨S s, hSs, rfl⟩)
      · exact ⟨by linarith, h1.trans (le_max_left _ _)⟩
  -- affine on any open interval free of breakpoints
  have affJ : ∀ a : ℝ, 0 ≤ a → ∀ J : Set ℝ, (∀ t ∈ J, a < t) →
      (∀ s ∈ J, ∀ t ∈ J, ∀ e ∈ E, ¬ (a < e ∧ e ≤ max s t)) →
      ∀ t₁ ∈ J, ∀ t₂ ∈ J, ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
        x (μ * t₁ + (1 - μ) * t₂) = μ • x t₁ + (1 - μ) • x t₂ := by
    intro a ha J hJ hJE t₁ h1 t₂ h2 μ hμ0 hμ1
    have e := key a ha t₁ t₂ (hJ t₁ h1) (hJ t₂ h2) (hJE t₁ h1 t₂ h2)
    have h10 : 0 ≤ t₁ := by linarith [hJ t₁ h1]
    have h20 : 0 ≤ t₂ := by linarith [hJ t₂ h2]
    exact (hconv (S t₁) (hF t₁ h10) t₁ t₂ μ h10 h20 hμ0 hμ1 rfl e).2
  have h0E : (0 : ℝ) ∈ E := Finset.mem_insert_self _ _
  have hcard : E.card = (E.card - 1) + 1 := by
    have : 0 < E.card := Finset.card_pos.mpr ⟨0, h0E⟩
    omega
  set n := E.card - 1 with hn
  refine ⟨n, ?_, hx.continuousOn, E.orderEmbOfFin hcard, ?_, (E.orderEmbOfFin hcard).strictMono,
    ?_, ?_⟩
  · have h1 := Finset.card_insert_le (0 : ℝ)
      (F.image (fun S₀ => sInf (C S₀)) ∪ F.image (fun S₀ => sSup (C S₀)))
    have h2 := Finset.card_union_le (F.image (fun S₀ => sInf (C S₀)))
      (F.image (fun S₀ => sSup (C S₀)))
    have h3 := Finset.card_image_le (s := F) (f := fun S₀ => sInf (C S₀))
    have h4 := Finset.card_image_le (s := F) (f := fun S₀ => sSup (C S₀))
    have : E.card ≤ 1 + 2 * F.card := by
      show (insert 0 _ : Finset ℝ).card ≤ _
      omega
    omega
  · have := Finset.orderEmbOfFin_zero hcard (Nat.succ_pos n)
    rw [show (0 : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ from rfl, this]
    apply le_antisymm (Finset.min'_le _ _ h0E)
    exact Finset.le_min' _ _ _ hEnn
  · intro k
    set f := E.orderEmbOfFin hcard
    set a := f k.castSucc
    set b := f k.succ
    have hab : a < b := f.strictMono Fin.castSucc_lt_succ
    have ha : 0 ≤ a := hEnn a (Finset.orderEmbOfFin_mem E hcard _)
    have hnoE : ∀ e ∈ E, ¬ (a < e ∧ e < b) := by
      intro e he ⟨h1, h2⟩
      have : e ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact he
      obtain ⟨j, rfl⟩ := this
      have i1 := f.lt_iff_lt.mp h1
      have i2 := f.lt_iff_lt.mp h2
      rw [Fin.lt_def] at i1 i2
      simp only [Fin.val_castSucc, Fin.val_succ] at i1 i2
      omega
    have hP := affJ a ha (Set.Ioo a b) (fun t ht => ht.1)
      (fun s hs t ht e he ⟨h1, h2⟩ => hnoE e he ⟨h1, lt_of_le_of_lt h2 (max_lt hs.2 ht.2)⟩)
    obtain ⟨α, β, hαβ⟩ := affine_of_interval x (Set.Ioo a b) ((2 * a + b) / 3) ((a + 2 * b) / 3)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) hP
    refine ⟨α, β, fun t ht => ?_⟩
    have hcl := affine_closure x hx (Set.Ioo a b) α β hαβ
    rw [closure_Ioo hab.ne] at hcl
    exact hcl t ht
  · set f := E.orderEmbOfFin hcard
    set a := f (Fin.last n)
    have ha : 0 ≤ a := hEnn a (Finset.orderEmbOfFin_mem E hcard _)
    have hnoE : ∀ e ∈ E, ¬ (a < e) := by
      intro e he h1
      have : e ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact he
      obtain ⟨j, rfl⟩ := this
      have i1 := f.lt_iff_lt.mp h1
      exact absurd (Fin.le_last j) (not_le.mpr i1)
    have hP := affJ a ha (Set.Ioi a) (fun t ht => ht)
      (fun s hs t ht e he ⟨h1, _⟩ => hnoE e he h1)
    obtain ⟨α, β, hαβ⟩ := affine_of_interval x (Set.Ioi a) (a + 1) (a + 2)
      (show a < a + 1 by linarith) (show a < a + 2 by linarith) (by linarith) hP
    refine ⟨α, β, fun t ht => ?_⟩
    have hcl := affine_closure x hx (Set.Ioi a) α β hαβ
    rw [closure_Ioi] at hcl
    exact hcl t ht

end CarbonPricingTraffic.CPA

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      ∃ n : ℕ, n ≤ 2 * 2 ^ Fintype.card N.Path ∧ IsContPiecewiseAffine xf n := by
  intro τ
  obtain ⟨-, -, -, xf, hxc, hu⟩ := section_7_affine_curve_lipschitz N A b g0 hA
  obtain ⟨xf', hu', F, hFc, hF, hconv⟩ := section_7_affine_strictly_monotone_curve N A b g0 hA
  have hxx : xf' = xf := by
    funext l
    exact (hu l (xf' l)).mp ((hu' l (xf' l)).mpr rfl)
  subst hxx
  refine ⟨xf', hu, ?_⟩
  obtain ⟨n, hn, hcpa⟩ := CPA.cpa_of_classes xf' hxc _ F hF
    (fun S₀ hS₀ l₁ l₂ μ h1 h2 h3 h4 h5 h6 =>
      ⟨(hconv S₀ hS₀ l₁ l₂ μ h1 h2 h3 h4 h5 h6).1, (hconv S₀ hS₀ l₁ l₂ μ h1 h2 h3 h4 h5 h6).2.1⟩)
  exact ⟨n, hn.trans (by omega), hcpa⟩
