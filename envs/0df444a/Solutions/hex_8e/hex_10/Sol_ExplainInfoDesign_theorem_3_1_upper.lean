-- Prove2me | solution 1 for ExplainInfoDesign.theorem_3_1_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:06:19.460768+00:00
-- url     : https://prove2.me/submissions/3f8f3e7a-2050-4226-b671-0e2f37273b31

import Mathlib
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
open MeasureTheory Set
open ExplainInfoDesign

namespace U1D

lemma cut_mono {K : ℕ} {a : ℕ → ℝ} (h : ∀ i < K, a i ≤ a (i + 1)) :
    ∀ i j, i ≤ j → j ≤ K → a i ≤ a j := by
  intro i j hij hjK
  induction j, hij using Nat.le_induction with
  | base => exact le_refl _
  | succ j hij ih => exact (ih (by omega)).trans (h j (by omega))

lemma sig_zero_of_one {K : ℕ} (π : Scheme ℝ K) (θ : ℝ) (i j : Fin K) (hij : i ≠ j)
    (hj : π.sig j θ = 1) : π.sig i θ = 0 := by
  have h1 := π.sum_sig θ
  have h2 : π.sig i θ + π.sig j θ ≤ ∑ s, π.sig s θ := by
    rw [← Finset.sum_pair (f := fun s => π.sig s θ) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun s _ _ => π.sig_nonneg s θ)
  linarith [π.sig_nonneg i θ]

/-- pointwise description of an interval-partitional scheme away from the cut points -/
lemma sig_eq_ind {K : ℕ} (π : Scheme ℝ K) (a : ℕ → ℝ) (ha0 : a 0 = 0) (haK : a K = 1)
    (hsig : ∀ i : Fin K, ∀ θ ∈ Ioo (a i) (a (i + 1)), π.sig i θ = 1) (θ : ℝ)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hθa : ∀ k, θ ≠ a k) (i : Fin K) :
    π.sig i θ = (Ioo (a i) (a (i + 1))).indicator 1 θ := by
  have hex : ∃ k, k ≤ K ∧ θ < a k := ⟨K, le_rfl, lt_of_le_of_ne (haK ▸ hθ.2) (hθa K)⟩
  classical
  have hk0s := Nat.find_spec hex
  have hk0ne : Nat.find hex ≠ 0 := by
    intro h; rw [h, ha0] at hk0s; linarith [hθ.1, hk0s.2]
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hmin := Nat.find_min hex (show j < Nat.find hex by omega)
  have hjK : j < K := by omega
  have haj : a j < θ := by
    have : ¬ (θ < a j) := fun h => hmin ⟨by omega, h⟩
    exact lt_of_le_of_ne (not_lt.mp this) (fun h => hθa j h.symm)
  have hJ : θ ∈ Ioo (a (⟨j, hjK⟩ : Fin K)) (a ((⟨j, hjK⟩ : Fin K) + 1)) := by
    refine ⟨haj, ?_⟩; simp only; rw [← hj]; exact hk0s.2
  by_cases hi : θ ∈ Ioo (a i) (a (i + 1))
  · rw [indicator_of_mem hi]; exact hsig i θ hi
  · rw [indicator_of_notMem hi]
    have hne : i ≠ ⟨j, hjK⟩ := by rintro rfl; exact hi hJ
    exact sig_zero_of_one π θ i _ hne (hsig _ θ hJ)

lemma sig_ae_ind {K : ℕ} (F : Measure ℝ) (hF0 : F (Icc (0 : ℝ) 1)ᶜ = 0) (hFac : F ≪ volume)
    (π : Scheme ℝ K) (a : ℕ → ℝ) (ha0 : a 0 = 0) (haK : a K = 1)
    (hsig : ∀ i : Fin K, ∀ θ ∈ Ioo (a i) (a (i + 1)), π.sig i θ = 1) (i : Fin K) :
    π.sig i =ᵐ[F] (Ioo (a i) (a (i + 1))).indicator 1 := by
  have h1 : ∀ᵐ θ ∂F, θ ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]; exact hF0
  have h2 : ∀ᵐ θ ∂F, ∀ k, θ ≠ a k := by
    rw [ae_all_iff]; intro k
    rw [ae_iff]; simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
    exact hFac (Real.volume_singleton)
  filter_upwards [h1, h2] with θ hθ hθa
  exact sig_eq_ind π a ha0 haK hsig θ hθ hθa i

lemma sigProb_part {K : ℕ} (F : Measure ℝ) [IsFiniteMeasure F] (hF0 : F (Icc (0 : ℝ) 1)ᶜ = 0)
    (hFac : F ≪ volume) (π : Scheme ℝ K) (a : ℕ → ℝ) (ha0 : a 0 = 0) (haK : a K = 1)
    (hsig : ∀ i : Fin K, ∀ θ ∈ Ioo (a i) (a (i + 1)), π.sig i θ = 1) (i : Fin K) :
    sigProb F π i = F.real (Ioo (a i) (a (i + 1))) := by
  unfold sigProb
  rw [integral_congr_ae (sig_ae_ind F hF0 hFac π a ha0 haK hsig i),
    integral_indicator_one measurableSet_Ioo]

lemma moment_part {K : ℕ} (F : Measure ℝ) (hF0 : F (Icc (0 : ℝ) 1)ᶜ = 0)
    (hFac : F ≪ volume) (π : Scheme ℝ K) (a : ℕ → ℝ) (ha0 : a 0 = 0) (haK : a K = 1)
    (hsig : ∀ i : Fin K, ∀ θ ∈ Ioo (a i) (a (i + 1)), π.sig i θ = 1) (i : Fin K) :
    ∫ θ, π.sig i θ • θ ∂F = ∫ θ in Ioo (a i) (a (i + 1)), θ ∂F := by
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [sig_ae_ind F hF0 hFac π a ha0 haK hsig i] with θ hθ
  rw [hθ]; by_cases h : θ ∈ Ioo (a i) (a (i + 1)) <;> simp [h]

lemma postMean_part {K : ℕ} (F : Measure ℝ) [IsFiniteMeasure F] (hF0 : F (Icc (0 : ℝ) 1)ᶜ = 0)
    (hFac : F ≪ volume) (π : Scheme ℝ K) (a : ℕ → ℝ) (ha0 : a 0 = 0) (haK : a K = 1)
    (hsig : ∀ i : Fin K, ∀ θ ∈ Ioo (a i) (a (i + 1)), π.sig i θ = 1) (i : Fin K) :
    postMean F π i = (F.real (Ioo (a i) (a (i + 1))))⁻¹ *
      ∫ θ in Ioo (a i) (a (i + 1)), θ ∂F := by
  unfold postMean
  rw [sigProb_part F hF0 hFac π a ha0 haK hsig i, moment_part F hF0 hFac π a ha0 haK hsig i,
    smul_eq_mul]

lemma sum_sigProb {K : ℕ} (F : Measure ℝ) [IsProbabilityMeasure F] (π : Scheme ℝ K) :
    ∑ s, sigProb F π s = 1 := by
  unfold sigProb
  have hint : ∀ s, Integrable (π.sig s) F := fun s =>
    Integrable.of_bound (C := 1) (π.measurable_sig s).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (π.sig_nonneg s θ)]
        have h2 : π.sig s θ ≤ ∑ t, π.sig t θ :=
          Finset.single_le_sum (fun t _ => π.sig_nonneg t θ) (Finset.mem_univ s)
        rw [π.sum_sig θ] at h2; exact h2)
  rw [← integral_finsetSum _ (fun s _ => hint s)]
  simp [π.sum_sig]

lemma sigProb_nonneg {K : ℕ} (F : Measure ℝ) (π : Scheme ℝ K) (s : Fin K) :
    0 ≤ sigProb F π s := integral_nonneg (π.sig_nonneg s)

/-- expected utility is at most one when `0 ≤ u ≤ 1` everywhere -/
lemma expUtil_le_one {K : ℕ} (F : Measure ℝ) [IsProbabilityMeasure F] (u : ℝ → ℝ)
    (hu1 : ∀ x, u x ≤ 1) (π : Scheme ℝ K) : expUtil F u π ≤ 1 := by
  unfold expUtil
  calc ∑ s, sigProb F π s * u (postMean F π s) ≤ ∑ s, sigProb F π s :=
        Finset.sum_le_sum fun s _ => by
          have := sigProb_nonneg F π s; nlinarith [hu1 (postMean F π s)]
    _ = 1 := sum_sigProb F π

lemma Ioo_disj {K : ℕ} {a : ℕ → ℝ} (hmono : ∀ i < K, a i ≤ a (i + 1)) (i j : Fin K) (x : ℝ)
    (hi : x ∈ Ioo (a i) (a (i + 1))) (hj : x ∈ Ioo (a j) (a (j + 1))) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · have := cut_mono hmono (i + 1) j (by omega) (by omega); linarith [hi.2, hj.1]
  · have := cut_mono hmono (j + 1) i (by omega) (by omega); linarith [hj.2, hi.1]

lemma sum_le_of_two {K : ℕ} (t m : Fin K → ℝ) (p q B : ℝ)
    (hm : ∀ k, t k ≠ 0 → m k = p ∨ m k = q)
    (hinj : ∀ k l, t k ≠ 0 → t l ≠ 0 → m k = m l → k = l)
    (h1 : ∀ k, t k ≠ 0 → t k ≤ B)
    (h2 : ∀ k l, t k ≠ 0 → t l ≠ 0 → m k = p → m l = q → t k + t l ≤ B) (hB : 0 ≤ B) :
    ∑ k, t k ≤ B := by
  classical
  rw [← Finset.sum_filter_ne_zero]
  set S := Finset.univ.filter (fun k => t k ≠ 0) with hS
  have hmem : ∀ k, k ∈ S ↔ t k ≠ 0 := fun k => by simp [hS]
  have hcard : S.card ≤ 2 := by
    have := Finset.card_le_card_of_injOn m (t := ({p, q} : Finset ℝ))
      (by intro k hk; have := hm k ((hmem k).1 hk); simp only [Finset.coe_insert,
        Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]; exact this)
      (by intro k hk l hl e; exact hinj k l ((hmem k).1 hk) ((hmem l).1 hl) e)
    have h2c : ({p, q} : Finset ℝ).card ≤ 2 := Finset.card_le_two
    omega
  obtain h | h | h : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  · rw [Finset.card_eq_zero.mp h]; simpa using hB
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
    rw [hx, Finset.sum_singleton]
    exact h1 x ((hmem x).1 (by rw [hx]; simp))
  · obtain ⟨x, y, hxy, hxy'⟩ := Finset.card_eq_two.mp h
    have tx := (hmem x).1 (by rw [hxy']; simp)
    have ty := (hmem y).1 (by rw [hxy']; simp)
    rw [hxy', Finset.sum_pair hxy]
    have hne : m x ≠ m y := fun e => hxy (hinj x y tx ty e)
    rcases hm x tx with hx | hx <;> rcases hm y ty with hy | hy
    · exact absurd (hx.trans hy.symm) hne
    · exact h2 x y tx ty hx hy
    · rw [add_comm]; exact h2 y x ty tx hy hx
    · exact absurd (hx.trans hy.symm) hne

end U1D

namespace U1E
open U1D

noncomputable def cmp (c l r : ℝ) : Measure ℝ := ENNReal.ofReal c • volume.restrict (Icc l r)

instance cmp_fin (c l r : ℝ) : IsFiniteMeasure (cmp c l r) :=
  ⟨by rw [cmp, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top⟩

lemma cmp_real {c : ℝ} (l r : ℝ) (s : Set ℝ) (hc : 0 ≤ c) :
    (cmp c l r).real s = c * volume.real (s ∩ Icc l r) := by
  simp only [Measure.real, cmp, Measure.smul_apply, Measure.restrict_apply' measurableSet_Icc,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

lemma cmp_univ {c l r : ℝ} (hc : 0 ≤ c) (hlr : l ≤ r) : (cmp c l r).real univ = c * (r - l) := by
  rw [cmp_real _ _ _ hc, univ_inter, Real.volume_real_Icc_of_le hlr]

lemma cmp_null (c l r : ℝ) : cmp c l r (Icc l r)ᶜ = 0 := by
  rw [cmp, Measure.smul_apply, Measure.restrict_apply' measurableSet_Icc, compl_inter_self,
    measure_empty, smul_zero]

lemma cmp_null01 (c : ℝ) {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) : cmp c l r (Icc 0 1)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr (Icc_subset_Icc hl hr)) (cmp_null c l r)

lemma cmp_ac (c l r : ℝ) : cmp c l r ≪ volume :=
  (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _

lemma cmp_Ioo_zero (c l r a b : ℝ) (h : b ≤ l ∨ r ≤ a) : (cmp c l r).real (Ioo a b) = 0 := by
  have : Ioo a b ∩ Icc l r = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨h1, h2⟩, h3, h4⟩
    rcases h with h | h <;> linarith
  simp only [Measure.real, cmp, Measure.smul_apply, Measure.restrict_apply' measurableSet_Icc, this,
    measure_empty, smul_zero, ENNReal.toReal_zero]

lemma ae_supp {ν : Measure ℝ} {l r : ℝ} (hν : ν (Icc l r)ᶜ = 0) : ∀ᵐ θ ∂ν, θ ∈ Icc l r := by
  rw [ae_iff]; exact hν

lemma integ_supp (ν : Measure ℝ) [IsFiniteMeasure ν] {l r : ℝ} (hν : ν (Icc l r)ᶜ = 0)
    (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ θ ∈ Icc l r, |f θ| ≤ C) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (by
    filter_upwards [ae_supp hν] with θ hθ; rw [Real.norm_eq_abs]; exact hC θ hθ)

lemma bnds (ν : Measure ℝ) [IsFiniteMeasure ν] {l r : ℝ} (hν : ν (Icc l r)ᶜ = 0)
    (f : ℝ → ℝ) (hf : Measurable f) {α β : ℝ} (h : ∀ θ ∈ Icc l r, α ≤ f θ ∧ f θ ≤ β) :
    α * ν.real univ ≤ ∫ θ, f θ ∂ν ∧ ∫ θ, f θ ∂ν ≤ β * ν.real univ := by
  have hi := integ_supp ν hν f hf (|α| + |β|) (fun θ hθ => abs_le.mpr
    ⟨by linarith [neg_abs_le α, (h θ hθ).1, abs_nonneg β],
     by linarith [le_abs_self β, (h θ hθ).2, abs_nonneg α]⟩)
  constructor
  · have := integral_mono_ae (integrable_const α) hi (by
      filter_upwards [ae_supp hν] with θ hθ; exact (h θ hθ).1)
    rw [integral_const, smul_eq_mul] at this; linarith
  · have := integral_mono_ae hi (integrable_const β) (by
      filter_upwards [ae_supp hν] with θ hθ; exact (h θ hθ).2)
    rw [integral_const, smul_eq_mul] at this; linarith

lemma restr_null {ν : Measure ℝ} {l r : ℝ} (hν : ν (Icc l r)ᶜ = 0) (I : Set ℝ) :
    ν.restrict I (Icc l r)ᶜ = 0 :=
  nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hν.le)

lemma int3 (ν₁ ν₂ ν₃ : Measure ℝ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] [IsFiniteMeasure ν₃]
    (h₁ : ν₁ (Icc 0 1)ᶜ = 0) (h₂ : ν₂ (Icc 0 1)ᶜ = 0) (h₃ : ν₃ (Icc 0 1)ᶜ = 0)
    (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ θ ∈ Icc (0 : ℝ) 1, |f θ| ≤ C) :
    ∫ θ, f θ ∂(ν₁ + ν₂ + ν₃) = ∫ θ, f θ ∂ν₁ + ∫ θ, f θ ∂ν₂ + ∫ θ, f θ ∂ν₃ := by
  have i1 := integ_supp ν₁ h₁ f hf C hC
  have i2 := integ_supp ν₂ h₂ f hf C hC
  have i3 := integ_supp ν₃ h₃ f hf C hC
  rw [integral_add_measure (i1.add_measure i2) i3, integral_add_measure i1 i2]

/-- the posterior mean of a positive-mass interval lies strictly inside it -/
lemma mean_inside (F : Measure ℝ) [IsFiniteMeasure F] (hF : F (Icc (0 : ℝ) 1)ᶜ = 0) (a b : ℝ)
    (hP : 0 < F.real (Ioo a b)) :
    a < (F.real (Ioo a b))⁻¹ * ∫ θ in Ioo a b, θ ∂F ∧
      (F.real (Ioo a b))⁻¹ * ∫ θ in Ioo a b, θ ∂F < b := by
  set P := F.real (Ioo a b)
  set N := ∫ θ in Ioo a b, θ ∂F
  set M := P⁻¹ * N with hM
  have hMP : M * P = N := by rw [hM]; field_simp
  have hint : IntegrableOn (fun θ : ℝ => θ) (Ioo a b) F :=
    integ_supp (F.restrict (Ioo a b)) (restr_null hF _) (fun θ => θ) measurable_id 1
      (fun θ hθ => abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
  have hzero : ∫ θ in Ioo a b, (θ - M) ∂F = 0 := by
    rw [integral_sub hint (integrable_const M), setIntegral_const, smul_eq_mul]
    change N - P * M = 0; linarith
  have hFpos : 0 < F (Ioo a b) := by
    refine pos_iff_ne_zero.mpr fun h => ?_
    simp [P, Measure.real, h] at hP
  have hint2 : IntegrableOn (fun θ : ℝ => θ - M) (Ioo a b) F := hint.sub (integrable_const M)
  constructor
  · by_contra hc
    replace hc := not_lt.mp hc
    have hnn : 0 ≤ᵐ[F.restrict (Ioo a b)] fun θ => θ - M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      simp only [Pi.zero_apply]; linarith [hθ.1]
    have := (setIntegral_pos_iff_support_of_nonneg_ae hnn hint2).2 (by
      refine lt_of_lt_of_le hFpos (measure_mono ?_)
      intro θ hθ; refine ⟨?_, hθ⟩; simp only [Function.mem_support]; linarith [hθ.1])
    linarith
  · by_contra hc
    replace hc := not_lt.mp hc
    have hnn : 0 ≤ᵐ[F.restrict (Ioo a b)] fun θ => M - θ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      simp only [Pi.zero_apply]; linarith [hθ.2]
    have hint3 : IntegrableOn (fun θ : ℝ => M - θ) (Ioo a b) F := (integrable_const M).sub hint
    have := (setIntegral_pos_iff_support_of_nonneg_ae hnn hint3).2 (by
      refine lt_of_lt_of_le hFpos (measure_mono ?_)
      intro θ hθ; refine ⟨?_, hθ⟩; simp only [Function.mem_support]; linarith [hθ.2])
    have h2 : ∫ θ in Ioo a b, (M - θ) ∂F = - ∫ θ in Ioo a b, (θ - M) ∂F := by
      rw [← integral_neg]; congr 1; funext θ; ring
    linarith

end U1E

namespace U1E

lemma arith_S1 (q XL XR XB NL NR NB M : ℝ) (hq : 0 < q) (hq' : q ≤ 1/16)
    (h0L : 0 ≤ XL) (hLr : XL ≤ (1 - q/32)/2) (h0R : 0 ≤ XR) (h0B : 0 ≤ XB) (hBe : XB ≤ q/32)
    (hNL0 : 0 ≤ NL) (hNR : (1 - q/8) * XR ≤ NR) (hNB0 : 0 ≤ NB)
    (hM1 : q/2 ≤ M) (hM2 : M ≤ 2*q) (hMN : M * (XL + XR + XB) = NL + NR + NB) :
    XL + XR + XB ≤ 1/2 + 8*q := by
  have h1 : (1 - q/8 - M) * XR ≤ M * (XL + XB) := by nlinarith
  have h2 : M * (XL + XB) ≤ 2*q * 1 := by
    have := mul_le_mul_of_nonneg_right hM2 (add_nonneg h0L h0B)
    have h4 : XL + XB ≤ 1 := by linarith
    nlinarith
  have h3 : XR ≤ 4*q := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1/2 ≤ 1 - q/8 - M by linarith) h0R]
  linarith

lemma arith_S2 (q XL XR XB NL NR NB M : ℝ) (hq : 0 < q) (hq' : q ≤ 1/16)
    (h0L : 0 ≤ XL) (hRr : XR ≤ (1 - q/32)/2) (h0R : 0 ≤ XR) (h0B : 0 ≤ XB) (hBe : XB ≤ q/32)
    (hNL : NL ≤ q/8 * XL) (hNR : NR ≤ XR) (hNB : NB ≤ XB)
    (hM1 : 1 - 2*q ≤ M) (hM2 : M ≤ 1 - q/2) (hMN : M * (XL + XR + XB) = NL + NR + NB) :
    XL + XR + XB ≤ 1/2 + 8*q := by
  have h1 : (M - q/8) * XL ≤ (1 - M) * (XR + XB) := by nlinarith
  have h2 : (1 - M) * (XR + XB) ≤ 2*q * 1 := by
    have := mul_le_mul_of_nonneg_right (show 1 - M ≤ 2*q by linarith) (add_nonneg h0R h0B)
    have h4 : XR + XB ≤ 1 := by linarith
    nlinarith
  have h3 : XL ≤ 4*q := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1/2 ≤ M - q/8 by linarith) h0L]
  linarith

lemma arith_P1 (q XL XR XB NL NR NB M : ℝ) (hq : 0 < q) (hq' : q ≤ 1/16)
    (h0L : 0 ≤ XL) (hR : XR = 0) (h0B : 0 ≤ XB) (hBe : XB ≤ q/32)
    (hNL : NL ≤ q/8 * XL) (hNR : NR ≤ XR) (hNB : NB ≤ XB)
    (hM1 : q/2 ≤ M) (hM2 : M ≤ 2*q) (hMN : M * (XL + XR + XB) = NL + NR + NB) :
    XL + XR + XB ≤ 1/4 := by
  subst hR
  have h1 : (M - q/8) * XL ≤ (1 - M) * XB := by nlinarith
  have h2 : (1 - M) * XB ≤ q/32 := by nlinarith
  have h3 : XL ≤ 1/12 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 3*q/8 ≤ M - q/8 by linarith) h0L]
  linarith

lemma arith_P2 (q XL XR XB NL NR NB M : ℝ) (hq : 0 < q) (hq' : q ≤ 1/16)
    (hL : XL = 0) (h0R : 0 ≤ XR) (h0B : 0 ≤ XB) (hBe : XB ≤ q/32)
    (hNL0 : 0 ≤ NL) (hNR : (1 - q/8) * XR ≤ NR) (hNB0 : 0 ≤ NB)
    (hM1 : 1 - 2*q ≤ M) (hM2 : M ≤ 1 - q/2) (hMN : M * (XL + XR + XB) = NL + NR + NB) :
    XL + XR + XB ≤ 1/4 := by
  subst hL
  have h1 : (1 - q/8 - M) * XR ≤ M * XB := by nlinarith
  have h2 : M * XB ≤ q/32 := by nlinarith
  have h3 : XR ≤ 1/12 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 3*q/8 ≤ 1 - q/8 - M by linarith) h0R]
  linarith

lemma arith_mu1 (q DL DR DB NL NR NB : ℝ) (hq : 0 < q) (hq' : q ≤ 1/16)
    (hDL : (1 - q) * ((1 - q/32)/2) ≤ DL) (hDR : q * ((1 - q/32)/2) ≤ DR)
    (hDL' : DL ≤ (1 - q) * ((1 - q/32)/2)) (hDR' : DR ≤ q * ((1 - q/32)/2))
    (hDB : q * (q/32) ≤ DB) (hDB' : DB ≤ (1 - q) * (q/32))
    (hNL0 : (1 - q) * 0 * ((1 - q/32)/2) ≤ NL) (hNL' : NL ≤ (1 - q) * (q/8) * ((1 - q/32)/2))
    (hNR : q * (1 - q/8) * ((1 - q/32)/2) ≤ NR) (hNR0' : NR ≤ q * 1 * ((1 - q/32)/2))
    (hNB0 : 0 * (q/32) ≤ NB) (hNB' : NB ≤ (1 - q) * (q/32)) :
    0 < DL + DR + DB ∧ q/2 * (DL + DR + DB) ≤ NL + NR + NB ∧
      NL + NR + NB ≤ 2*q * (DL + DR + DB) := by
  have hNL : 0 ≤ NL := by linarith
  have hNR' : NR ≤ q * ((1 - q/32)/2) := by linarith
  have hNB : 0 ≤ NB := by linarith
  have hrh : 63/128 ≤ (1 - q/32)/2 := by linarith
  have hrh' : (1 - q/32)/2 ≤ 1/2 := by linarith
  refine ⟨by nlinarith, ?_, ?_⟩
  · have hD : DL + DR + DB ≤ (1 - q/32)/2 + q/32 := by nlinarith
    have := mul_le_mul_of_nonneg_left hD (show 0 ≤ q/2 by linarith)
    nlinarith
  · have hD : (1 - q/32)/2 ≤ DL + DR + DB := by nlinarith
    have := mul_le_mul_of_nonneg_left hD (show 0 ≤ 2*q by linarith)
    nlinarith

lemma arith_mu2 (q DL DR DB NL NR NB : ℝ) (hq : 0 < q) (hq' : q ≤ 1/16)
    (hDL : q * ((1 - q/32)/2) ≤ DL) (hDR : (1 - q) * ((1 - q/32)/2) ≤ DR)
    (hDL' : DL ≤ q * ((1 - q/32)/2)) (hDR' : DR ≤ (1 - q) * ((1 - q/32)/2))
    (hDB : q * (q/32) ≤ DB) (hDB' : DB ≤ (1 - q) * (q/32))
    (hNL0 : (1 - (1 - q)) * 0 * ((1 - q/32)/2) ≤ NL)
    (hNL0' : NL ≤ (1 - (1 - q)) * (q/8) * ((1 - q/32)/2))
    (hNR : (1 - q) * (1 - q/8) * ((1 - q/32)/2) ≤ NR) (hNR0' : NR ≤ (1 - q) * 1 * ((1 - q/32)/2))
    (hNB0 : 0 * (q/32) ≤ NB) (hNB' : NB ≤ (1 - q) * (q/32)) :
    0 < DL + DR + DB ∧ (1 - 2*q) * (DL + DR + DB) ≤ NL + NR + NB ∧
      NL + NR + NB ≤ (1 - q/2) * (DL + DR + DB) := by
  have hNL : 0 ≤ NL := by linarith
  have hNL' : NL ≤ q * (q/8) * ((1 - q/32)/2) := by linarith
  have hNR' : NR ≤ (1 - q) * ((1 - q/32)/2) := by linarith
  have hNB : 0 ≤ NB := by linarith
  have hrh : 63/128 ≤ (1 - q/32)/2 := by linarith
  have hrh' : (1 - q/32)/2 ≤ 1/2 := by linarith
  refine ⟨by nlinarith, ?_, ?_⟩
  · have hD : DL + DR + DB ≤ (1 - q/32)/2 + q/32 := by nlinarith
    have := mul_le_mul_of_nonneg_left hD (show 0 ≤ 1 - 2*q by linarith)
    nlinarith
  · have hD : (1 - q/32)/2 ≤ DL + DR + DB := by nlinarith
    have := mul_le_mul_of_nonneg_left hD (show 0 ≤ 1 - q/2 by linarith)
    nlinarith

end U1E

namespace U1E
open U1D

noncomputable def cq (q : ℝ) : ℝ := ((1 - q/32)/2) / (q/8)

noncomputable def FF (q : ℝ) : Measure ℝ :=
  cmp (cq q) 0 (q/8) + cmp (cq q) (1 - q/8) 1 + cmp (q/32) 0 1

noncomputable def g1 (q θ : ℝ) : ℝ := if θ < 1/2 then 1 - q else q

noncomputable def G (q : ℝ) (n : ℕ) : ℝ → ℝ :=
  if n = 0 then g1 q else if n = 1 then (fun θ => 1 - g1 q θ) else fun _ => 0

noncomputable def mu1 (q : ℝ) : ℝ := (∫ θ, g1 q θ ∂FF q)⁻¹ • ∫ θ, g1 q θ • θ ∂FF q
noncomputable def mu2 (q : ℝ) : ℝ :=
  (∫ θ, (1 - g1 q θ) ∂FF q)⁻¹ • ∫ θ, (1 - g1 q θ) • θ ∂FF q

noncomputable def uu (q : ℝ) : ℝ → ℝ := ({mu1 q, mu2 q} : Set ℝ).indicator (fun _ => (1 : ℝ))

lemma uu_eq (q x : ℝ) : uu q x = if x = mu1 q ∨ x = mu2 q then 1 else 0 := by
  unfold uu; by_cases h : x = mu1 q ∨ x = mu2 q
  · rw [if_pos h, indicator_of_mem (by simpa using h)]
  · rw [if_neg h, indicator_of_notMem (by simpa using h)]

lemma uu_le (q x : ℝ) : uu q x ≤ 1 := by rw [uu_eq]; split_ifs <;> norm_num
lemma uu_nonneg (q x : ℝ) : 0 ≤ uu q x := by rw [uu_eq]; split_ifs <;> norm_num

lemma uu_util (q : ℝ) : IsUtility stateInterval (uu q) :=
  ⟨(IsClosed.upperSemicontinuous_indicator (Set.toFinite _).isClosed zero_le_one).upperSemicontinuousOn _,
    fun x _ => ⟨uu_nonneg q x, uu_le q x⟩⟩

section
variable {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1/16)
include hq hq'

lemma cq_nonneg : 0 ≤ cq q := by unfold cq; apply div_nonneg <;> linarith

lemma U1 : (cmp (cq q) 0 (q/8)).real univ = (1 - q/32)/2 := by
  rw [cmp_univ (cq_nonneg hq hq') (by linarith)]; unfold cq; field_simp; ring
lemma U2 : (cmp (cq q) (1 - q/8) 1).real univ = (1 - q/32)/2 := by
  rw [cmp_univ (cq_nonneg hq hq') (by linarith)]; unfold cq; field_simp; ring
lemma U3 : (cmp (q/32) 0 1).real univ = q/32 := by
  rw [cmp_univ (by linarith) (by norm_num)]; ring

lemma N1 : cmp (cq q) 0 (q/8) (Icc 0 1)ᶜ = 0 := cmp_null01 _ le_rfl (by linarith)
lemma N2 : cmp (cq q) (1 - q/8) 1 (Icc 0 1)ᶜ = 0 := cmp_null01 _ (by linarith) le_rfl
lemma N3 : cmp (q/32) 0 1 (Icc 0 1)ᶜ = 0 := cmp_null01 _ le_rfl le_rfl

lemma FF_null : FF q (Icc 0 1)ᶜ = 0 := by
  rw [FF, Measure.add_apply, Measure.add_apply, N1 hq hq', N2 hq hq', N3 hq hq']; simp

lemma FF_prob : IsProbabilityMeasure (FF q) := by
  constructor
  have : (FF q).real univ = 1 := by
    rw [FF, measureReal_add_apply, measureReal_add_apply, U1 hq hq', U2 hq hq', U3 hq hq']; ring
  exact (ENNReal.toReal_eq_one_iff _).mp this

lemma FF_prior : IsContinuousPrior stateInterval (FF q) := by
  refine ⟨⟨FF_prob hq hq', FF_null hq hq'⟩, ((cmp_ac _ _ _).add_left (cmp_ac _ _ _)).add_left
    (cmp_ac _ _ _), ?_⟩
  intro U hU hne
  have h1 : (U ∩ Ioo (0 : ℝ) 1).Nonempty := by
    obtain ⟨x, hxU, hx⟩ := hne
    have : x ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hx
    exact mem_closure_iff.mp this U hU hxU
  have h2 : 0 < volume (U ∩ Ioo (0 : ℝ) 1) := (hU.inter isOpen_Ioo).measure_pos volume h1
  have h3 : 0 < cmp (q/32) 0 1 U := by
    rw [cmp, Measure.smul_apply, Measure.restrict_apply' measurableSet_Icc, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      (lt_of_lt_of_le h2 (measure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self))).ne'
  exact lt_of_lt_of_le h3 (by rw [FF, Measure.add_apply]; exact le_add_self)

end

lemma g1_meas (q : ℝ) : Measurable (g1 q) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

lemma G_meas (q : ℝ) (n : ℕ) : Measurable (G q n) := by
  unfold G; split_ifs
  · exact g1_meas q
  · exact measurable_const.sub (g1_meas q)
  · exact measurable_const

lemma g1_mem {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1/16) (θ : ℝ) : q ≤ g1 q θ ∧ g1 q θ ≤ 1 - q := by
  unfold g1; split_ifs <;> constructor <;> linarith

noncomputable def sch (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1/16) (K : ℕ) (hK : 2 ≤ K) : Scheme ℝ K where
  sig s := G q s.val
  measurable_sig s := G_meas q _
  sig_nonneg s θ := by
    have := g1_mem hq hq' θ
    unfold G; split_ifs
    · linarith
    · show 0 ≤ 1 - g1 q θ; linarith
    · exact le_rfl
  sum_sig θ := by
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
    rw [Fin.sum_univ_eq_sum_range (fun n => G q n θ) (m + 2), Finset.sum_range_succ',
      Finset.sum_range_succ']
    simp [G]

lemma opt_ge {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1/16) (K : ℕ) (hK : 2 ≤ K) :
    1 ≤ OPT (FF q) (uu q) K := by
  haveI := FF_prob hq hq'
  have hbdd : BddAbove (Set.range fun π : Scheme ℝ K => expUtil (FF q) (uu q) π) :=
    ⟨1, by rintro _ ⟨π, rfl⟩; exact expUtil_le_one (FF q) (uu q) (uu_le q) π⟩
  refine le_trans ?_ (le_ciSup hbdd (sch q hq hq' K hK))
  have hterm : ∀ s : Fin K, sigProb (FF q) (sch q hq hq' K hK) s *
      uu q (postMean (FF q) (sch q hq hq' K hK) s) = sigProb (FF q) (sch q hq hq' K hK) s := by
    intro s
    unfold postMean sigProb
    show (∫ θ, G q s.val θ ∂FF q) * uu q ((∫ θ, G q s.val θ ∂FF q)⁻¹ •
      ∫ θ, G q s.val θ • θ ∂FF q) = ∫ θ, G q s.val θ ∂FF q
    by_cases h0 : s.val = 0
    · have hG : G q s.val = g1 q := by simp [G, h0]
      rw [hG, show ((∫ θ, g1 q θ ∂FF q)⁻¹ • ∫ θ, g1 q θ • θ ∂FF q) = mu1 q from rfl,
        uu_eq, if_pos (Or.inl rfl), mul_one]
    · by_cases h1 : s.val = 1
      · have hG : G q s.val = fun θ => 1 - g1 q θ := by simp [G, h1]
        simp only [hG]
        rw [show ((∫ θ, (1 - g1 q θ) ∂FF q)⁻¹ • ∫ θ, (1 - g1 q θ) • θ ∂FF q) = mu2 q from rfl,
          uu_eq, if_pos (Or.inr rfl), mul_one]
      · have hG : G q s.val = fun _ => 0 := by simp [G, h0, h1]
        simp only [hG]; simp
  unfold expUtil
  rw [Finset.sum_congr rfl fun s _ => hterm s, sum_sigProb]

end U1E

namespace U1E
open U1D

lemma bnds' (ν : Measure ℝ) [IsFiniteMeasure ν] {l r U : ℝ} (hν : ν (Icc l r)ᶜ = 0)
    (hU : ν.real univ = U) (f : ℝ → ℝ) (hf : Measurable f) {α β : ℝ}
    (h : ∀ θ ∈ Icc l r, α ≤ f θ ∧ f θ ≤ β) :
    α * U ≤ ∫ θ, f θ ∂ν ∧ ∫ θ, f θ ∂ν ≤ β * U := hU ▸ bnds ν hν f hf h

lemma pw_mul {x lo hi y : ℝ} (hx : x ∈ Icc lo hi) (hy : 0 ≤ y) (hlo : 0 ≤ lo) :
    y * lo ≤ y * x ∧ y * x ≤ y * hi :=
  ⟨mul_le_mul_of_nonneg_left hx.1 hy, mul_le_mul_of_nonneg_left hx.2 hy⟩

lemma pw_g {q θ : ℝ} (hq : 0 < q) (hq' : q ≤ 1/16) (h : θ ∈ Icc (0 : ℝ) 1) (g : ℝ)
    (hg : q ≤ g ∧ g ≤ 1 - q) : 0 ≤ g * θ ∧ g * θ ≤ 1 - q :=
  ⟨mul_nonneg (by linarith) h.1, by nlinarith [h.1, h.2]⟩

section
variable {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1/16)
include hq hq'

lemma g1_L {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) (q/8)) : g1 q θ = 1 - q := by
  rw [g1, if_pos (by linarith [h.2])]
lemma g1_R {θ : ℝ} (h : θ ∈ Icc (1 - q/8) (1 : ℝ)) : g1 q θ = q := by
  rw [g1, if_neg (by linarith [h.1])]

lemma ints1 :
    ∫ θ, g1 q θ ∂FF q = ∫ θ, g1 q θ ∂(cmp (cq q) 0 (q/8)) + ∫ θ, g1 q θ ∂(cmp (cq q) (1 - q/8) 1)
      + ∫ θ, g1 q θ ∂(cmp (q/32) 0 1) ∧
    ∫ θ, g1 q θ • θ ∂FF q = ∫ θ, g1 q θ • θ ∂(cmp (cq q) 0 (q/8))
      + ∫ θ, g1 q θ • θ ∂(cmp (cq q) (1 - q/8) 1) + ∫ θ, g1 q θ • θ ∂(cmp (q/32) 0 1) := by
  have gb := g1_mem hq hq'
  constructor
  · exact int3 _ _ _ (N1 hq hq') (N2 hq hq') (N3 hq hq') (g1 q) (g1_meas q) 1 (fun θ _ => by
      rw [abs_le]; have := gb θ; constructor <;> linarith)
  · exact int3 _ _ _ (N1 hq hq') (N2 hq hq') (N3 hq hq') (fun θ => g1 q θ • θ)
      ((g1_meas q).smul measurable_id) 1 (fun θ h => by
        rw [smul_eq_mul, abs_le]; have := pw_g hq hq' h _ (gb θ); constructor <;> linarith)

lemma ints2 :
    ∫ θ, (1 - g1 q θ) ∂FF q = ∫ θ, (1 - g1 q θ) ∂(cmp (cq q) 0 (q/8))
      + ∫ θ, (1 - g1 q θ) ∂(cmp (cq q) (1 - q/8) 1) + ∫ θ, (1 - g1 q θ) ∂(cmp (q/32) 0 1) ∧
    ∫ θ, (1 - g1 q θ) • θ ∂FF q = ∫ θ, (1 - g1 q θ) • θ ∂(cmp (cq q) 0 (q/8))
      + ∫ θ, (1 - g1 q θ) • θ ∂(cmp (cq q) (1 - q/8) 1)
      + ∫ θ, (1 - g1 q θ) • θ ∂(cmp (q/32) 0 1) := by
  have gb := g1_mem hq hq'
  constructor
  · exact int3 _ _ _ (N1 hq hq') (N2 hq hq') (N3 hq hq') (fun θ => 1 - g1 q θ)
      (measurable_const.sub (g1_meas q)) 1 (fun θ _ => by
        rw [abs_le]; have := gb θ; constructor <;> linarith)
  · exact int3 _ _ _ (N1 hq hq') (N2 hq hq') (N3 hq hq') (fun θ => (1 - g1 q θ) • θ)
      ((measurable_const.sub (g1_meas q)).smul measurable_id) 1 (fun θ h => by
        rw [smul_eq_mul, abs_le]
        have := pw_g hq hq' h (1 - g1 q θ) ⟨by linarith [(gb θ).2], by linarith [(gb θ).1]⟩
        constructor <;> linarith)

lemma mu1_bounds : q/2 ≤ mu1 q ∧ mu1 q ≤ 2*q := by
  have gb := g1_mem hq hq'
  have hm : Measurable (fun θ => g1 q θ • θ) := (g1_meas q).smul measurable_id
  obtain ⟨dL, dL'⟩ := bnds' (cmp (cq q) 0 (q/8)) (cmp_null _ _ _) (U1 hq hq') (g1 q) (g1_meas q)
    (α := 1 - q) (β := 1 - q) (fun θ h => by rw [g1_L hq hq' h]; exact ⟨le_rfl, le_rfl⟩)
  obtain ⟨dR, dR'⟩ := bnds' (cmp (cq q) (1 - q/8) 1) (cmp_null _ _ _) (U2 hq hq') (g1 q)
    (g1_meas q) (α := q) (β := q) (fun θ h => by rw [g1_R hq hq' h]; exact ⟨le_rfl, le_rfl⟩)
  obtain ⟨dB, dB'⟩ := bnds' (cmp (q/32) 0 1) (cmp_null _ _ _) (U3 hq hq') (g1 q) (g1_meas q)
    (α := q) (β := 1 - q) (fun θ _ => gb θ)
  obtain ⟨nL, nL'⟩ := bnds' (cmp (cq q) 0 (q/8)) (cmp_null _ _ _) (U1 hq hq')
    (fun θ => g1 q θ • θ) hm (α := (1 - q) * 0) (β := (1 - q) * (q/8)) (fun θ h => by
      rw [smul_eq_mul, g1_L hq hq' h]; exact pw_mul h (by linarith) le_rfl)
  obtain ⟨nR, nR'⟩ := bnds' (cmp (cq q) (1 - q/8) 1) (cmp_null _ _ _) (U2 hq hq')
    (fun θ => g1 q θ • θ) hm (α := q * (1 - q/8)) (β := q * 1) (fun θ h => by
      rw [smul_eq_mul, g1_R hq hq' h]; exact pw_mul h hq.le (by linarith))
  obtain ⟨nB, nB'⟩ := bnds' (cmp (q/32) 0 1) (cmp_null _ _ _) (U3 hq hq')
    (fun θ => g1 q θ • θ) hm (α := 0) (β := 1 - q) (fun θ h => by
      rw [smul_eq_mul]; exact pw_g hq hq' h _ (gb θ))
  have bd := arith_mu1 q _ _ _ _ _ _ hq hq' dL dR dL' dR' dB dB'
    nL nL' nR nR' nB nB'
  obtain ⟨i1, i2⟩ := ints1 hq hq'
  unfold mu1
  rw [i1, i2, smul_eq_mul, inv_mul_eq_div]
  obtain ⟨p1, l1, r1⟩ := bd
  exact ⟨(le_div_iff₀ p1).2 l1, (div_le_iff₀ p1).2 r1⟩

lemma mu2_bounds : 1 - 2*q ≤ mu2 q ∧ mu2 q ≤ 1 - q/2 := by
  have gb := g1_mem hq hq'
  have hm0 : Measurable (fun θ => 1 - g1 q θ) := measurable_const.sub (g1_meas q)
  have hm : Measurable (fun θ => (1 - g1 q θ) • θ) := hm0.smul measurable_id
  have gb2 : ∀ θ, q ≤ 1 - g1 q θ ∧ 1 - g1 q θ ≤ 1 - q := fun θ =>
    ⟨by linarith [(gb θ).2], by linarith [(gb θ).1]⟩
  obtain ⟨dL, dL'⟩ := bnds' (cmp (cq q) 0 (q/8)) (cmp_null _ _ _) (U1 hq hq')
    (fun θ => 1 - g1 q θ) hm0 (α := q) (β := q)
    (fun θ h => by rw [g1_L hq hq' h]; constructor <;> linarith)
  obtain ⟨dR, dR'⟩ := bnds' (cmp (cq q) (1 - q/8) 1) (cmp_null _ _ _) (U2 hq hq')
    (fun θ => 1 - g1 q θ) hm0 (α := 1 - q) (β := 1 - q)
    (fun θ h => by rw [g1_R hq hq' h]; constructor <;> linarith)
  obtain ⟨dB, dB'⟩ := bnds' (cmp (q/32) 0 1) (cmp_null _ _ _) (U3 hq hq')
    (fun θ => 1 - g1 q θ) hm0 (α := q) (β := 1 - q) (fun θ _ => gb2 θ)
  obtain ⟨nL, nL'⟩ := bnds' (cmp (cq q) 0 (q/8)) (cmp_null _ _ _) (U1 hq hq')
    (fun θ => (1 - g1 q θ) • θ) hm (α := (1 - (1 - q)) * 0) (β := (1 - (1 - q)) * (q/8))
    (fun θ h => by rw [smul_eq_mul, g1_L hq hq' h]; exact pw_mul h (by linarith) le_rfl)
  obtain ⟨nR, nR'⟩ := bnds' (cmp (cq q) (1 - q/8) 1) (cmp_null _ _ _) (U2 hq hq')
    (fun θ => (1 - g1 q θ) • θ) hm (α := (1 - q) * (1 - q/8)) (β := (1 - q) * 1)
    (fun θ h => by rw [smul_eq_mul, g1_R hq hq' h]; exact pw_mul h (by linarith) (by linarith))
  obtain ⟨nB, nB'⟩ := bnds' (cmp (q/32) 0 1) (cmp_null _ _ _) (U3 hq hq')
    (fun θ => (1 - g1 q θ) • θ) hm (α := 0) (β := 1 - q) (fun θ h => by
      rw [smul_eq_mul]; exact pw_g hq hq' h _ (gb2 θ))
  have bd := arith_mu2 q _ _ _ _ _ _ hq hq' dL dR dL' dR' dB dB'
    nL nL' nR nR' nB nB'
  obtain ⟨i1, i2⟩ := ints2 hq hq'
  unfold mu2
  rw [i1, i2, smul_eq_mul, inv_mul_eq_div]
  obtain ⟨p1, l1, r1⟩ := bd
  exact ⟨(le_div_iff₀ p1).2 l1, (div_le_iff₀ p1).2 r1⟩

end

end U1E

namespace U1E
open U1D

noncomputable def Pm (q a b : ℝ) : ℝ := (FF q).real (Ioo a b)
noncomputable def Mm (q a b : ℝ) : ℝ := (Pm q a b)⁻¹ * ∫ θ in Ioo a b, θ ∂FF q

section
variable {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1/16)
include hq hq'

lemma ivl (a b : ℝ) (hP : 0 < Pm q a b) : ∃ XL XR XB NL NR NB : ℝ,
    Pm q a b = XL + XR + XB ∧ Mm q a b * (XL + XR + XB) = NL + NR + NB ∧
    0 ≤ XL ∧ XL ≤ (1 - q/32)/2 ∧ 0 ≤ XR ∧ XR ≤ (1 - q/32)/2 ∧ 0 ≤ XB ∧ XB ≤ q/32 ∧
    0 ≤ NL ∧ NL ≤ q/8 * XL ∧ (1 - q/8) * XR ≤ NR ∧ NR ≤ XR ∧ 0 ≤ NB ∧ NB ≤ XB ∧
    (b ≤ 1 - q/8 → XR = 0) ∧ (q/8 ≤ a → XL = 0) := by
  have hP' : Pm q a b = (cmp (cq q) 0 (q/8)).real (Ioo a b) + (cmp (cq q) (1 - q/8) 1).real (Ioo a b)
      + (cmp (q/32) 0 1).real (Ioo a b) := by
    rw [Pm, FF, measureReal_add_apply, measureReal_add_apply]
  have hN : ∫ θ in Ioo a b, θ ∂FF q = ∫ θ in Ioo a b, θ ∂(cmp (cq q) 0 (q/8))
      + ∫ θ in Ioo a b, θ ∂(cmp (cq q) (1 - q/8) 1) + ∫ θ in Ioo a b, θ ∂(cmp (q/32) 0 1) := by
    rw [FF, Measure.restrict_add, Measure.restrict_add]
    exact int3 _ _ _ (restr_null (N1 hq hq') _) (restr_null (N2 hq hq') _)
      (restr_null (N3 hq hq') _) (fun θ => θ) measurable_id 1
      (fun θ h => abs_le.mpr ⟨by linarith [h.1], h.2⟩)
  obtain ⟨bL, bL'⟩ := bnds' ((cmp (cq q) 0 (q/8)).restrict (Ioo a b)) (restr_null (cmp_null _ _ _) _)
    (measureReal_restrict_apply_univ _) (fun θ => θ) measurable_id (α := 0) (β := q/8)
    (fun θ h => ⟨h.1, h.2⟩)
  obtain ⟨bR, bR'⟩ := bnds' ((cmp (cq q) (1 - q/8) 1).restrict (Ioo a b))
    (restr_null (cmp_null _ _ _) _)
    (measureReal_restrict_apply_univ _) (fun θ => θ) measurable_id (α := 1 - q/8) (β := 1)
    (fun θ h => ⟨h.1, h.2⟩)
  obtain ⟨bB, bB'⟩ := bnds' ((cmp (q/32) 0 1).restrict (Ioo a b)) (restr_null (cmp_null _ _ _) _)
    (measureReal_restrict_apply_univ _) (fun θ => θ) measurable_id (α := 0) (β := 1)
    (fun θ h => ⟨h.1, h.2⟩)
  refine ⟨(cmp (cq q) 0 (q/8)).real (Ioo a b), (cmp (cq q) (1 - q/8) 1).real (Ioo a b),
    (cmp (q/32) 0 1).real (Ioo a b), ∫ θ in Ioo a b, θ ∂(cmp (cq q) 0 (q/8)),
    ∫ θ in Ioo a b, θ ∂(cmp (cq q) (1 - q/8) 1), ∫ θ in Ioo a b, θ ∂(cmp (q/32) 0 1), hP', ?_, measureReal_nonneg,
    (measureReal_mono (subset_univ _)).trans (U1 hq hq').le, measureReal_nonneg,
    (measureReal_mono (subset_univ _)).trans (U2 hq hq').le, measureReal_nonneg,
    (measureReal_mono (subset_univ _)).trans (U3 hq hq').le,
    by linarith, by linarith, bR, by linarith, by linarith, by linarith,
    fun h => cmp_Ioo_zero _ _ _ a b (Or.inl h), fun h => cmp_Ioo_zero _ _ _ a b (Or.inr h)⟩
  rw [← hP', ← hN, Mm]
  field_simp

lemma ivl_S (a b : ℝ) (hP : 0 < Pm q a b) (hM : Mm q a b = mu1 q ∨ Mm q a b = mu2 q) :
    Pm q a b ≤ 1/2 + 8*q := by
  obtain ⟨XL, XR, XB, NL, NR, NB, hPe, hMN, h0L, hLr, h0R, hRr, h0B, hBe, hNL0, hNL, hNR, hNR',
    hNB0, hNB, -, -⟩ := ivl hq hq' a b hP
  have m1 := mu1_bounds hq hq'; have m2 := mu2_bounds hq hq'
  rw [hPe]
  rcases hM with h | h
  · rw [h] at hMN
    exact arith_S1 q XL XR XB NL NR NB _ hq hq' h0L hLr h0R h0B hBe hNL0 hNR hNB0 m1.1 m1.2 hMN
  · rw [h] at hMN
    exact arith_S2 q XL XR XB NL NR NB _ hq hq' h0L hRr h0R h0B hBe hNL hNR' hNB m2.1 m2.2 hMN

lemma ivl_P1 (a b : ℝ) (hP : 0 < Pm q a b) (hM : Mm q a b = mu1 q) (hb : b ≤ 1 - q/8) :
    Pm q a b ≤ 1/4 := by
  obtain ⟨XL, XR, XB, NL, NR, NB, hPe, hMN, h0L, hLr, h0R, hRr, h0B, hBe, hNL0, hNL, hNR, hNR',
    hNB0, hNB, hz, -⟩ := ivl hq hq' a b hP
  have m1 := mu1_bounds hq hq'
  rw [hPe]; rw [hM] at hMN
  exact arith_P1 q XL XR XB NL NR NB _ hq hq' h0L (hz hb) h0B hBe hNL hNR' hNB m1.1 m1.2 hMN

lemma ivl_P2 (a b : ℝ) (hP : 0 < Pm q a b) (hM : Mm q a b = mu2 q) (ha : q/8 ≤ a) :
    Pm q a b ≤ 1/4 := by
  obtain ⟨XL, XR, XB, NL, NR, NB, hPe, hMN, h0L, hLr, h0R, hRr, h0B, hBe, hNL0, hNL, hNR, hNR',
    hNB0, hNB, -, hz⟩ := ivl hq hq' a b hP
  have m2 := mu2_bounds hq hq'
  rw [hPe]; rw [hM] at hMN
  exact arith_P2 q XL XR XB NL NR NB _ hq hq' (hz ha) h0R h0B hBe hNL0 hNR hNB0 m2.1 m2.2 hMN

lemma part_le {K : ℕ} (π : Scheme ℝ K) (hπ : IsIntervalPartitional K π) :
    expUtil (FF q) (uu q) π ≤ 1/2 + 8*q := by
  haveI := FF_prob hq hq'
  obtain ⟨a, ha0, haK, hmono, hsig⟩ := hπ
  have hF0 := FF_null hq hq'
  have hac : FF q ≪ volume := (FF_prior hq hq').2.1
  have m1 := mu1_bounds hq hq'; have m2 := mu2_bounds hq hq'
  set t : Fin K → ℝ := fun i => Pm q (a i) (a (i + 1)) * uu q (Mm q (a i) (a (i + 1))) with ht
  set M : Fin K → ℝ := fun i => Mm q (a i) (a (i + 1)) with hMdef
  have hEU : expUtil (FF q) (uu q) π = ∑ i, t i := by
    unfold expUtil
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sigProb_part (FF q) hF0 hac π a ha0 haK hsig i,
      postMean_part (FF q) hF0 hac π a ha0 haK hsig i]
    rfl
  rw [hEU]
  have hnz : ∀ k, t k ≠ 0 → t k = Pm q (a k) (a (k + 1)) ∧ 0 < Pm q (a k) (a (k + 1)) ∧
      (M k = mu1 q ∨ M k = mu2 q) := by
    intro k hk
    simp only [ht, hMdef] at hk ⊢
    rw [uu_eq] at hk ⊢
    split_ifs at hk ⊢ with hc
    · refine ⟨mul_one _, lt_of_le_of_ne measureReal_nonneg (fun h => hk ?_), hc⟩
      rw [Pm] at h ⊢; rw [← h, zero_mul]
    · exact absurd (mul_zero _) hk
  have hin : ∀ k, t k ≠ 0 → a k < M k ∧ M k < a (k + 1) := fun k hk =>
    mean_inside (FF q) hF0 _ _ (hnz k hk).2.1
  apply sum_le_of_two t M (mu1 q) (mu2 q) (1/2 + 8*q) (fun k hk => (hnz k hk).2.2)
  · intro k l hk hl e
    exact Ioo_disj hmono k l (M k) (hin k hk) (by rw [e]; exact hin l hl)
  · intro k hk
    obtain ⟨htk, hP, hM⟩ := hnz k hk
    rw [htk]; exact ivl_S hq hq' _ _ hP hM
  · intro k l hk hl hk1 hl2
    obtain ⟨htk, hPk, -⟩ := hnz k hk
    obtain ⟨htl, hPl, -⟩ := hnz l hl
    have ik := hin k hk; have il := hin l hl
    rw [hk1] at ik; rw [hl2] at il
    have hkl : (k : ℕ) < l := by
      rcases lt_trichotomy (k : ℕ) l with h | h | h
      · exact h
      · exfalso; have : k = l := Fin.ext h
        subst this; rw [hk1] at hl2; linarith [m1.2, m2.1]
      · exfalso; have := cut_mono hmono (l + 1) k (by omega) (by omega)
        linarith [ik.1, il.2, m1.2, m2.1]
    have hcut := cut_mono hmono (k + 1) l (by omega) (by omega)
    rw [htk, htl]
    have e1 := ivl_P1 hq hq' _ _ hPk hk1 (by linarith [il.1, m2.2])
    have e2 := ivl_P2 hq hq' _ _ hPl hl2 (by linarith [ik.2, m1.1])
    linarith
  · linarith

end

end U1E

theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Measure ℝ) (u : ℝ → ℝ), IsContinuousPrior stateInterval F ∧
      IsUtility stateInterval u ∧ ∀ K : ℕ, 2 ≤ K →
        0 < OPT F u K ∧ OPTpart F u K ≤ (1 / 2 + ε) * OPT F u K := by
  set q := min ε (1/2) / 8 with hqdef
  have hq : 0 < q := by rw [hqdef]; have := lt_min hε (by norm_num : (0:ℝ) < 1/2); linarith
  have hq' : q ≤ 1/16 := by rw [hqdef]; have := min_le_right ε (1/2); linarith
  have h8 : 8 * q ≤ ε := by rw [hqdef]; have := min_le_left ε (1/2); linarith
  refine ⟨U1E.FF q, U1E.uu q, U1E.FF_prior hq hq', U1E.uu_util q, fun K hK => ?_⟩
  have h1 := U1E.opt_ge hq hq' K hK
  refine ⟨by linarith, ?_⟩
  have h2 : OPTpart (U1E.FF q) (U1E.uu q) K ≤ 1/2 + 8*q :=
    Real.iSup_le (fun π => U1E.part_le hq hq' π.1 π.2) (by linarith)
  nlinarith
