-- Prove2me | solution 1 for CertDRO.Conc.deviation_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:10:28.238801+00:00
-- url     : https://prove2.me/submissions/ee2bee90-b22e-4925-8dd9-9052974fc02f

import Mathlib
import Definitions.hex_df.hex_8e.Def_CertDRO_Conc_model

namespace CertDRO.Conc
open MeasureTheory

lemma optCond {m : ℕ} (Z : Set (CertDRO.SGD.Data m)) (l cc : CertDRO.SGD.Data m → ℝ) (g : CertDRO.SGD.Data m)
    (γ : ℝ) (hγ : 0 ≤ γ) (hcc : StrongConvexOn Z 1 cc) (z₁ z₂ : CertDRO.SGD.Data m)
    (h1 : z₁ ∈ Z) (h2 : z₂ ∈ Z) (hg : HasGradientAt l g z₁)
    (hmax : ∀ z ∈ Z, l z - γ * cc z ≤ l z₁ - γ * cc z₁) :
    inner ℝ g (z₂ - z₁) ≤ γ * (cc z₂ - cc z₁) - γ / 2 * ‖z₁ - z₂‖ ^ 2 := by
  set v := z₂ - z₁ with hv
  set D := ‖z₁ - z₂‖ with hD
  set φ : ℝ → ℝ := fun t => l (z₁ + t • v) - l z₁ - γ * t * (cc z₂ - cc z₁) + γ / 2 * (t * (1 - t) * D ^ 2) with hφ
  have hder : HasDerivAt φ (inner ℝ g v - γ * (cc z₂ - cc z₁) + γ / 2 * D ^ 2) 0 := by
    have h1' : HasDerivAt (fun t : ℝ => z₁ + t • v) v 0 := by
      have := ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z₁
      simpa using this
    have hl : HasFDerivAt l (InnerProductSpace.toDual ℝ _ g) (z₁ + (0:ℝ) • v) := by
      rw [zero_smul, add_zero]; exact hg.hasFDerivAt
    have h3 := hl.comp_hasDerivAt (0:ℝ) h1'
    have h4 : HasDerivAt (fun t : ℝ => γ * t * (cc z₂ - cc z₁)) (γ * (cc z₂ - cc z₁)) 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).const_mul γ).mul_const (cc z₂ - cc z₁))
    have h5 : HasDerivAt (fun t : ℝ => γ / 2 * (t * (1 - t) * D ^ 2)) (γ / 2 * D ^ 2) 0 := by
      have : HasDerivAt (fun t : ℝ => t * (1 - t) * D ^ 2) (D ^ 2) 0 := by
        have h := (((hasDerivAt_id' (0:ℝ)).mul ((hasDerivAt_id' (0:ℝ)).const_sub 1))).mul_const (D ^ 2)
        refine h.congr_deriv ?_; simp
      exact this.const_mul _
    have := ((h3.sub_const (l z₁)).sub h4).add h5
    refine this.congr_deriv ?_
    simp [InnerProductSpace.toDual_apply_apply]
  have hle : ∀ t ∈ Set.Icc (0:ℝ) 1, φ t ≤ φ 0 := by
    intro t ht
    have hw : z₁ + t • v ∈ Z := by
      have := hcc.1 h1 h2 (show (0:ℝ) ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
      convert this using 1
      simp [hv, smul_sub, sub_smul]; abel
    have hsc := hcc.2 h1 h2 (show (0:ℝ) ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
    have hm := hmax _ hw
    have heq : (1 - t) • z₁ + t • z₂ = z₁ + t • v := by
      simp [hv, smul_sub, sub_smul]; abel
    rw [heq] at hsc
    simp only [smul_eq_mul] at hsc
    have h0 : φ 0 = 0 := by simp [hφ]
    rw [h0]
    simp only [hφ]
    have : D = ‖z₁ - z₂‖ := rfl
    nlinarith [mul_le_mul_of_nonneg_left hsc hγ]
  have hloc : IsLocalMaxOn φ (Set.Icc (0:ℝ) 1) 0 :=
    Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => hle t ht)
  have hpos : (1:ℝ) ∈ posTangentConeAt (Set.Icc (0:ℝ) 1) 0 :=
    mem_posTangentConeAt_of_segment_subset (by simp [segment_eq_Icc])
  have := hloc.hasFDerivWithinAt_nonpos hder.hasFDerivAt.hasFDerivWithinAt hpos
  simp at this
  linarith


lemma stab {d m : ℕ} (Z : Set (CertDRO.SGD.Data m)) (Θ : Set (CertDRO.SGD.Param d))
    (ℓ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → ℝ) (gθ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Param d)
    (gz : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m) (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ) (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m)
    (Lθθ Lzz Lθz Lzθ γ : ℝ)
    (hA : CertDRO.SGD.AssumptionA Z c) (hB : AssumptionB Θ Z ℓ gθ gz Lθθ Lzz Lθz Lzθ)
    (hγ : Lzz < γ) (hT : IsTransportMap Θ Z ℓ c γ T)
    (z : CertDRO.SGD.Data m) (hz : z ∈ Z) (θ₁ : CertDRO.SGD.Param d) (h1 : θ₁ ∈ Θ) (θ₂ : CertDRO.SGD.Param d) (h2 : θ₂ ∈ Θ) :
    (γ - Lzz) * ‖T θ₁ z - T θ₂ z‖ ≤ Lzθ * ‖θ₁ - θ₂‖ := by
  obtain ⟨_, _, _, hLzθ⟩ := hB.nonneg
  have hγ0 : 0 ≤ γ := by linarith
  obtain ⟨hz1, hm1⟩ := hT θ₁ h1 z hz
  obtain ⟨hz2, hm2⟩ := hT θ₂ h2 z hz
  set z₁ := T θ₁ z
  set z₂ := T θ₂ z
  have I1 := optCond Z (fun w => ℓ θ₁ w) (fun w => c w z) (gz θ₁ z₁) γ hγ0 (hA.strongConvexOn z hz) z₁ z₂ hz1 hz2
    (hB.hasGradient_z θ₁ h1 z₁ hz1) hm1
  have I2 := optCond Z (fun w => ℓ θ₂ w) (fun w => c w z) (gz θ₂ z₂) γ hγ0 (hA.strongConvexOn z hz) z₂ z₁ hz2 hz1
    (hB.hasGradient_z θ₂ h2 z₂ hz2) hm2
  set D := ‖z₁ - z₂‖ with hD
  have hD' : ‖z₂ - z₁‖ = D := norm_sub_rev _ _
  rw [hD'] at I2
  have hsum : γ * D ^ 2 ≤ inner ℝ (gz θ₂ z₂ - gz θ₁ z₁) (z₂ - z₁) := by
    have e : inner ℝ (gz θ₂ z₂ - gz θ₁ z₁) (z₂ - z₁) = inner ℝ (gz θ₂ z₂) (z₂ - z₁) - inner ℝ (gz θ₁ z₁) (z₂ - z₁) := inner_sub_left _ _ _
    have e2 : inner ℝ (gz θ₂ z₂) (z₁ - z₂) = - inner ℝ (gz θ₂ z₂) (z₂ - z₁) := by
      rw [← inner_neg_right, neg_sub]
    rw [e]; rw [e2] at I2; linarith
  have hn : ‖gz θ₂ z₂ - gz θ₁ z₁‖ ≤ Lzz * D + Lzθ * ‖θ₁ - θ₂‖ := by
    have a1 := hB.lip_zz θ₂ h2 z₂ hz2 z₁ hz1
    have a2 := hB.lip_zθ θ₂ h2 θ₁ h1 z₁ hz1
    have : ‖z₂ - z₁‖ = D := hD'
    have a3 : ‖θ₂ - θ₁‖ = ‖θ₁ - θ₂‖ := norm_sub_rev _ _
    calc ‖gz θ₂ z₂ - gz θ₁ z₁‖ = ‖(gz θ₂ z₂ - gz θ₂ z₁) + (gz θ₂ z₁ - gz θ₁ z₁)‖ := by congr 1; abel
      _ ≤ ‖gz θ₂ z₂ - gz θ₂ z₁‖ + ‖gz θ₂ z₁ - gz θ₁ z₁‖ := norm_add_le _ _
      _ ≤ _ := by rw [this] at a1; rw [a3] at a2; linarith
  have hcs : inner ℝ (gz θ₂ z₂ - gz θ₁ z₁) (z₂ - z₁) ≤ ‖gz θ₂ z₂ - gz θ₁ z₁‖ * D := by
    have := real_inner_le_norm (gz θ₂ z₂ - gz θ₁ z₁) (z₂ - z₁)
    rwa [hD'] at this
  have hD0 : 0 ≤ D := norm_nonneg _
  rcases hD0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp; positivity
  · have : γ * D ^ 2 ≤ (Lzz * D + Lzθ * ‖θ₁ - θ₂‖) * D :=
      hsum.trans (hcs.trans (mul_le_mul_of_nonneg_right hn hD0))
    nlinarith

lemma cdiff {d m : ℕ} (Z : Set (CertDRO.SGD.Data m)) (Θ : Set (CertDRO.SGD.Param d))
    (ℓ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → ℝ)
    (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ) (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m)
    (γ Lc Mℓ : ℝ) (hγ : 0 < γ) (hA : CertDRO.SGD.AssumptionA Z c)
    (hT : IsTransportMap Θ Z ℓ c γ T)
    (hcase : CaseI Z c Lc ∨ CaseII Θ Z ℓ γ Lc Mℓ)
    (z : CertDRO.SGD.Data m) (hz : z ∈ Z) (θ₁ : CertDRO.SGD.Param d) (h1 : θ₁ ∈ Θ) (θ₂ : CertDRO.SGD.Param d) (h2 : θ₂ ∈ Θ) :
    |c (T θ₁ z) z - c (T θ₂ z) z| ≤ Lc * ‖T θ₁ z - T θ₂ z‖ := by
  obtain ⟨hz1, hm1⟩ := hT θ₁ h1 z hz
  obtain ⟨hz2, hm2⟩ := hT θ₂ h2 z hz
  rcases hcase with hI | hII
  · exact hI.lip_fst _ hz1 _ hz2 z hz
  · have a1 := hm1 _ hz2
    have a2 := hm2 _ hz1
    have b1 := hII.lip θ₁ h1 _ hz1 _ hz2
    have b2 := hII.lip θ₂ h2 _ hz1 _ hz2
    rw [abs_le] at b1 b2 ⊢
    constructor
    · by_contra hneg; push_neg at hneg
      nlinarith [hII.nonneg, norm_nonneg (T θ₁ z - T θ₂ z)]
    · by_contra hneg; push_neg at hneg
      nlinarith [hII.nonneg, norm_nonneg (T θ₁ z - T θ₂ z)]


lemma cbound {d m : ℕ} (Z : Set (CertDRO.SGD.Data m)) (Θ : Set (CertDRO.SGD.Param d))
    (ℓ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → ℝ)
    (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ) (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m)
    (γ Lc Mℓ Mz K : ℝ) (hγ : 0 < γ) (hZbdd : ∀ z ∈ Z, ‖z‖ ≤ Mz)
    (hA : CertDRO.SGD.AssumptionA Z c) (hT : IsTransportMap Θ Z ℓ c γ T)
    (hcase : (CaseI Z c Lc ∧ K = 2 * Lc * Mz) ∨ (CaseII Θ Z ℓ γ Lc Mℓ ∧ K = Mℓ / γ))
    (z : CertDRO.SGD.Data m) (hz : z ∈ Z) (θ : CertDRO.SGD.Param d) (hθ : θ ∈ Θ) :
    |c (T θ z) z| ≤ K := by
  obtain ⟨hz1, hm1⟩ := hT θ hθ z hz
  rcases hcase with ⟨hI, hK⟩ | ⟨hII, hK⟩
  · have h := hI.lip_fst _ hz1 z hz z hz
    rw [hA.diag z hz, sub_zero] at h
    have h2 : ‖T θ z - z‖ ≤ 2 * Mz := by
      calc ‖T θ z - z‖ ≤ ‖T θ z‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ Mz + Mz := add_le_add (hZbdd _ hz1) (hZbdd _ hz)
        _ = 2 * Mz := by ring
    rw [hK]
    calc |c (T θ z) z| ≤ Lc * ‖T θ z - z‖ := h
      _ ≤ Lc * (2 * Mz) := mul_le_mul_of_nonneg_left h2 hI.nonneg
      _ = _ := by ring
  · have h := hm1 z hz
    rw [hA.diag z hz, mul_zero, sub_zero] at h
    have h0 := hA.nonneg _ hz1 z hz
    have hr := hII.range θ hθ _ hz1
    have hr' := hII.range θ hθ z hz
    rw [abs_of_nonneg h0, hK, le_div_iff₀ hγ]
    nlinarith

lemma emp_lip {d m n : ℕ} (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ)
    (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m)
    (ω : Fin n → CertDRO.SGD.Data m) (θ₁ θ₂ : CertDRO.SGD.Param d) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (h : ∀ i, |c (T θ₁ (ω i)) (ω i) - c (T θ₂ (ω i)) (ω i)| ≤ Λ) :
    |empLevel T c ω θ₁ - empLevel T c ω θ₂| ≤ Λ := by
  unfold empLevel
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  have h1 : |∑ i, (c (T θ₁ (ω i)) (ω i) - c (T θ₂ (ω i)) (ω i))| ≤ n * Λ := by
    calc _ ≤ ∑ i, |c (T θ₁ (ω i)) (ω i) - c (T θ₂ (ω i)) (ω i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, Λ := Finset.sum_le_sum (fun i _ => h i)
      _ = n * Λ := by simp
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)]
  rcases Nat.eq_zero_or_pos n with h0 | hp
  · subst h0; simpa using hΛ
  · have hn : (0:ℝ) < n := by exact_mod_cast hp
    calc (n:ℝ)⁻¹ * _ ≤ (n:ℝ)⁻¹ * (n * Λ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Λ := by field_simp

lemma pop_lip {d m : ℕ} (Z : Set (CertDRO.SGD.Data m)) (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ)
    (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m)
    (P₀ : Measure (CertDRO.SGD.Data m)) [IsProbabilityMeasure P₀] (hP₀ : P₀ Zᶜ = 0)
    (θ₁ θ₂ : CertDRO.SGD.Param d) (Λ B : ℝ)
    (m1 : AEMeasurable (fun z => c (T θ₁ z) z) P₀) (m2 : AEMeasurable (fun z => c (T θ₂ z) z) P₀)
    (b1 : ∀ z ∈ Z, |c (T θ₁ z) z| ≤ B) (b2 : ∀ z ∈ Z, |c (T θ₂ z) z| ≤ B)
    (h : ∀ z ∈ Z, |c (T θ₁ z) z - c (T θ₂ z) z| ≤ Λ) :
    |popLevel T c P₀ θ₁ - popLevel T c P₀ θ₂| ≤ Λ := by
  have hae : ∀ᵐ z ∂P₀, z ∈ Z := by
    rw [ae_iff]; exact hP₀
  have i1 : Integrable (fun z => c (T θ₁ z) z) P₀ :=
    Integrable.of_bound m1.aestronglyMeasurable B (by filter_upwards [hae] with z hz; simpa using b1 z hz)
  have i2 : Integrable (fun z => c (T θ₂ z) z) P₀ :=
    Integrable.of_bound m2.aestronglyMeasurable B (by filter_upwards [hae] with z hz; simpa using b2 z hz)
  unfold popLevel
  rw [← integral_sub i1 i2]
  have := norm_integral_le_of_norm_le_const (μ := P₀) (f := fun z => c (T θ₁ z) z - c (T θ₂ z) z) (C := Λ)
    (by filter_upwards [hae] with z hz; simpa using h z hz)
  simpa using this


theorem lem5 {d m : ℕ} (Z : Set (CertDRO.SGD.Data m)) (hZ : Convex ℝ Z) (Θ : Set (CertDRO.SGD.Param d))
    (ℓ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → ℝ) (gθ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Param d)
    (gz : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m) (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ) (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m)
    (Lθθ Lzz Lθz Lzθ γ Lc Mℓ : ℝ)
    (hA : CertDRO.SGD.AssumptionA Z c) (hB : AssumptionB Θ Z ℓ gθ gz Lθθ Lzz Lθz Lzθ)
    (hγ : Lzz < γ) (hT : IsTransportMap Θ Z ℓ c γ T)
    (hcase : CaseI Z c Lc ∨ CaseII Θ Z ℓ γ Lc Mℓ) :
    ∀ z ∈ Z, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      |c (T θ₁ z) z - c (T θ₂ z) z| ≤ Lc * Lzθ / (γ - Lzz) * ‖θ₁ - θ₂‖ := by
  intro z hz θ₁ h1 θ₂ h2
  obtain ⟨hLθθ, hLzz, _, hLzθ⟩ := hB.nonneg
  have hγp : 0 < γ := by linarith
  have hc := cdiff Z Θ ℓ c T γ Lc Mℓ hγp hA hT hcase z hz θ₁ h1 θ₂ h2
  have hs := stab Z Θ ℓ gθ gz c T Lθθ Lzz Lθz Lzθ γ hA hB hγ hT z hz θ₁ h1 θ₂ h2
  have hLc : 0 ≤ Lc := by rcases hcase with h | h; exact h.nonneg; exact h.nonneg
  have hg : 0 < γ - Lzz := by linarith
  have : ‖T θ₁ z - T θ₂ z‖ ≤ Lzθ / (γ - Lzz) * ‖θ₁ - θ₂‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]; linarith
  calc _ ≤ Lc * ‖T θ₁ z - T θ₂ z‖ := hc
    _ ≤ Lc * (Lzθ / (γ - Lzz) * ‖θ₁ - θ₂‖) := mul_le_mul_of_nonneg_left this hLc
    _ = _ := by ring


end CertDRO.Conc

open CertDRO.Conc MeasureTheory

theorem solution {d m n : ℕ} (Z : Set (CertDRO.SGD.Data m)) (hZ : Convex ℝ Z) (Θ : Set (CertDRO.SGD.Param d))
    (ℓ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → ℝ) (gθ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Param d)
    (gz : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m) (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ) (T : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m)
    (P₀ : Measure (CertDRO.SGD.Data m)) [IsProbabilityMeasure P₀]
    (Lθθ Lzz Lθz Lzθ γ Lc Mℓ Mz : ℝ)
    (hZbdd : ∀ z ∈ Z, ‖z‖ ≤ Mz)
    (hA : CertDRO.SGD.AssumptionA Z c) (hB : AssumptionB Θ Z ℓ gθ gz Lθθ Lzz Lθz Lzθ)
    (hγ : Lzz < γ) (hT : IsTransportMap Θ Z ℓ c γ T)
    (hcase : CaseI Z c Lc ∨ CaseII Θ Z ℓ γ Lc Mℓ)
    (hP₀ : P₀ Zᶜ = 0) (hmeas : ∀ θ ∈ Θ, AEMeasurable (fun z => c (T θ z) z) P₀)
    (ω : Fin n → CertDRO.SGD.Data m) (hω : ∀ i, ω i ∈ Z) :
    ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      |deviation T c P₀ ω θ₁ - deviation T c P₀ ω θ₂| ≤
        2 * Lc * Lzθ / (γ - Lzz) * ‖θ₁ - θ₂‖ := by
  intro θ₁ h1 θ₂ h2
  obtain ⟨_, hLzz, _, hLzθ⟩ := hB.nonneg
  have hγp : 0 < γ := by linarith
  have hg : 0 < γ - Lzz := by linarith
  have hLc : 0 ≤ Lc := by rcases hcase with h | h; exact h.nonneg; exact h.nonneg
  obtain ⟨K, hKc⟩ : ∃ K, (CaseI Z c Lc ∧ K = 2 * Lc * Mz) ∨ (CaseII Θ Z ℓ γ Lc Mℓ ∧ K = Mℓ / γ) := by
    rcases hcase with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  set Λ := Lc * Lzθ / (γ - Lzz) * ‖θ₁ - θ₂‖ with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hl5 := lem5 Z hZ Θ ℓ gθ gz c T Lθθ Lzz Lθz Lzθ γ Lc Mℓ hA hB hγ hT hcase
  have he := emp_lip c T ω θ₁ θ₂ Λ hΛ0 (fun i => hl5 _ (hω i) θ₁ h1 θ₂ h2)
  have hp := pop_lip Z c T P₀ hP₀ θ₁ θ₂ Λ K (hmeas θ₁ h1) (hmeas θ₂ h2)
    (fun z hz => cbound Z Θ ℓ c T γ Lc Mℓ Mz K hγp hZbdd hA hT hKc z hz θ₁ h1)
    (fun z hz => cbound Z Θ ℓ c T γ Lc Mℓ Mz K hγp hZbdd hA hT hKc z hz θ₂ h2)
    (fun z hz => hl5 z hz θ₁ h1 θ₂ h2)
  unfold deviation
  have h3 : |(empLevel T c ω θ₁ - popLevel T c P₀ θ₁) - (empLevel T c ω θ₂ - popLevel T c P₀ θ₂)| ≤ 2 * Λ := by
    have : (empLevel T c ω θ₁ - popLevel T c P₀ θ₁) - (empLevel T c ω θ₂ - popLevel T c P₀ θ₂)
      = (empLevel T c ω θ₁ - empLevel T c ω θ₂) - (popLevel T c P₀ θ₁ - popLevel T c P₀ θ₂) := by ring
    rw [this]
    calc _ ≤ |empLevel T c ω θ₁ - empLevel T c ω θ₂| + |popLevel T c P₀ θ₁ - popLevel T c P₀ θ₂| := abs_sub _ _
      _ ≤ Λ + Λ := add_le_add he hp
      _ = 2 * Λ := by ring
  calc _ ≤ _ := abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ 2 * Λ := h3
    _ = _ := by rw [hΛ]; ring
