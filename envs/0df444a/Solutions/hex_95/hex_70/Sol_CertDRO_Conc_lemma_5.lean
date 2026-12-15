-- Prove2me | solution 1 for CertDRO.Conc.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:07:55.243757+00:00
-- url     : https://prove2.me/submissions/0c7b2baa-7735-4574-a091-d6a4054a8c97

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

end CertDRO.Conc

open CertDRO.Conc MeasureTheory

theorem solution {d m : ℕ} (Z : Set (CertDRO.SGD.Data m)) (hZ : Convex ℝ Z) (Θ : Set (CertDRO.SGD.Param d))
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
  have hc := CertDRO.Conc.cdiff Z Θ ℓ c T γ Lc Mℓ hγp hA hT hcase z hz θ₁ h1 θ₂ h2
  have hs := CertDRO.Conc.stab Z Θ ℓ gθ gz c T Lθθ Lzz Lθz Lzθ γ hA hB hγ hT z hz θ₁ h1 θ₂ h2
  have hLc : 0 ≤ Lc := by rcases hcase with h | h; exact h.nonneg; exact h.nonneg
  have hg : 0 < γ - Lzz := by linarith
  have : ‖T θ₁ z - T θ₂ z‖ ≤ Lzθ / (γ - Lzz) * ‖θ₁ - θ₂‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]; linarith
  calc _ ≤ Lc * ‖T θ₁ z - T θ₂ z‖ := hc
    _ ≤ Lc * (Lzθ / (γ - Lzz) * ‖θ₁ - θ₂‖) := mul_le_mul_of_nonneg_left this hLc
    _ = _ := by ring

