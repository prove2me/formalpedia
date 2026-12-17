-- Prove2me | solution 1 for Young.Hybrid.e1_family_bound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:32:59.901729+00:00
-- url     : https://prove2.me/submissions/9d140e82-d444-4f14-8198-86d5f356ec9b

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_21.hex_9f.Def_Young_Hybrid_ArchSep
import Definitions.hex_ea.hex_5b.Def_Young_Hybrid_BilBlocks
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_8d.hex_5f.Def_Young_Hybrid_E1Fam
import Definitions.hex_67.hex_68.Def_Young_Hybrid_E2Fam
import Definitions.hex_54.hex_ab.Def_Young_Hybrid_E2Help
import Definitions.hex_d3.hex_4e.Def_Young_Hybrid_E2Int
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f9.hex_77.Def_Young_Hybrid_SepCore
import Definitions.hex_a6.hex_fc.Def_Young_Hybrid_SepE2
import Definitions.hex_df.hex_77.Def_Young_Hybrid_SepLine
import Definitions.hex_15.hex_c1.Def_Young_Hybrid_SepPair
import Definitions.hex_ae.hex_c4.Def_Young_Hybrid_SepTools
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_ac.hex_2f.Thm_Young_Hybrid_BilBound_congr
import Theorems.hex_6d.hex_34.Thm_Young_Hybrid_BilBound_mono
import Theorems.hex_81.hex_61.Thm_Young_Hybrid_archSep
import Theorems.hex_15.hex_23.Thm_Young_Hybrid_bilBound_of_blocks
import Theorems.hex_09.hex_68.Thm_Young_Hybrid_bilBound_sep
import Theorems.hex_11.hex_3f.Thm_Young_Hybrid_bilBound_side
import Theorems.hex_db.hex_e1.Thm_Young_Hybrid_bilBound_smul
import Theorems.hex_53.hex_27.Thm_Young_Hybrid_continuous_eulerFac_comp
import Theorems.hex_00.hex_41.Thm_Young_Hybrid_continuous_fourier_gfLoc
import Theorems.hex_29.hex_c7.Thm_Young_Hybrid_continuous_lamC
import Theorems.hex_fc.hex_53.Thm_Young_Hybrid_continuous_mobCoef
import Theorems.hex_4d.hex_bc.Thm_Young_Hybrid_continuous_pairCoef
import Theorems.hex_f5.hex_53.Thm_Young_Hybrid_continuous_rhoD
import Theorems.hex_04.hex_38.Thm_Young_Hybrid_e1Line_sep
import Theorems.hex_a8.hex_b5.Thm_Young_Hybrid_eulerFac_ne_zero
import Theorems.hex_f6.hex_fd.Thm_Young_Hybrid_gammaFac_half
import Theorems.hex_c4.hex_6a.Thm_Young_Hybrid_norm_eD
import Theorems.hex_5e.hex_2c.Thm_Young_Hybrid_norm_lamC_le
import Theorems.hex_14.hex_f3.Thm_Young_Hybrid_norm_rhoD_le
import Theorems.hex_85.hex_25.Thm_Young_Hybrid_tsum_eD_norm
import Mathlib

/-!
# The polar terms beyond the truncation, for a family of pairs (Theorem 1.5, stage E2)

The polar terms at `s = 1/2` of the pieces `N* < ab ≤ Y` of the pair-kernel split separate like the
shifted-line term, with `γ_{1/2} = 1` (`gammaFac_half'`), and satisfy the same kind of bilinear
bound (`e1_family_bound`).
-/

open Complex MeasureTheory Finset
open scoped ComplexConjugate FourierTransform ContDiff

namespace Young.Hybrid

theorem gammaFac_half' (r : ℝ) : gammaFac (((1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) r = 1 := by
  rw [show (((1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) = 1 / 2 by push_cast; ring]
  exact gammaFac_half r

variable {q M L₀ : ℕ}









theorem norm_sideP_le (n : ℕ) : ‖sideP n‖ ≤ 1 := by
  unfold sideP
  rw [norm_prod]
  refine prod_le_one (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
  have e : (1 : ℂ) - (p : ℂ)⁻¹ = ((1 - (p : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
    linarith)]
  have : 0 ≤ (p : ℝ)⁻¹ := by positivity
  linarith




theorem lineS_half : lineS (1 / 2) 0 = 1 / 2 := by unfold lineS; push_cast; ring

theorem continuous_e1Line [NeZero q] [NeZero M] (hqM : q ∣ M) (ξ : DirichletCharacter ℂ q)
    (N' : ℝ) {s₁ s₂ : Finset ℕ} (h₁ : s₁ ⊆ M.primeFactors) (h₂ : s₂ ⊆ M.primeFactors)
    (C : Finset CopPair) : Continuous fun u ↦ e1Line q M hqM ξ u N' s₁ s₂ C := by
  unfold e1Line polar0
  refine (continuous_mobCoef ξ h₁ h₂).mul (continuous_finsetSum _ fun c _ ↦ ?_)
  refine (continuous_pairCoef _ c.1).mul ?_
  refine Continuous.div_const (Continuous.mul (continuous_const.mul ?_) continuous_const) _
  unfold H0
  refine Continuous.inv₀ ((continuous_eulerFac_comp M ξ (by fun_prop)).mul
    (continuous_eulerFac_comp M ξ⁻¹ (by fun_prop))) fun u ↦ mul_ne_zero ?_ ?_
  · exact eulerFac_ne_zero M ξ (by simp; norm_num)
  · exact eulerFac_ne_zero M ξ⁻¹ (by simp; norm_num)



end Young.Hybrid



open Complex MeasureTheory Finset
open scoped ComplexConjugate FourierTransform ContDiff
open Young
open Young.Hybrid
variable {q M L₀ : ℕ}

/-- **The polar terms beyond the truncation, for a family of pairs.** -/
theorem solution :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {ι₁ ι₂ : Type} (J₁ : Finset ι₁) (J₂ : Finset ι₂) (q M : ι₁ → ι₂ → ℕ)
      [∀ j₁ j₂, NeZero (q j₁ j₂)] [∀ j₁ j₂, NeZero (M j₁ j₂)]
      (hqM : ∀ j₁ j₂, q j₁ j₂ ∣ M j₁ j₂) (ξ : ∀ j₁ j₂, DirichletCharacter ℂ (q j₁ j₂))
      (Φ₁ : ι₁ → ℕ → ℂ) (Φ₂ : ι₂ → ℕ → ℂ), (∀ j n, ‖Φ₁ j n‖ ≤ 1) → (∀ j n, ‖Φ₂ j n‖ ≤ 1) →
      (∀ j₁ j₂ (n : ℕ), ξ j₁ j₂ n = conj (Φ₁ j₁ n) * Φ₂ j₂ n) →
      ∀ (L₀ : ℕ), (∀ j₁ j₂, EulerSupp (M j₁ j₂) L₀ (ξ j₁ j₂)) →
      ∀ (a : ι₁ → ℕ) (b : ι₂ → ℕ) (M₀ : ℕ),
      (∀ j₁ j₂, (M j₁ j₂).primeFactors =
        (a j₁).primeFactors ∪ ((b j₂).primeFactors ∪ M₀.primeFactors)) →
      (∀ j₁, a j₁ ≠ 0 ∧ Disjoint (a j₁).primeFactors M₀.primeFactors) →
      (∀ j₂, b j₂ ≠ 0 ∧ Disjoint (b j₂).primeFactors M₀.primeFactors) →
      ∀ {s₁ s₂ : Finset ℕ}, s₁ ⊆ L₀.primeFactors → s₂ ⊆ L₀.primeFactors →
      ∀ {N' T' Mφ : ℝ} {φ : ℝ → ℝ}, 1 ≤ T' → ContDiff ℝ ∞ φ →
      (∀ x, |φ x| ≤ Mφ ∧ |deriv φ x| ≤ Mφ ∧ |deriv (deriv φ) x| ≤ Mφ) →
      (∀ x ∈ tsupport φ, |x| ≤ 2 ∧ T' ≤ 2 * (1 + T' * |x|)) →
      ∀ (C : Finset CopPair) {Fc : ℝ}, 0 ≤ Fc → (∀ c ∈ C, ‖wHalf N' c‖ ≤ Fc) → ∀ {D₁ D₂ : ℝ},
      (∀ m : ℤ, SideSieve J₁ (blk T' m) (fun j t c ↦ lamC (Φ₁ j) t c)
        (C.filter fun c ↦ Nat.Coprime (xc c) L₀) D₁) →
      (∀ m : ℤ, SideSieve J₂ (blk T' m) (fun j t c ↦ lamC (Φ₂ j) t c)
        (C.filter fun c ↦ Nat.Coprime (xc c) L₀) D₂) →
      ∀ S₁ S₂ : Set ℝ, BilBound J₁ J₂ S₁ S₂
        (fun j₁ t₁ j₂ t₂ ↦ (φ ((t₂ - t₁) / T') : ℂ) * (sideP (Nat.gcd (a j₁) (b j₂)) *
          e1Line (q j₁ j₂) (M j₁ j₂) (hqM j₁ j₂) (ξ j₁ j₂) (t₂ - t₁) N' s₁ s₂ C))
        (K₀ * Mφ * (∏ p ∈ L₀.primeFactors, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ^ 2 * Fc *
          Real.sqrt D₁ * Real.sqrt D₂) := by
  obtain ⟨CA, hCA, hA⟩ := archSep (σ₀ := 1 / 2) (by norm_num) le_rfl
  set G := ‖gwM ((1 / 2 : ℝ) : ℂ)‖ / 2 with hG
  refine ⟨9 * (G * CA), by positivity, ?_⟩
  intro ι₁ ι₂ J₁ J₂ q M _ _ hqM ξ Φ₁ Φ₂ hΦ₁ hΦ₂ hξ L₀ hE a b M₀ hMpf hd₁ hd₂ s₁ s₂ h₁ h₂
    N' T' Mφ φ hT hφ hM hsupp C Fc hFc0 hFc D₁ D₂ hD₁ hD₂ S₁ S₂
  have hT0 : 0 < T' := by linarith
  have hMφ : 0 ≤ Mφ := (abs_nonneg _).trans (hM 0).1
  set P := C.filter fun c ↦ Nat.Coprime (xc c) L₀ with hP
  obtain ⟨hES, hEv⟩ := tsum_eD_norm L₀ (ε := 1 / 2) (by norm_num)
  set SE := ∑' d : Nat.factoredNumbers L₀.primeFactors × Nat.factoredNumbers L₀.primeFactors,
      ((d.1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((d.2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) with hSE
  have hSE0 : 0 ≤ SE := tsum_nonneg fun _ ↦ by positivity
  set Kc := G * CA * Mφ * SE * (Fc * Real.sqrt D₁ * Real.sqrt D₂) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set K : ι₁ → ℝ → ι₂ → ℝ → ℂ := fun j₁ t₁ j₂ t₂ ↦ (φ ((t₂ - t₁) / T') : ℂ) *
    (sideP (Nat.gcd (a j₁) (b j₂)) *
      e1Line (q j₁ j₂) (M j₁ j₂) (hqM j₁ j₂) (ξ j₁ j₂) (t₂ - t₁) N' s₁ s₂ C) with hKdef
  have hsM₁ : ∀ j₁ j₂, s₁ ⊆ (M j₁ j₂).primeFactors := fun j₁ j₂ ↦ h₁.trans (hE j₁ j₂).sub
  have hsM₂ : ∀ j₁ j₂, s₂ ⊆ (M j₁ j₂).primeFactors := fun j₁ j₂ ↦ h₂.trans (hE j₁ j₂).sub
  have hφc : Continuous fun t : ℝ ↦ (φ (t / T') : ℂ) :=
    continuous_ofReal.comp (hφ.continuous.comp (continuous_id.div_const T'))
  have hblk : ∀ m₁ m₂ : ℤ, BilBound J₁ J₂ (blk T' m₁) (blk T' m₂) K Kc := by
    intro m₁ m₂
    obtain ⟨hFi, hinv, hFb⟩ := hA φ Mφ T' (1 / 2) 0 hφ hM hsupp hT le_rfl le_rfl
    set F := 𝓕 (gfLoc (((1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) φ T') with hF
    have hFc' : Continuous F := continuous_fourier_gfLoc (by simp) (by simp; norm_num) hφ
      (fun x hx ↦ (hsupp x hx).1) hT0
    have hsep := bilBound_sep (J₁ := J₁) (J₂ := J₂) (S₁ := blk T' m₁) (S₂ := blk T' m₂) F hFi hFc'
      (eD (lineS (1 / 2) 0)) hES (fun d ↦ (norm_eD 0 d).le)
      (fun d j t ↦ rhoD (Φ₁ j) (primeProd s₁) (primeProd s₂) d t)
      (fun d j t ↦ rhoD (Φ₂ j) (primeProd s₁) (primeProd s₂) d t)
      (fun d j ↦ continuous_rhoD _ _ _ d) (fun d j ↦ continuous_rhoD _ _ _ d)
      (fun d j t ↦ norm_rhoD_le (hΦ₁ j) _ _ d t) (fun d j t ↦ norm_rhoD_le (hΦ₂ j) _ _ d t)
      P (wHalf N') hFc0 (fun c hc ↦ hFc c (mem_filter.1 hc).1)
      (fun j c ↦ continuous_lamC (Φ₁ j) c) (fun j c ↦ continuous_lamC (Φ₂ j) c)
      (fun j t c ↦ norm_lamC_le (hΦ₁ j) t c) (fun j t c ↦ norm_lamC_le (hΦ₂ j) t c)
      (hD₁ m₁) (hD₂ m₂)
    have hB0 : 0 ≤ (∫ v, ‖F v‖) * SE * (Fc * Real.sqrt D₁ * Real.sqrt D₂) := by
      have : 0 ≤ ∫ v, ‖F v‖ := integral_nonneg fun _ ↦ norm_nonneg _
      positivity
    have hside := bilBound_side hsep hB0
      (ρ₁ := fun j _ ↦ conj (sideP (a j))) (ρ₂ := fun j _ ↦ sideP (b j))
      (fun _ ↦ continuous_const) (fun _ ↦ continuous_const) zero_le_one zero_le_one
      (fun j _ ↦ by rw [Complex.norm_conj]; exact norm_sideP_le _)
      (fun j _ ↦ norm_sideP_le _)
      (T₁ := blk T' m₁) (T₂ := blk T' m₂) (fun _ _ h h' ↦ absurd h' h) (fun _ _ h h' ↦ absurd h' h)
    have hz := bilBound_smul (gwM ((1 / 2 : ℝ) : ℂ) / 2 * sideP M₀ * (-1) ^ (s₁.card + s₂.card))
      hside
    refine (hz.congr fun j₁ t₁ j₂ t₂ ↦ ?_).mono ?_
    · simp only [hKdef]
      rw [e1Line_sep (hqM j₁ j₂) (hξ j₁ j₂) (hE j₁ j₂) h₁ h₂ N' (hMpf j₁ j₂) (hd₁ j₁).1 (hd₂ j₂).1
        (hd₁ j₁).2 (hd₂ j₂).2
        C t₁ t₂, ← hP, ← lineS_half, ← hinv (t₂ - t₁), Complex.conj_conj]
      unfold gfLoc
      rw [gammaFac_half', tsum_mul_right]
      ring
    · have hFb' : ∫ v, ‖F v‖ ≤ CA * Mφ := by
        have := hFb
        simp only [abs_zero, add_zero, one_pow, mul_one, show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num,
          Real.rpow_zero] at this
        exact this
      have hn : ‖gwM ((1 / 2 : ℝ) : ℂ) / 2 * sideP M₀ * (-1) ^ (s₁.card + s₂.card)‖ ≤ G := by
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, norm_div,
          Complex.norm_two]
        calc ‖gwM ((1 / 2 : ℝ) : ℂ)‖ / 2 * ‖sideP M₀‖ ≤ ‖gwM ((1 / 2 : ℝ) : ℂ)‖ / 2 * 1 := by
              gcongr; exact norm_sideP_le _
          _ = G := mul_one _
      have hS0 : 0 ≤ Fc * Real.sqrt D₁ * Real.sqrt D₂ := by positivity
      calc ‖gwM ((1 / 2 : ℝ) : ℂ) / 2 * sideP M₀ * (-1) ^ (s₁.card + s₂.card)‖ *
            (1 * 1 * ((∫ v, ‖F v‖) * SE * (Fc * Real.sqrt D₁ * Real.sqrt D₂)))
          ≤ G * (1 * 1 * ((CA * Mφ) * SE * (Fc * Real.sqrt D₁ * Real.sqrt D₂))) := by
            gcongr
        _ = Kc := by simp only [hKc]; ring
  have hfin : BilBound J₁ J₂ S₁ S₂ K (9 * Kc) := by
    refine bilBound_of_blocks (fun j₁ j₂ ↦ ?_) hT0 (fun j₁ t₁ j₂ t₂ ht ↦ ?_) hKc0
      (fun m₁ m₂ _ ↦ hblk m₁ m₂) S₁ S₂
    · exact (hφc.comp (continuous_snd.sub continuous_fst)).mul (continuous_const.mul
        ((continuous_e1Line (hqM j₁ j₂) (ξ j₁ j₂) N' (hsM₁ j₁ j₂) (hsM₂ j₁ j₂) C).comp
          (continuous_snd.sub continuous_fst)))
    · simp only [hKdef]
      have : φ ((t₂ - t₁) / T') = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
        have h2 := (hsupp _ hm).1
        rw [abs_div, abs_of_pos hT0, div_le_iff₀ hT0, abs_sub_comm] at h2
        linarith
      rw [this, ofReal_zero, zero_mul]
  refine hfin.mono (le_of_eq ?_)
  rw [hEv] at hSE
  simp only [hKc, hSE]
  ring
