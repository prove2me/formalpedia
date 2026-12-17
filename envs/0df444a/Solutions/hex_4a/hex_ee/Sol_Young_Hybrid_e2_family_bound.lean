-- Prove2me | solution 1 for Young.Hybrid.e2_family_bound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:31:01.768878+00:00
-- url     : https://prove2.me/submissions/6773fdd3-a57b-4c99-9c20-dd038f1eb29d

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
import Theorems.hex_ae.hex_24.Thm_Young_Hybrid_bilBound_integral_prime
import Theorems.hex_15.hex_23.Thm_Young_Hybrid_bilBound_of_blocks
import Theorems.hex_09.hex_68.Thm_Young_Hybrid_bilBound_sep
import Theorems.hex_11.hex_3f.Thm_Young_Hybrid_bilBound_side
import Theorems.hex_db.hex_e1.Thm_Young_Hybrid_bilBound_smul
import Theorems.hex_8d.hex_d7.Thm_Young_Hybrid_continuous_e2Int
import Theorems.hex_00.hex_41.Thm_Young_Hybrid_continuous_fourier_gfLoc
import Theorems.hex_29.hex_c7.Thm_Young_Hybrid_continuous_lamC
import Theorems.hex_f5.hex_53.Thm_Young_Hybrid_continuous_rhoD
import Theorems.hex_95.hex_2b.Thm_Young_Hybrid_e2Int_sep
import Theorems.hex_25.hex_e5.Thm_Young_Hybrid_integrable_norm_gwM_pow
import Theorems.hex_1b.hex_5e.Thm_Young_Hybrid_lineS_re
import Theorems.hex_af.hex_4c.Thm_Young_Hybrid_norm_e2Int_le
import Theorems.hex_c4.hex_6a.Thm_Young_Hybrid_norm_eD
import Theorems.hex_5e.hex_2c.Thm_Young_Hybrid_norm_lamC_le
import Theorems.hex_5f.hex_38.Thm_Young_Hybrid_norm_natCast_cpow_line_le
import Theorems.hex_4d.hex_73.Thm_Young_Hybrid_norm_prod_one_sub_le
import Theorems.hex_14.hex_f3.Thm_Young_Hybrid_norm_rhoD_le
import Theorems.hex_20.hex_d3.Thm_Young_Hybrid_norm_sideA_le
import Theorems.hex_5e.hex_c4.Thm_Young_Hybrid_norm_zeta_line_le
import Theorems.hex_21.hex_ea.Thm_Young_Hybrid_one_sub_lineS
import Theorems.hex_85.hex_25.Thm_Young_Hybrid_tsum_eD_norm
import Theorems.hex_08.hex_3e.Thm_Young_Hybrid_xc_pos
import Mathlib

/-!
# The shifted-line term of a family of pairs (Theorem 1.5, stage E2)

For a family of pairs `(j₁, j₂)` whose pair characters factor as `\bar Φ₁(j₁) Φ₂(j₂)`, with moduli
`q = a(j₁) b(j₂) q₀` and levels whose primes are those of `a(j₁)`, `b(j₂)` and `M₀`, the
shifted-line term `φ((t₂ - t₁)/T') e2Line` satisfies a bilinear bound through the large-sieve
bounds of the two sides (`e2_family_bound`).
-/

open Complex MeasureTheory Finset
open scoped ComplexConjugate FourierTransform ContDiff

namespace Young.Hybrid





theorem continuous_eulX (G : ℕ) (ε : ℝ) : Continuous fun y ↦ eulX G ε y := by
  unfold eulX
  refine continuous_finsetProd _ fun p hp ↦ continuous_const.sub ?_
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact Continuous.const_cpow (by unfold lineS; fun_prop) (Or.inl hp0)

theorem norm_eulX_le (G : ℕ) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    ‖eulX G ε y‖ ≤ 2 ^ G.primeFactors.card := norm_prod_one_sub_le G hε y












theorem continuous_e2LineG {q M : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M)
    (ξ : DirichletCharacter ℂ q) {N' : ℝ} (hN : 0 < N') {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    {s₁ s₂ : Finset ℕ} (h₁ : s₁ ⊆ M.primeFactors) (h₂ : s₂ ⊆ M.primeFactors) (C : Finset CopPair)
    (G : ℕ) : Continuous fun u ↦ e2LineG q M hqM ξ u N' ε s₁ s₂ C G := by
  obtain ⟨K, hK, hb⟩ := norm_e2Int_le hqM ξ hN hε hε2 h₁ h₂ C
  unfold e2LineG
  have hc : Continuous fun p : ℝ × ℝ ↦ e2Int q M hqM ξ p.2 N' ε s₁ s₂ C p.1 * eulX G ε p.1 :=
    (continuous_e2Int hqM ξ hN hε hε2 h₁ h₂ C).mul
      ((continuous_eulX G ε).comp continuous_fst)
  refine continuous_of_dominated
    (bound := fun y ↦ K * 2 ^ G.primeFactors.card * (‖gwM (lineS ε y)‖ * (1 + |y|) ^ 3))
    (fun u ↦ (Continuous.comp (g := fun p : ℝ × ℝ ↦
      e2Int q M hqM ξ p.2 N' ε s₁ s₂ C p.1 * eulX G ε p.1) hc
      (f := fun y : ℝ ↦ (y, u)) (by fun_prop)).aestronglyMeasurable)
    (fun u ↦ Filter.Eventually.of_forall fun y ↦ ?_)
    ((integrable_norm_gwM_pow ε 3).const_mul _)
    (Filter.Eventually.of_forall fun y ↦
      Continuous.comp (g := fun p : ℝ × ℝ ↦
        e2Int q M hqM ξ p.2 N' ε s₁ s₂ C p.1 * eulX G ε p.1) hc
        (f := fun u : ℝ ↦ (y, u)) (by fun_prop))
  rw [norm_mul]
  have h1 := hb u y
  have h2 := norm_eulX_le G hε y
  calc ‖e2Int q M hqM ξ u N' ε s₁ s₂ C y‖ * ‖eulX G ε y‖
      ≤ (K * (‖gwM (lineS ε y)‖ * (1 + |y|) ^ 3)) * 2 ^ G.primeFactors.card := by
        gcongr
    _ = _ := by ring

/-! ### Side factors -/













theorem norm_zFac_le {ε : ℝ} (hε : 0 < ε) {Cζ : ℝ}
    (hζ : ∀ y : ℝ, ‖riemannZeta (2 * (1 - lineS ε y))‖ ≤ Cζ * (1 + |y|) ^ 2) {N' : ℝ} (hN : 0 < N')
    {q₀ : ℕ} (hq₀ : q₀ ≠ 0) (M₀ k : ℕ) (y : ℝ) :
    ‖zFac N' ε q₀ M₀ k y‖ ≤ 1 / (2 * Real.pi) * ‖gwM (lineS ε y)‖ * N' ^ (1 - ε) *
      (q₀ : ℝ) ^ (2 * ε - 1) * 2 ^ M₀.primeFactors.card * (Cζ * (1 + |y|) ^ 2) := by
  unfold zFac
  have hπ : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have h1 : ‖(N' : ℂ) ^ lineS ε y‖ = N' ^ (1 - ε) := by
    rw [norm_cpow_eq_rpow_re_of_pos hN, lineS_re]
  have h2 : ‖(q₀ : ℂ) ^ (1 - 2 * lineS ε y)‖ = (q₀ : ℝ) ^ (2 * ε - 1) := by
    rw [show ((q₀ : ℂ)) = ((q₀ : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hq₀)]
    congr 1; simp [lineS]; ring
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hπ, h1, h2, norm_pow, norm_neg,
    norm_one, one_pow, mul_one]
  have := norm_prod_one_sub_le M₀ hε y
  have := hζ y
  gcongr



end Young.Hybrid



open Complex MeasureTheory Finset
open scoped ComplexConjugate FourierTransform ContDiff
open Young
open Young.Hybrid

/-- **The shifted-line term of a family of pairs.** -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {ι₁ ι₂ : Type} (J₁ : Finset ι₁) (J₂ : Finset ι₂) (q M : ι₁ → ι₂ → ℕ)
      [∀ j₁ j₂, NeZero (q j₁ j₂)] [∀ j₁ j₂, NeZero (M j₁ j₂)]
      (hqM : ∀ j₁ j₂, q j₁ j₂ ∣ M j₁ j₂) (ξ : ∀ j₁ j₂, DirichletCharacter ℂ (q j₁ j₂))
      (Φ₁ : ι₁ → ℕ → ℂ) (Φ₂ : ι₂ → ℕ → ℂ), (∀ j n, ‖Φ₁ j n‖ ≤ 1) → (∀ j n, ‖Φ₂ j n‖ ≤ 1) →
      (∀ j₁ j₂ (n : ℕ), ξ j₁ j₂ n = conj (Φ₁ j₁ n) * Φ₂ j₂ n) →
      ∀ (L₀ : ℕ), (∀ j₁ j₂, EulerSupp (M j₁ j₂) L₀ (ξ j₁ j₂)) →
      ∀ (a : ι₁ → ℕ) (b : ι₂ → ℕ) (q₀ M₀ : ℕ), q₀ ≠ 0 →
      (∀ j₁ j₂, q j₁ j₂ = a j₁ * b j₂ * q₀) →
      (∀ j₁ j₂, (M j₁ j₂).primeFactors =
        (a j₁).primeFactors ∪ ((b j₂).primeFactors ∪ M₀.primeFactors)) →
      (∀ j₁, Disjoint (a j₁).primeFactors M₀.primeFactors) →
      (∀ j₂, Disjoint (b j₂).primeFactors M₀.primeFactors) →
      ∀ {Ra Rb : ℝ}, 0 ≤ Ra → 0 ≤ Rb →
      (∀ j, a j ≠ 0 ∧ (a j : ℝ) ^ (2 * ε - 1) * 2 ^ (a j).primeFactors.card ≤ Ra) →
      (∀ j, b j ≠ 0 ∧ (b j : ℝ) ^ (2 * ε - 1) * 2 ^ (b j).primeFactors.card ≤ Rb) →
      ∀ {s₁ s₂ : Finset ℕ}, s₁ ⊆ L₀.primeFactors → s₂ ⊆ L₀.primeFactors →
      ∀ {N' T' Mφ : ℝ} {φ : ℝ → ℝ}, 0 < N' → 1 ≤ T' → ContDiff ℝ ∞ φ →
      (∀ x, |φ x| ≤ Mφ ∧ |deriv φ x| ≤ Mφ ∧ |deriv (deriv φ) x| ≤ Mφ) →
      (∀ x ∈ tsupport φ, |x| ≤ 2 ∧ T' ≤ 2 * (1 + T' * |x|)) →
      ∀ (C : Finset CopPair) {D₁ D₂ : ℝ},
      (∀ m : ℤ, SideSieve J₁ (blk T' m) (fun j t c ↦ lamC (Φ₁ j) t c)
        (C.filter fun c ↦ Nat.Coprime (xc c) L₀) D₁) →
      (∀ m : ℤ, SideSieve J₂ (blk T' m) (fun j t c ↦ lamC (Φ₂ j) t c)
        (C.filter fun c ↦ Nat.Coprime (xc c) L₀) D₂) →
      ∀ S₁ S₂ : Set ℝ, BilBound J₁ J₂ S₁ S₂
        (fun j₁ t₁ j₂ t₂ ↦ (φ ((t₂ - t₁) / T') : ℂ) *
          e2LineG (q j₁ j₂) (M j₁ j₂) (hqM j₁ j₂) (ξ j₁ j₂) (t₂ - t₁) N' ε s₁ s₂ C
            (Nat.gcd (a j₁) (b j₂)))
        (K₀ * Mφ * N' ^ (1 - ε) * (q₀ : ℝ) ^ (2 * ε - 1) * 2 ^ M₀.primeFactors.card * Ra * Rb *
          T' ^ (2 * ε - 1) * (∏ p ∈ L₀.primeFactors, (1 - (p : ℝ) ^ (-ε))⁻¹) ^ 2 *
          Real.sqrt D₁ * Real.sqrt D₂) := by
  obtain ⟨CA, hCA, hA⟩ := archSep hε hε2.le
  obtain ⟨Cζ, hCζ, hζ⟩ := norm_zeta_line_le hε hε2
  set Ig := ∫ y, ‖gwM (lineS ε y)‖ * (1 + |y|) ^ 7 with hIg
  have hIg0 : 0 ≤ Ig := integral_nonneg fun _ ↦ by positivity
  refine ⟨9 * (1 / (2 * Real.pi) * Cζ * CA * Ig), by positivity, ?_⟩
  intro ι₁ ι₂ J₁ J₂ q M _ _ hqM ξ Φ₁ Φ₂ hΦ₁ hΦ₂ hξ L₀ hE a b q₀ M₀ hq₀ hq hMpf hd₁ hd₂ Ra Rb
    hRa0 hRb0 hRa hRb s₁ s₂ h₁ h₂ N' T' Mφ φ hN hT hφ hM hsupp C D₁ D₂ hD₁ hD₂ S₁ S₂
  have hT0 : 0 < T' := by linarith
  have hMφ : 0 ≤ Mφ := (abs_nonneg _).trans (hM 0).1
  set P := C.filter fun c ↦ Nat.Coprime (xc c) L₀ with hP
  obtain ⟨hES, hEv⟩ := tsum_eD_norm L₀ hε
  set SE := ∑' d : Nat.factoredNumbers L₀.primeFactors × Nat.factoredNumbers L₀.primeFactors,
      ((d.1 : ℕ) : ℝ) ^ (-ε) * ((d.2 : ℕ) : ℝ) ^ (-ε) with hSE
  have hSE0 : 0 ≤ SE := tsum_nonneg fun _ ↦ by positivity
  set Kc := 1 / (2 * Real.pi) * Cζ * CA * Mφ * N' ^ (1 - ε) * (q₀ : ℝ) ^ (2 * ε - 1) *
    2 ^ M₀.primeFactors.card * Ra * Rb * T' ^ (2 * ε - 1) * SE * (Real.sqrt D₁ * Real.sqrt D₂)
    with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  -- the kernel and its `y`-integrand
  set K : ι₁ → ℝ → ι₂ → ℝ → ℂ := fun j₁ t₁ j₂ t₂ ↦ (φ ((t₂ - t₁) / T') : ℂ) *
    e2LineG (q j₁ j₂) (M j₁ j₂) (hqM j₁ j₂) (ξ j₁ j₂) (t₂ - t₁) N' ε s₁ s₂ C
      (Nat.gcd (a j₁) (b j₂)) with hKdef
  set Ky : ℝ → ι₁ → ℝ → ι₂ → ℝ → ℂ := fun y j₁ t₁ j₂ t₂ ↦ (φ ((t₂ - t₁) / T') : ℂ) *
    (e2Int (q j₁ j₂) (M j₁ j₂) (hqM j₁ j₂) (ξ j₁ j₂) (t₂ - t₁) N' ε s₁ s₂ C y *
      eulX (Nat.gcd (a j₁) (b j₂)) ε y) with hKydef
  have hsM₁ : ∀ j₁ j₂, s₁ ⊆ (M j₁ j₂).primeFactors := fun j₁ j₂ ↦ h₁.trans (hE j₁ j₂).sub
  have hsM₂ : ∀ j₁ j₂, s₂ ⊆ (M j₁ j₂).primeFactors := fun j₁ j₂ ↦ h₂.trans (hE j₁ j₂).sub
  have hφc : Continuous fun t : ℝ ↦ (φ (t / T') : ℂ) :=
    continuous_ofReal.comp (hφ.continuous.comp (continuous_id.div_const T'))
  -- per-`y` bound
  have hy : ∀ m₁ m₂ : ℤ, ∀ y : ℝ, BilBound J₁ J₂ (blk T' m₁) (blk T' m₂) (Ky y)
      (Kc * (‖gwM (lineS ε y)‖ * (1 + |y|) ^ 7)) := by
    intro m₁ m₂ y
    obtain ⟨hFi, hinv, hFb⟩ := hA φ Mφ T' ε (-y) hφ hM hsupp hT le_rfl hε2.le
    set F := 𝓕 (gfLoc ((ε : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) φ T') with hF
    have hFc : Continuous F := continuous_fourier_gfLoc (by simp; exact hε)
      (by simp; linarith) hφ (fun x hx ↦ (hsupp x hx).1) hT0
    have hsep := bilBound_sep (J₁ := J₁) (J₂ := J₂) (S₁ := blk T' m₁) (S₂ := blk T' m₂) F hFi hFc
      (eD (lineS ε y)) hES (fun d ↦ (norm_eD y d).le)
      (fun d j t ↦ rhoD (Φ₁ j) (primeProd s₁) (primeProd s₂) d t)
      (fun d j t ↦ rhoD (Φ₂ j) (primeProd s₁) (primeProd s₂) d t)
      (fun d j ↦ continuous_rhoD _ _ _ d) (fun d j ↦ continuous_rhoD _ _ _ d)
      (fun d j t ↦ norm_rhoD_le (hΦ₁ j) _ _ d t) (fun d j t ↦ norm_rhoD_le (hΦ₂ j) _ _ d t)
      P (fun c ↦ ((xc c : ℕ) : ℂ) ^ (-(1 - lineS ε y))) zero_le_one
      (fun c _ ↦ norm_natCast_cpow_line_le (xc_pos c) hε y)
      (fun j c ↦ continuous_lamC (Φ₁ j) c) (fun j c ↦ continuous_lamC (Φ₂ j) c)
      (fun j t c ↦ norm_lamC_le (hΦ₁ j) t c) (fun j t c ↦ norm_lamC_le (hΦ₂ j) t c)
      (hD₁ m₁) (hD₂ m₂)
    have hB0 : 0 ≤ (∫ v, ‖F v‖) * SE * (1 * Real.sqrt D₁ * Real.sqrt D₂) := by
      have : 0 ≤ ∫ v, ‖F v‖ := integral_nonneg fun _ ↦ norm_nonneg _
      positivity
    have hside := bilBound_side hsep hB0
      (ρ₁ := fun j _ ↦ conj (sideA (a j) ε y)) (ρ₂ := fun j _ ↦ sideA (b j) ε y)
      (fun _ ↦ continuous_const) (fun _ ↦ continuous_const) hRa0 hRb0
      (fun j _ ↦ by rw [Complex.norm_conj]; exact (norm_sideA_le (hRa j).1 hε y).trans (hRa j).2)
      (fun j _ ↦ (norm_sideA_le (hRb j).1 hε y).trans (hRb j).2)
      (T₁ := blk T' m₁) (T₂ := blk T' m₂) (fun _ _ h h' ↦ absurd h' h) (fun _ _ h h' ↦ absurd h' h)
    have hz := bilBound_smul (zFac N' ε q₀ M₀ (s₁.card + s₂.card) y) hside
    refine (hz.congr fun j₁ t₁ j₂ t₂ ↦ ?_).mono ?_
    · simp only [hKydef]
      rw [e2Int_sep (hqM j₁ j₂) (hξ j₁ j₂) (hE j₁ j₂) h₁ h₂ N' hε hε2 (hq j₁ j₂) (hMpf j₁ j₂)
        (hRa j₁).1 (hRb j₂).1 (hd₁ j₁) (hd₂ j₂) C t₁ t₂ y, ← hP, ← hinv (t₂ - t₁), Complex.conj_conj]
      unfold gfLoc
      rw [one_sub_lineS]
      rw [tsum_mul_right]
      ring
    · have hz' := norm_zFac_le hε hζ hN hq₀ M₀ (s₁.card + s₂.card) y
      have hFb' : ∫ v, ‖F v‖ ≤ CA * Mφ * (1 + |y|) ^ 5 * T' ^ (2 * ε - 1) := by
        simpa only [abs_neg] using hFb
      have hy0 : 0 ≤ |y| := abs_nonneg y
      have hg0 : 0 ≤ ‖gwM (lineS ε y)‖ := norm_nonneg _
      have hS0 : 0 ≤ Real.sqrt D₁ * Real.sqrt D₂ := by positivity
      calc ‖zFac N' ε q₀ M₀ (s₁.card + s₂.card) y‖ *
            (Ra * Rb * ((∫ v, ‖F v‖) * SE * (1 * Real.sqrt D₁ * Real.sqrt D₂)))
          ≤ (1 / (2 * Real.pi) * ‖gwM (lineS ε y)‖ * N' ^ (1 - ε) * (q₀ : ℝ) ^ (2 * ε - 1) *
              2 ^ M₀.primeFactors.card * (Cζ * (1 + |y|) ^ 2)) *
            (Ra * Rb * ((CA * Mφ * (1 + |y|) ^ 5 * T' ^ (2 * ε - 1)) * SE *
              (1 * Real.sqrt D₁ * Real.sqrt D₂))) := by
            gcongr
        _ = Kc * (‖gwM (lineS ε y)‖ * (1 + |y|) ^ 7) := by simp only [hKc]; ring
  -- the blocks
  have hfin : BilBound J₁ J₂ S₁ S₂ K (9 * (Kc * Ig)) := by
    refine bilBound_of_blocks (fun j₁ j₂ ↦ ?_) hT0 (fun j₁ t₁ j₂ t₂ ht ↦ ?_) (by positivity)
      (fun m₁ m₂ _ ↦ ?_) S₁ S₂
    · exact (hφc.comp (continuous_snd.sub continuous_fst)).mul
        ((continuous_e2LineG (hqM j₁ j₂) (ξ j₁ j₂) hN hε hε2 (hsM₁ j₁ j₂) (hsM₂ j₁ j₂) C
          _).comp (continuous_snd.sub continuous_fst))
    · simp only [hKdef]
      have : φ ((t₂ - t₁) / T') = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
        have h2 := (hsupp _ hm).1
        rw [abs_div, abs_of_pos hT0, div_le_iff₀ hT0, abs_sub_comm] at h2
        linarith
      rw [this, ofReal_zero, zero_mul]
    · -- the `y`-integral
      have hK := fun j₁ j₂ ↦ norm_e2Int_le (hqM j₁ j₂) (ξ j₁ j₂) hN hε hε2 (hsM₁ j₁ j₂)
        (hsM₂ j₁ j₂) C
      choose Kj₀ hKj0₀ hKj₀ using hK
      set Kj := fun j₁ j₂ ↦ Kj₀ j₁ j₂ * 2 ^ (Nat.gcd (a j₁) (b j₂)).primeFactors.card with hKjd
      have hKj0 : ∀ j₁ j₂, 0 ≤ Kj j₁ j₂ := fun j₁ j₂ ↦ by
        have := hKj0₀ j₁ j₂; simp only [hKjd]; positivity
      have hKj : ∀ j₁ j₂ u y, ‖e2Int (q j₁ j₂) (M j₁ j₂) (hqM j₁ j₂) (ξ j₁ j₂) u N' ε s₁ s₂ C y *
          eulX (Nat.gcd (a j₁) (b j₂)) ε y‖ ≤ Kj j₁ j₂ * (‖gwM (lineS ε y)‖ * (1 + |y|) ^ 3) := by
        intro j₁ j₂ u y
        rw [norm_mul]
        have h1 := hKj₀ j₁ j₂ u y
        have h2 := norm_eulX_le (Nat.gcd (a j₁) (b j₂)) hε y
        have := hKj0₀ j₁ j₂
        calc _ ≤ (Kj₀ j₁ j₂ * (‖gwM (lineS ε y)‖ * (1 + |y|) ^ 3)) *
              2 ^ (Nat.gcd (a j₁) (b j₂)).primeFactors.card := by gcongr
          _ = _ := by simp only [hKjd]; ring
      set KJ := ∑ j₁ ∈ J₁, ∑ j₂ ∈ J₂, Kj j₁ j₂
      have hint := bilBound_integral_prime (J₁ := J₁) (J₂ := J₂) (S₁ := blk T' m₁) (S₂ := blk T' m₂)
        Ky (K := K) (fun j₁ _ t₁ j₂ _ t₂ ↦ by
          simp only [hKdef, hKydef]
          unfold e2LineG
          rw [integral_const_mul])
        (fun j₁ _ j₂ _ ↦ (hφc.comp ((continuous_snd.comp continuous_snd).sub
          (continuous_fst.comp continuous_snd))).mul
          (Continuous.comp (g := fun p : ℝ × ℝ ↦
            e2Int (q j₁ j₂) (M j₁ j₂) (hqM j₁ j₂) (ξ j₁ j₂) p.2 N' ε s₁ s₂ C p.1 *
              eulX (Nat.gcd (a j₁) (b j₂)) ε p.1)
            ((continuous_e2Int (hqM j₁ j₂) (ξ j₁ j₂) hN hε hε2 (hsM₁ j₁ j₂) (hsM₂ j₁ j₂) C).mul
              ((continuous_eulX _ ε).comp continuous_fst))
            (f := fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.2 - p.2.1)) (by fun_prop)))
        (G := fun y ↦ Mφ * KJ * (‖gwM (lineS ε y)‖ * (1 + |y|) ^ 3))
        ((integrable_norm_gwM_pow ε 3).const_mul _)
        (fun y j₁ hj₁ t₁ j₂ hj₂ t₂ ↦ by
          simp only [hKydef]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hKjJ : Kj j₁ j₂ ≤ KJ :=
            (single_le_sum (f := fun j₂ ↦ Kj j₁ j₂) (fun j _ ↦ hKj0 j₁ j) hj₂).trans
              (single_le_sum (f := fun j₁ ↦ ∑ j₂ ∈ J₂, Kj j₁ j₂)
                (fun j _ ↦ sum_nonneg fun j' _ ↦ hKj0 j j') hj₁)
          have := hKj j₁ j₂ (t₂ - t₁) y
          have := (hM ((t₂ - t₁) / T')).1
          calc |φ ((t₂ - t₁) / T')| * ‖e2Int (q j₁ j₂) (M j₁ j₂) (hqM j₁ j₂) (ξ j₁ j₂) (t₂ - t₁)
                N' ε s₁ s₂ C y * eulX (Nat.gcd (a j₁) (b j₂)) ε y‖ ≤ Mφ * (Kj j₁ j₂ * (‖gwM (lineS ε y)‖ * (1 + |y|) ^ 3)) := by
                gcongr
            _ ≤ Mφ * (KJ * (‖gwM (lineS ε y)‖ * (1 + |y|) ^ 3)) := by gcongr
            _ = _ := by ring)
        (B := fun y ↦ Kc * (‖gwM (lineS ε y)‖ * (1 + |y|) ^ 7))
        ((integrable_norm_gwM_pow ε 7).const_mul _) (hy m₁ m₂)
      refine hint.mono (le_of_eq ?_)
      rw [integral_const_mul]
  refine hfin.mono (le_of_eq ?_)
  rw [hEv] at hSE
  simp only [hKc, hSE]
  ring
