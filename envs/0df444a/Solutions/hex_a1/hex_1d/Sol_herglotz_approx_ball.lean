-- Prove2me | solution 1 for herglotz_approx_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:13:26.668144+00:00
-- url     : https://prove2.me/submissions/5a8fea6c-39eb-4c0d-9c4e-6996715b4485

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_b6.hex_d7.Thm_isHelmholtzOn_herglotzWave
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_37.hex_be.Thm_IsHelmholtzOn_continuousOn_fderiv
public import Theorems.hex_07.hex_21.Thm_IsHelmholtzOn_continuousOn_fderiv_fderiv
public import Theorems.hex_0e.hex_69.Thm_angCoeff_hasDerivAt
public import Theorems.hex_f5.hex_81.Thm_continuous_fbWave
public import Theorems.hex_e1.hex_1d.Thm_angCoeff_fbWave
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_18.hex_d6.Thm_angCoeff_eq_smul_fbWave
public import Theorems.hex_3b.hex_8b.Thm_tendsto_int_tail
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_d6.hex_2c.Thm_norm_clm_le_two
public import Theorems.hex_10.hex_46.Thm_herglotzWave_finset_sum
public import Theorems.hex_ed.hex_65.Thm_angCoeff_finset_sum
public import Theorems.hex_c2.hex_41.Thm_angCoeff_sub
public import Theorems.hex_cc.hex_9a.Thm_angCoeffT_eq
public import Theorems.hex_d5.hex_f2.Thm_norm_le_tsum_of_cf
public import Theorems.hex_29.hex_c2.Thm_value_tail
public import Theorems.hex_ad.hex_5a.Thm_deriv_tail

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution (hk : k ≠ 0) (hψ : IsHelmholtzOn k ψ (ball 0 R)) {R' : ℝ}
    (hR' : R' < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : CircFun, ∀ z ∈ closedBall (0 : ℂ) R',
      ‖herglotzWave k a z - ψ z‖ < ε ∧ ‖fderiv ℝ (herglotzWave k a) z - fderiv ℝ ψ z‖ < ε := by
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨0, fun z hz => absurd ((norm_nonneg z).trans (mem_closedBall_zero_iff.1 hz)) ?_⟩
    linarith
  set R2 := max R' (R / 2) with hR2def
  have hR2 : R2 < R := max_lt hR' (by linarith)
  have hR2pos : 0 < R2 := lt_max_of_lt_right (by linarith)
  have hsub : closedBall (0 : ℂ) R2 ⊆ ball 0 R := closedBall_subset_ball hR2
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : ℂ) R2).exists_bound_of_continuousOn
    (hψ.continuousOn_fderiv.mono hsub)
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : ℂ) R2).exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ ψ)) (hψ.continuousOn_fderiv_fderiv.mono hsub)
  set M := max M1 M2 with hMdef
  have hM : ∀ z ∈ closedBall (0 : ℂ) R2,
      ‖fderiv ℝ ψ z‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ ψ) z‖ ≤ M := fun z hz =>
    ⟨(hM1 z hz).trans (le_max_left _ _), (hM2 z hz).trans (le_max_right _ _)⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp [hR2pos.le])).1
  set B := (R2 + 1) * M with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hRM : R2 * M ≤ B := by rw [hBdef]; nlinarith
  set t := ε / (8 * (B ^ 2 + 1)) with htdef
  have ht : 0 < t := by positivity
  have htB : t * B ^ 2 / 2 ≤ ε / 16 := by
    rw [htdef, div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg B]
  have htRM : t * (R2 * M) ^ 2 / 2 ≤ ε / 16 := by
    refine le_trans ?_ htB
    have : (R2 * M) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) hRM 2
    have := mul_le_mul_of_nonneg_left this ht.le
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ,
      (∑' m : ℤ, if N < m.natAbs then 1 / (m : ℝ) ^ 2 else 0) / (2 * t) < ε / 16 := by
    have hδ : 0 < ε / 16 * (2 * t) := by positivity
    obtain ⟨N, hN⟩ := ((tendsto_order.1 tendsto_int_tail).2 _ hδ).exists
    exact ⟨N, (div_lt_iff₀ (by positivity)).2 hN⟩
  choose c hc using fun n => angCoeff_eq_smul_fbWave hk hψ n hR
  set s := Finset.Icc (-(N : ℤ)) N with hs
  refine ⟨∑ n ∈ s, c n • fourier n, ?_⟩
  set S := herglotzWave k (∑ n ∈ s, c n • fourier n) with hSdef
  have hSfun : S = fun z => ∑ n ∈ s, c n * fbWave k n z :=
    funext fun z => herglotzWave_finset_sum k s c (fun n => fourier n) z
  have hSH : IsHelmholtzOn k S (ball 0 R) := isHelmholtzOn_herglotzWave _ _ _
  set g : ℂ → ℂ := fun z => ψ z - S z with hgdef
  have hg : IsHelmholtzOn k g (ball 0 R) := IsHelmholtzOn.sub isOpen_ball hψ hSH
  have hmem : ∀ m : ℤ, m ∈ s ↔ ¬ N < m.natAbs := by
    intro m; simp only [hs, Finset.mem_Icc]; omega
  -- the coefficients of `g = ψ - S` on circles
  have hcoef0 : ∀ ρ ∈ Ioo 0 R, ∀ m : ℤ,
      angCoeff g m ρ = if N < m.natAbs then angCoeff ψ m ρ else 0 := by
    intro ρ hρ m
    have habs : |ρ| < R := by rw [abs_of_pos hρ.1]; exact hρ.2
    rw [hgdef, angCoeff_sub hψ.continuousOn hSH.continuousOn m habs, hSfun,
      angCoeff_finset_sum s c (fun n => fbWave k n)
        (fun n _ => (continuous_fbWave k n).continuousOn) m habs]
    simp_rw [angCoeff_fbWave, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases hm : N < m.natAbs
    · have : m ∉ s := fun h => (hmem m).1 h hm
      simp [hm, this]
    · have : m ∈ s := (hmem m).2 hm
      simp [hm, this, hc m ρ hρ]
  have hcoef1 : ∀ ρ ∈ Ioo 0 R, ∀ m : ℤ,
      angCoeffD g m ρ = if N < m.natAbs then angCoeffD ψ m ρ else 0 := by
    intro ρ hρ m
    have h1 := angCoeff_hasDerivAt hg m hρ
    have h2 : HasDerivAt (fun σ => if N < m.natAbs then angCoeff ψ m σ else 0)
        (if N < m.natAbs then angCoeffD ψ m ρ else 0) ρ := by
      split_ifs
      · exact angCoeff_hasDerivAt hψ m hρ
      · exact hasDerivAt_const _ _
    have hev : angCoeff g m =ᶠ[𝓝 ρ] fun σ => if N < m.natAbs then angCoeff ψ m σ else 0 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hρ) fun σ hσ => hcoef0 σ hσ m
    exact h1.unique (h2.congr_of_eventuallyEq hev)
  have hcoefT : ∀ ρ ∈ Ioo 0 R, ∀ m : ℤ,
      angCoeffT g m ρ = if N < m.natAbs then angCoeffT ψ m ρ else 0 := by
    intro ρ hρ m
    rw [angCoeffT_eq hg hρ, angCoeffT_eq hψ hρ, hcoef0 ρ hρ m]
    split_ifs <;> simp
  -- pointwise bounds away from the origin
  have hbound : ∀ z ∈ closedBall (0 : ℂ) R2, z ≠ 0 →
      ‖g z‖ ≤ ε / 8 ∧ ‖fderiv ℝ g z‖ ≤ ε / 4 := by
    intro z hz hz0
    set ρ := ‖z‖ with hρdef
    set θ := arg z with hθdef
    have hρ : ρ ∈ Ioc 0 R2 := ⟨norm_pos_iff.2 hz0, mem_closedBall_zero_iff.1 hz⟩
    have hρR : ρ ∈ Ioo 0 R := ⟨hρ.1, hρ.2.trans_lt hR2⟩
    have habs : |ρ| < R := by rw [abs_of_pos hρ.1]; exact hρR.2
    have hzρ : z = ρ * cexp (θ * I) := (Complex.norm_mul_exp_arg_mul_I z).symm
    have hmapsto : ∀ e ∈ sphere (0 : ℂ) 1, (ρ : ℂ) * e ∈ ball (0 : ℂ) R := fun e he => by
      have : ‖e‖ = 1 := by simpa using he
      simpa [norm_mul, this, abs_of_pos hρ.1] using habs
    have hcm : ContinuousOn (fun e : ℂ => (ρ : ℂ) * e) (sphere 0 1) := by fun_prop
    -- value
    have hv := value_tail hψ hR2 (fun z hz => (hM z hz).1) hρ N ht
    have hval : ‖g z‖ ≤ ∑' m : ℤ, if N < m.natAbs then ‖angCoeff ψ m ρ‖ else 0 := by
      rw [hzρ]
      exact norm_le_tsum_of_cf (Φ := fun e => g (ρ * e)) (hg.continuousOn.comp hcm hmapsto)
        hv.1 (fun m => hcoef0 ρ hρR m) θ
    -- radial derivative
    have hr := deriv_tail hψ hR2 hM hρ 1 (by simp) N ht
    simp only [mul_one] at hr
    have hrad : ‖fderiv ℝ g z (cexp (θ * I))‖ ≤ ∑' m : ℤ, if N < m.natAbs then
        ‖cf (fun θ : ℝ => fderiv ℝ ψ (ρ * cexp (θ * I)) (cexp (θ * I))) m‖ else 0 := by
      rw [hzρ]
      exact norm_le_tsum_of_cf (Φ := fun e => fderiv ℝ g (ρ * e) e)
        ((hg.continuousOn_fderiv.comp hcm hmapsto).clm_apply continuousOn_id)
        hr.1 (fun m => hcoef1 ρ hρR m) θ
    -- tangential derivative
    have hT := deriv_tail hψ hR2 hM hρ I (by simp) N ht
    have htan : ‖fderiv ℝ g z (cexp (θ * I) * I)‖ ≤ ∑' m : ℤ, if N < m.natAbs then
        ‖cf (fun θ : ℝ => fderiv ℝ ψ (ρ * cexp (θ * I)) (cexp (θ * I) * I)) m‖ else 0 := by
      rw [hzρ]
      exact norm_le_tsum_of_cf (Φ := fun e => fderiv ℝ g (ρ * e) (e * I))
        ((hg.continuousOn_fderiv.comp hcm hmapsto).clm_apply (by fun_prop))
        hT.1 (fun m => hcoefT ρ hρR m) θ
    refine ⟨?_, ?_⟩
    · linarith [hv.2]
    · have hnorm := norm_clm_le_two (fderiv ℝ g z) (Complex.norm_exp_ofReal_mul_I θ)
      linarith [hr.2, hT.2]
  -- conclusion
  have hgS : ∀ z ∈ ball (0 : ℂ) R, ‖S z - ψ z‖ = ‖g z‖ ∧
      ‖fderiv ℝ S z - fderiv ℝ ψ z‖ = ‖fderiv ℝ g z‖ := by
    intro z hz
    refine ⟨norm_sub_rev _ _, ?_⟩
    have hd1 : DifferentiableAt ℝ ψ z := (hψ.hasFDerivAt hz).differentiableAt
    have hd2 : DifferentiableAt ℝ S z := (hSH.hasFDerivAt hz).differentiableAt
    rw [hgdef, fderiv_fun_sub hd1 hd2, norm_sub_rev]
  have hcont1 : ContinuousAt (fun z => ‖g z‖) 0 :=
    (hg.continuousOn.continuousAt (isOpen_ball.mem_nhds (by simpa using hR))).norm
  have hcont2 : ContinuousAt (fun z => ‖fderiv ℝ g z‖) 0 :=
    (hg.continuousOn_fderiv.continuousAt (isOpen_ball.mem_nhds (by simpa using hR))).norm
  have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ closedBall (0 : ℂ) R2 ∧ z ≠ 0 := by
    filter_upwards [inter_mem_nhdsWithin ({0}ᶜ : Set ℂ) (closedBall_mem_nhds (0 : ℂ) hR2pos)]
      with z hz
    exact ⟨hz.2, hz.1⟩
  have hbound' : ∀ z ∈ closedBall (0 : ℂ) R2, ‖g z‖ ≤ ε / 8 ∧ ‖fderiv ℝ g z‖ ≤ ε / 4 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      refine ⟨le_of_tendsto
          (hcont1.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))) ?_,
        le_of_tendsto
          (hcont2.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))) ?_⟩
      · filter_upwards [hev] with w hw using (hbound w hw.1 hw.2).1
      · filter_upwards [hev] with w hw using (hbound w hw.1 hw.2).2
    · exact hbound z hz hz0
  intro z hz
  have hz2 : z ∈ closedBall (0 : ℂ) R2 :=
    closedBall_subset_closedBall (le_max_left _ _) hz
  obtain ⟨e1, e2⟩ := hgS z (hsub hz2)
  obtain ⟨b1, b2⟩ := hbound' z hz2
  exact ⟨by rw [e1]; linarith, by rw [e2]; linarith⟩
