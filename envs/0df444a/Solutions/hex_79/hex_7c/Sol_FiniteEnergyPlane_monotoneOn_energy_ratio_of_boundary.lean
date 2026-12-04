-- Prove2me | solution 1 for FiniteEnergyPlane.monotoneOn_energy_ratio_of_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T15:30:41.420571+00:00
-- url     : https://prove2.me/submissions/bcafe887-8231-4882-920b-c3c0672fd566

import Mathlib
import Theorems.hex_68.hex_dc.Thm_FiniteEnergyPlane_bracket_le_of_norm_sub_le
import Theorems.hex_c1.hex_64.Thm_FiniteEnergyPlane_setIntegral_mul_bilin_fderiv_eq_of_sphere
import Theorems.hex_84.hex_c1.Thm_FiniteEnergyPlane_monotoneOn_exp_mul_div_sq



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal

set_option maxHeartbeats 4000000 in
theorem monotoneOn_energy_ratio_of_boundary_aux {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    (J₀ : F →L[ℝ] F) (hJ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ F) {b : ℝ} (hb1 : 1 ≤ b)
    (hJb : ‖J₀‖ ≤ b) (L : Submodule ℝ F) (hJL : ∀ a ∈ L, ∀ a' ∈ L, inner ℝ (J₀ a) a' = 0)
    {Λ S : ℝ} (hΛ : 0 ≤ Λ) (hS : 0 < S)
    (hΛS : Λ * S ≤ 1 / (4 * (1 + b ^ 2) ^ 2 * b)) (q : F) (hq : q ∈ L) {U : Set ℂ} {u : ℂ → F}
    (A : ℂ → F →L[ℝ] F) (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u (U ∩ closedBall 0 1))
    (hhol : ∀ z ∈ U ∩ ball 0 1, ‖u z - q‖ < S →
      fderiv ℝ u z Complex.I = A z (fderiv ℝ u z 1) ∧ ‖A z - J₀‖ ≤ Λ * ‖u z - q‖)
    (hbd : ∀ z ∈ U ∩ sphere (0 : ℂ) 1, u z ∈ L ∧
      fderivWithin ℝ u (U ∩ closedBall 0 1) z (Complex.I * z) ∈ L)
    (hprop : ∀ ρ, ρ < S → IsCompact {z | z ∈ U ∩ closedBall 0 1 ∧ ‖u z - q‖ ≤ ρ})
    {φ : ℝ → ℝ} (hφc : ContDiff ℝ 1 φ) (hφ0 : ∀ t, 3 / 4 ≤ t → φ t = 0)
    (hφb : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1) (hφd : ∀ t, deriv φ t ≤ 0)
    (hφd0 : ∀ t, 3 / 4 < t → deriv φ t = 0) {Mφ : ℝ} (hMφ : ∀ t, |deriv φ t| ≤ Mφ) :
    (∀ s ∈ Ioo 0 S, IntegrableOn (fun z => (U ∩ closedBall 0 1).indicator (fun z => φ ((s ^ 2)⁻¹ *
          (inner ℝ (u z - q) (u z - q) + inner ℝ (J₀ (u z - q)) (J₀ (u z - q))))) z *
          (inner ℝ (J₀ (fderiv ℝ u z 1)) (fderiv ℝ u z Complex.I) +
          inner ℝ (J₀ (J₀ (fderiv ℝ u z 1))) (J₀ (fderiv ℝ u z Complex.I)))) (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (U ∩ closedBall 0 1).indicator (fun z => φ ((s ^ 2)⁻¹ *
          (inner ℝ (u z - q) (u z - q) + inner ℝ (J₀ (u z - q)) (J₀ (u z - q))))) z *
          (inner ℝ (J₀ (fderiv ℝ u z 1)) (fderiv ℝ u z Complex.I) +
          inner ℝ (J₀ (J₀ (fderiv ℝ u z 1))) (J₀ (fderiv ℝ u z Complex.I)))) ∧
    MonotoneOn (fun s => Real.exp (2 * (((1 + b ^ 2) * b + 2 * (1 + b ^ 2) ^ 2 * b) * Λ) * s) *
      (∫ z in ball (0 : ℂ) 1, (U ∩ closedBall 0 1).indicator (fun z => φ ((s ^ 2)⁻¹ *
          (inner ℝ (u z - q) (u z - q) + inner ℝ (J₀ (u z - q)) (J₀ (u z - q))))) z *
          (inner ℝ (J₀ (fderiv ℝ u z 1)) (fderiv ℝ u z Complex.I) +
          inner ℝ (J₀ (J₀ (fderiv ℝ u z 1))) (J₀ (fderiv ℝ u z Complex.I)))) / s ^ 2) (Ioo 0 S) := by
  have hb0 : 0 < b := by linarith
  set γ := 1 + b ^ 2 with hγ
  have hγ1 : 1 ≤ γ := by nlinarith
  have hγ0 : 0 < γ := by linarith
  have hJJ : ∀ v, J₀ (J₀ v) = -v := fun v => by
    simpa using congrArg (fun T : F →L[ℝ] F => T v) hJ
  have hJn : ∀ v, ‖J₀ v‖ ≤ b * ‖v‖ := fun v =>
    (J₀.le_opNorm v).trans (mul_le_mul_of_nonneg_right hJb (norm_nonneg _))
  have hMφ0 : 0 ≤ Mφ := (abs_nonneg _).trans (hMφ 0)
  have hφdc : Continuous (deriv φ) := hφc.continuous_deriv le_rfl
  have hφdiff : Differentiable ℝ φ := hφc.differentiable one_ne_zero
  let gB : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ + (innerSL ℝ).bilinearComp J₀ J₀
  have hg : ∀ v v', gB v v' = inner ℝ v v' + inner ℝ (J₀ v) (J₀ v') := fun v v' => rfl
  let σ : F →L[ℝ] F →L[ℝ] ℝ := gB.comp J₀
  have hσ : ∀ v v', σ v v' = gB (J₀ v) v' := fun v v' => rfl
  have hgsymm : ∀ v v', gB v v' = gB v' v := fun v v' => by
    rw [hg, hg, real_inner_comm v, real_inner_comm (J₀ v)]
  have hσanti : ∀ v v', σ v v' = -σ v' v := by
    intro v v'
    rw [hσ, hσ, hg, hg, hJJ, hJJ, inner_neg_left, inner_neg_left, real_inner_comm (J₀ v') v,
      real_inner_comm v' (J₀ v)]
    ring
  have hσL : ∀ v ∈ L, ∀ v' ∈ L, σ v v' = 0 := by
    intro v hv v' hv'
    rw [hσ, hg, hJJ, inner_neg_left, hJL v hv v' hv', real_inner_comm, hJL v' hv' v hv]
    ring
  have hgN : ∀ v, ‖v‖ ^ 2 ≤ gB v v := fun v => by
    rw [hg, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖J₀ v‖]
  set C := (γ * b + 2 * γ ^ 2 * b) * Λ with hC
  have hC0 : 0 ≤ C := by positivity
  have hCS : C * S ≤ 3 / 4 := by
    have h1 : C * S = (γ * b + 2 * γ ^ 2 * b) * (Λ * S) := by rw [hC]; ring
    have h2 : (γ * b + 2 * γ ^ 2 * b) * (Λ * S) ≤ (γ * b + 2 * γ ^ 2 * b) * (1 / (4 * γ ^ 2 * b)) :=
      mul_le_mul_of_nonneg_left hΛS (by positivity)
    have h3 : (γ * b + 2 * γ ^ 2 * b) * (1 / (4 * γ ^ 2 * b)) = 1 / (4 * γ) + 1 / 2 := by
      field_simp; ring
    have h4 : 1 / (4 * γ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hgbΛS : γ * b * (Λ * S) ≤ 1 / 4 := by
    have h2 : γ * b * (Λ * S) ≤ γ * b * (1 / (4 * γ ^ 2 * b)) :=
      mul_le_mul_of_nonneg_left hΛS (by positivity)
    have h3 : γ * b * (1 / (4 * γ ^ 2 * b)) = 1 / (4 * γ) := by field_simp
    have h4 : 1 / (4 * γ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  -- domains
  set Ω := U ∩ closedBall (0 : ℂ) 1 with hΩ
  set B := ball (0 : ℂ) 1 with hB
  have hV : IsOpen (U ∩ B) := hU.inter isOpen_ball
  have hVΩ : U ∩ B ⊆ Ω := inter_subset_inter_right _ ball_subset_closedBall
  have hΩn : ∀ z ∈ U ∩ B, Ω ∈ 𝓝 z := fun z hz => mem_of_superset (hV.mem_nhds hz) hVΩ
  have hBΩ : ∀ z ∈ B, z ∈ Ω → z ∈ U ∩ B := fun z hzB hzΩ => ⟨hzΩ.1, hzB⟩
  have huΩ : UniqueDiffOn ℝ Ω := by
    have h1 : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
      uniqueDiffOn_convex (convex_closedBall 0 1) (by
        rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
    rw [hΩ, inter_comm]; exact h1.inter hU
  set Du := fderivWithin ℝ u Ω with hDu
  have hDuc : ContinuousOn Du Ω := hu.continuousOn_fderivWithin huΩ (by norm_num)
  have hDueq : ∀ z ∈ U ∩ B, fderiv ℝ u z = Du z := fun z hz =>
    (fderivWithin_of_mem_nhds (hΩn z hz)).symm
  set K : ℝ → Set ℂ := fun ρ => {z | z ∈ Ω ∧ ‖u z - q‖ ≤ ρ} with hK
  have hKc : ∀ ρ, ρ < S → IsCompact (K ρ) := hprop
  have hKcl : ∀ ρ, ρ < S → IsClosed (K ρ) := fun ρ hρ => (hKc ρ hρ).isClosed
  -- the main functions (with the within-derivative where needed)
  set f : ℂ → ℝ := fun z => gB (u z - q) (u z - q) with hf
  set a : ℂ → ℝ := fun z => σ (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I) with ha
  set a' : ℂ → ℝ := fun z => σ (Du z 1) (Du z Complex.I) with ha'
  set Bk : ℂ → ℝ := fun z => gB (u z - q) (fderiv ℝ u z 1) * σ (u z - q) (fderiv ℝ u z Complex.I) -
    gB (u z - q) (fderiv ℝ u z Complex.I) * σ (u z - q) (fderiv ℝ u z 1) with hBk
  set Bk' : ℂ → ℝ := fun z => gB (u z - q) (Du z 1) * σ (u z - q) (Du z Complex.I) -
    gB (u z - q) (Du z Complex.I) * σ (u z - q) (Du z 1) with hBk'
  have haeq : ∀ z ∈ U ∩ B, a z = a' z := fun z hz => by simp only [ha, ha', hDueq z hz]
  have hBkeq : ∀ z ∈ U ∩ B, Bk z = Bk' z := fun z hz => by simp only [hBk, hBk', hDueq z hz]
  have hfC : ContDiffOn ℝ 2 f Ω :=
    (gB.contDiff.comp_contDiffOn (hu.sub contDiffOn_const)).clm_apply (hu.sub contDiffOn_const)
  have hfcont : ContinuousOn f Ω := hfC.continuousOn
  have hw : ContinuousOn (fun z => u z - q) Ω := hu.continuousOn.sub continuousOn_const
  have hx : ContinuousOn (fun z => Du z 1) Ω := hDuc.clm_apply continuousOn_const
  have hy : ContinuousOn (fun z => Du z Complex.I) Ω := hDuc.clm_apply continuousOn_const
  have ha'cont : ContinuousOn a' Ω := (σ.continuous.comp_continuousOn hx).clm_apply hy
  have hBk'cont : ContinuousOn Bk' Ω :=
    (((gB.continuous.comp_continuousOn hw).clm_apply hx).mul
      ((σ.continuous.comp_continuousOn hw).clm_apply hy)).sub
      (((gB.continuous.comp_continuousOn hw).clm_apply hy).mul
      ((σ.continuous.comp_continuousOn hw).clm_apply hx))
  have hfw : ∀ z, ‖u z - q‖ ^ 2 ≤ f z := fun z => hgN _
  have hf0 : ∀ z, 0 ≤ f z := fun z => (sq_nonneg _).trans (hfw z)
  have hclose : ∀ s, 0 < s → ∀ z, (s ^ 2)⁻¹ * f z < 1 → ‖u z - q‖ < s := by
    intro s hs z hz
    have : f z < s ^ 2 := by
      rwa [inv_mul_lt_iff₀ (by positivity), mul_one] at hz
    nlinarith [hfw z, norm_nonneg (u z - q)]
  have hfar : ∀ s, 0 < s → ∀ z, s < ‖u z - q‖ → 1 < (s ^ 2)⁻¹ * f z := by
    intro s hs z hz
    rw [lt_inv_mul_iff₀ (by positivity), mul_one]
    nlinarith [hfw z]
  have hpt : ∀ z ∈ U ∩ B, ‖u z - q‖ < S →
      Bk z ≤ f z * gB (fderiv ℝ u z 1) (fderiv ℝ u z 1) * (1 + 2 * γ ^ 2 * b * (Λ * ‖u z - q‖)) ∧
      gB (fderiv ℝ u z 1) (fderiv ℝ u z 1) * (1 - γ * b * (Λ * ‖u z - q‖)) ≤ a z := by
    intro z hz hzS
    obtain ⟨hI, hA⟩ := hhol z hz hzS
    have := bracket_le_of_norm_sub_le J₀ (A z) hJ hJb hA (u z - q) (fderiv ℝ u z 1)
    simp only [hBk, ha, hf, hσ, hg, hI]
    exact this
  -- cutoffs
  set ψ : ℝ → ℂ → ℝ := fun s => Ω.indicator (fun z => φ ((s ^ 2)⁻¹ * f z)) with hψ
  set χ : ℝ → ℂ → ℝ := fun s =>
    Ω.indicator (fun z => deriv φ ((s ^ 2)⁻¹ * f z) * (-2 * f z / s ^ 3)) with hχ
  set χ₂ : ℝ → ℂ → ℝ := fun s =>
    Ω.indicator (fun z => -deriv φ ((s ^ 2)⁻¹ * f z) * (s ^ 2)⁻¹) with hχ₂
  have hnotK : ∀ s z, z ∈ Ω → z ∉ K s → s < ‖u z - q‖ := fun s z hzΩ hz => by
    by_contra h; exact hz ⟨hzΩ, le_of_not_gt h⟩
  have hψ0 : ∀ s, 0 < s → ∀ z, z ∉ K s → ψ s z = 0 := by
    intro s hs z hz
    by_cases hzΩ : z ∈ Ω
    · simp only [hψ, indicator_of_mem hzΩ]
      exact hφ0 _ (by linarith [hfar s hs z (hnotK s z hzΩ hz)])
    · simp [hψ, hzΩ]
  have hχ0 : ∀ s, 0 < s → ∀ z, z ∉ K s → χ s z = 0 := by
    intro s hs z hz
    by_cases hzΩ : z ∈ Ω
    · simp only [hχ, indicator_of_mem hzΩ]
      rw [hφd0 _ (by linarith [hfar s hs z (hnotK s z hzΩ hz)]), zero_mul]
    · simp [hχ, hzΩ]
  have hχ₂0 : ∀ s, 0 < s → ∀ z, z ∉ K s → χ₂ s z = 0 := by
    intro s hs z hz
    by_cases hzΩ : z ∈ Ω
    · simp only [hχ₂, indicator_of_mem hzΩ]
      rw [hφd0 _ (by linarith [hfar s hs z (hnotK s z hzΩ hz)])]; simp
    · simp [hχ₂, hzΩ]
  have hψC : ∀ s, ContDiffOn ℝ 1 (ψ s) Ω := fun s =>
    (hφc.comp_contDiffOn (contDiffOn_const.mul (hfC.of_le (by norm_num)))).congr
      (fun z hz => indicator_of_mem hz _)
  have hψcont : ∀ s, ContinuousOn (ψ s) Ω := fun s => (hψC s).continuousOn
  have hχcont : ∀ s, ContinuousOn (χ s) Ω := fun s =>
    ((hφdc.comp_continuousOn (continuousOn_const.mul hfcont)).mul
      ((continuousOn_const.mul hfcont).div_const _)).congr (fun z hz => indicator_of_mem hz _)
  have hχ₂cont : ∀ s, ContinuousOn (χ₂ s) Ω := fun s =>
    ((hφdc.comp_continuousOn (continuousOn_const.mul hfcont)).neg.mul continuousOn_const).congr
      (fun z hz => indicator_of_mem hz _)
  -- integrability on `B`
  have hintB : ∀ ρ, ρ < S → ∀ g G G' : ℂ → ℝ, (∀ z, z ∉ K ρ → g z = 0) → ContinuousOn g Ω →
      ContinuousOn G' Ω → (∀ z ∈ U ∩ B, G z = G' z) → IntegrableOn (fun z => g z * G z) B := by
    intro ρ hρ g G G' hg0 hg hG' hGG'
    have hKΩ : K ρ ⊆ Ω := fun z hz => hz.1
    have h1 : Integrable ((K ρ).indicator (fun z => g z * G' z)) :=
      ((hg.mul hG').mono hKΩ |>.integrableOn_compact (hKc ρ hρ)).integrable_indicator
        (hKcl ρ hρ).measurableSet
    refine h1.integrableOn.congr_fun (fun z hz => ?_) measurableSet_ball
    by_cases hzK : z ∈ K ρ
    · rw [indicator_of_mem hzK, hGG' z (hBΩ z hz hzK.1)]
    · rw [indicator_of_notMem hzK, hg0 z hzK, zero_mul]
  -- derivative of the cutoff on `B`
  have hDuAt : ∀ z ∈ U ∩ B, HasFDerivAt u (fderiv ℝ u z) z := fun z hz =>
    ((hu.contDiffAt (hΩn z hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hfd : ∀ z ∈ U ∩ B, HasFDerivAt f ((gB (u z - q)).comp (fderiv ℝ u z) +
      (gB.comp (fderiv ℝ u z)).flip (u z - q)) z := by
    intro z hz
    have h1 : HasFDerivAt (fun y => u y - q) (fderiv ℝ u z) z := (hDuAt z hz).sub_const q
    exact (gB.hasFDerivAt.comp z h1).clm_apply h1
  have hψeq : ∀ s, ∀ z ∈ U ∩ B, ψ s =ᶠ[𝓝 z] fun y => φ ((s ^ 2)⁻¹ * f y) := fun s z hz => by
    filter_upwards [hΩn z hz] with y hy using indicator_of_mem hy _
  have hψd : ∀ s, ∀ z ∈ U ∩ B, ∀ h : ℂ, fderiv ℝ (ψ s) z h =
      deriv φ ((s ^ 2)⁻¹ * f z) * ((s ^ 2)⁻¹ * (2 * gB (u z - q) (fderiv ℝ u z h))) := by
    intro s z hz h
    rw [(hψeq s z hz).fderiv_eq]
    have h3 := (hφdiff ((s ^ 2)⁻¹ * f z)).hasDerivAt.comp_hasFDerivAt z ((hfd z hz).const_mul (s ^ 2)⁻¹)
    rw [show (fun y => φ ((s ^ 2)⁻¹ * f y)) = φ ∘ (fun y => (s ^ 2)⁻¹ * f y) from rfl, h3.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    rw [hgsymm (fderiv ℝ u z h)]; ring
  have hψd0 : ∀ s, 0 < s → s < S → ∀ z ∈ B, z ∉ U → fderiv ℝ (ψ s) z = 0 := by
    intro s hs hsS z hzB hzU
    have hzK : z ∉ K s := fun h => hzU h.1.1
    have h1 : ψ s =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds hzB, (hKcl s hsS).isOpen_compl.mem_nhds hzK] with y _ hy
      exact hψ0 s hs y hy
    rw [h1.fderiv_eq]; exact fderiv_const_apply 0
  -- `I(s) = ∫_B ψ_s a` and `I'(s) = ∫_B χ_s a`
  set I : ℝ → ℝ := fun s => ∫ z in B, ψ s z * a z with hI
  set I' : ℝ → ℝ := fun s => ∫ z in B, χ s z * a z with hI'
  have hIform : ∀ s, 0 < s → s < S → I s = ∫ z in B, χ₂ s z * Bk z := by
    intro s hs hsS
    have hbdσ : ∀ z ∈ U ∩ sphere (0 : ℂ) 1, σ (u z - q) (Du z (Complex.I * z)) = 0 := by
      intro z hz
      obtain ⟨h1, h2⟩ := hbd z hz
      exact hσL _ (L.sub_mem h1 hq) _ h2
    have hSt := setIntegral_mul_bilin_fderiv_eq_of_sphere σ hσanti hU hu (hψC s) (hKc s hsS)
      (fun z hz => hz.1.1) (fun z _ hz => hψ0 s hs z hz) q hbdσ
    rw [show I s = ∫ z in B, ψ s z * σ (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I) from rfl, hSt,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball (fun z hzB => ?_)
    by_cases hz : z ∈ U
    · rw [hψd s z ⟨hz, hzB⟩, hψd s z ⟨hz, hzB⟩]
      simp only [hχ₂, hBk, indicator_of_mem (hVΩ ⟨hz, hzB⟩)]
      ring
    · rw [hψd0 s hs hsS z hzB hz]
      have : z ∉ Ω := fun h => hz h.1
      simp [hχ₂, this]
  -- the differential inequality
  have hineq : ∀ s ∈ Ioo 0 S, 2 * (1 - C * s) * I s ≤ s * I' s := by
    rintro s ⟨hs, hsS⟩
    have hint1 : IntegrableOn (fun z => χ₂ s z * Bk z) B :=
      hintB s hsS _ _ Bk' (hχ₂0 s hs) (hχ₂cont s) hBk'cont hBkeq
    have hint2 : IntegrableOn (fun z => χ s z * a z) B :=
      hintB s hsS _ _ a' (hχ0 s hs) (hχcont s) ha'cont haeq
    have hCs : 0 ≤ 1 - C * s := by
      have : C * s ≤ C * S := mul_le_mul_of_nonneg_left hsS.le hC0
      linarith
    have key : ∀ z ∈ B, (1 - C * s) * (χ₂ s z * Bk z) ≤ s / 2 * (χ s z * a z) := by
      intro z hzB
      by_cases hz : z ∈ Ω
      · have hzV := hBΩ z hzB hz
        simp only [hχ₂, hχ, indicator_of_mem hz]
        by_cases hd : deriv φ ((s ^ 2)⁻¹ * f z) = 0
        · simp [hd]
        · have ht : (s ^ 2)⁻¹ * f z ≤ 3 / 4 := by
            by_contra h; exact hd (hφd0 _ (lt_of_not_ge h))
          have hw : ‖u z - q‖ < s := hclose s hs z (by linarith)
          obtain ⟨h1, h2⟩ := hpt z hzV (hw.trans hsS)
          set N := gB (fderiv ℝ u z 1) (fderiv ℝ u z 1)
          have hN : 0 ≤ N := (sq_nonneg _).trans (hgN _)
          set ε := Λ * ‖u z - q‖ with hε
          have hε0 : 0 ≤ ε := mul_nonneg hΛ (norm_nonneg _)
          have hεs : ε ≤ Λ * s := mul_le_mul_of_nonneg_left hw.le hΛ
          have hk : (1 + 2 * γ ^ 2 * b * ε) * (1 - C * s) ≤ 1 - γ * b * ε := by
            have h3 : (γ * b + 2 * γ ^ 2 * b) * ε ≤ C * s := by
              have e : C * s = (γ * b + 2 * γ ^ 2 * b) * (Λ * s) := by rw [hC]; ring
              rw [e]; exact mul_le_mul_of_nonneg_left hεs (by positivity)
            have h4 : 0 ≤ 2 * γ ^ 2 * b * ε * (C * s) := by positivity
            nlinarith
          have e1 : (1 - C * s) * Bk z ≤ (1 - C * s) * (f z * N * (1 + 2 * γ ^ 2 * b * ε)) :=
            mul_le_mul_of_nonneg_left h1 hCs
          have e2 : (1 - C * s) * (f z * N * (1 + 2 * γ ^ 2 * b * ε)) ≤
              f z * N * (1 - γ * b * ε) := by
            have := mul_le_mul_of_nonneg_left hk (mul_nonneg (hf0 z) hN)
            linarith
          have e3 : f z * N * (1 - γ * b * ε) ≤ f z * a z := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (hf0 z)
          have hd0 : 0 ≤ -deriv φ ((s ^ 2)⁻¹ * f z) * (s ^ 2)⁻¹ :=
            mul_nonneg (by linarith [hφd ((s ^ 2)⁻¹ * f z)]) (by positivity)
          calc (1 - C * s) * (-deriv φ ((s ^ 2)⁻¹ * f z) * (s ^ 2)⁻¹ * Bk z)
              = (-deriv φ ((s ^ 2)⁻¹ * f z) * (s ^ 2)⁻¹) * ((1 - C * s) * Bk z) := by ring
            _ ≤ (-deriv φ ((s ^ 2)⁻¹ * f z) * (s ^ 2)⁻¹) * (f z * a z) :=
              mul_le_mul_of_nonneg_left (e1.trans (e2.trans e3)) hd0
            _ = s / 2 * (deriv φ ((s ^ 2)⁻¹ * f z) * (-2 * f z / s ^ 3) * a z) := by
              field_simp
      · simp [hχ₂, hχ, hz]
    have := setIntegral_mono_on (hint1.const_mul (1 - C * s)) (hint2.const_mul (s / 2))
      measurableSet_ball key
    rw [integral_const_mul, integral_const_mul] at this
    rw [hIform s hs hsS]
    show 2 * (1 - C * s) * (∫ z in B, χ₂ s z * Bk z) ≤ s * ∫ z in B, χ s z * a z
    linarith
  -- `I` is differentiable with derivative `I'` on `(0, S)`
  have hderI : ∀ s ∈ Ioo 0 S, HasDerivAt I (I' s) s := by
    rintro s₀ ⟨hs₀, hs₀S⟩
    set s₁ := (s₀ + S) / 2 with hs₁
    have hs₁S : s₁ < S := by rw [hs₁]; linarith
    set δ := min (s₀ / 2) ((S - s₀) / 2) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    have hball : ∀ s ∈ ball s₀ δ, s₀ / 2 < s ∧ s < s₁ := by
      intro s hs
      rw [mem_ball, Real.dist_eq, abs_lt] at hs
      have h1 := min_le_left (s₀ / 2) ((S - s₀) / 2)
      have h2 := min_le_right (s₀ / 2) ((S - s₀) / 2)
      constructor
      · linarith
      · rw [hs₁]; linarith
    set bound : ℂ → ℝ :=
      (K s₁).indicator (fun z => Mφ * (2 * s₁ ^ 2 / (s₀ / 2) ^ 3) * |a' z|) with hbound
    have hdiff : ∀ z, ∀ s ∈ ball s₀ δ, HasDerivAt (fun s => ψ s z * a z) (χ s z * a z) s := by
      intro z s hs
      have hs0 : 0 < s := by linarith [(hball s hs).1]
      by_cases hz : z ∈ Ω
      · simp only [hψ, hχ, indicator_of_mem hz]
        have h1 : HasDerivAt (fun y : ℝ => (y ^ 2)⁻¹ * f z) (-2 * f z / s ^ 3) s := by
          have h0 := ((hasDerivAt_pow 2 s).inv (by positivity)).mul_const (f z)
          refine h0.congr_deriv ?_
          have hs0' : s ≠ 0 := hs0.ne'
          simp only [Nat.cast_ofNat]
          field_simp
          ring
        exact ((hφdiff ((s ^ 2)⁻¹ * f z)).hasDerivAt.comp s h1).mul_const (a z)
      · simp only [hψ, hχ, indicator_of_notMem hz, zero_mul]
        exact hasDerivAt_const _ _
    have hmeas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (fun z => ψ s z * a z) (volume.restrict B) := by
      filter_upwards [ball_mem_nhds s₀ hδ0] with s hs
      have := hball s hs
      have hs0 : 0 < s := by linarith
      exact (hintB s (by linarith) _ _ a' (hψ0 s hs0) (hψcont s) ha'cont haeq).aestronglyMeasurable
    have hint0 : Integrable (fun z => ψ s₀ z * a z) (volume.restrict B) :=
      hintB s₀ hs₀S _ _ a' (hψ0 s₀ hs₀) (hψcont s₀) ha'cont haeq
    have hmeas' : AEStronglyMeasurable (fun z => χ s₀ z * a z) (volume.restrict B) :=
      (hintB s₀ hs₀S _ _ a' (hχ0 s₀ hs₀) (hχcont s₀) ha'cont haeq).aestronglyMeasurable
    have hbd' : ∀ᵐ z ∂(volume.restrict B), ∀ s ∈ ball s₀ δ, ‖χ s z * a z‖ ≤ bound z := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hzB s hs
      obtain ⟨hs1, hs2⟩ := hball s hs
      have hs0 : 0 < s := by linarith
      by_cases hzK : z ∈ K s₁
      · simp only [hbound, indicator_of_mem hzK, Real.norm_eq_abs, abs_mul]
        rw [haeq z (hBΩ z hzB hzK.1)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        simp only [hχ, indicator_of_mem hzK.1]
        by_cases hd : deriv φ ((s ^ 2)⁻¹ * f z) = 0
        · rw [hd, zero_mul, abs_zero]; positivity
        · have ht : (s ^ 2)⁻¹ * f z ≤ 3 / 4 := by
            by_contra h; exact hd (hφd0 _ (lt_of_not_ge h))
          have hfz : f z ≤ s ^ 2 := by
            rw [inv_mul_le_iff₀ (by positivity)] at ht; nlinarith
          rw [abs_mul]
          refine mul_le_mul (hMφ _) ?_ (abs_nonneg _) hMφ0
          rw [abs_div, abs_mul, abs_of_nonneg (hf0 z), abs_of_pos (by positivity : (0 : ℝ) < s ^ 3)]
          norm_num
          apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ (by linarith) hs1.le 3)
          nlinarith [pow_le_pow_left₀ hs0.le hs2.le 2]
      · have hzK' : z ∉ K s := fun h => hzK ⟨h.1, h.2.trans hs2.le⟩
        simp [hbound, indicator_of_notMem hzK, hχ0 s hs0 z hzK']
    have hbint : Integrable bound (volume.restrict B) := by
      rw [hbound]
      refine (IntegrableOn.integrable_indicator ?_ (hKcl s₁ hs₁S).measurableSet).integrableOn
      exact ContinuousOn.integrableOn_compact (hKc s₁ hs₁S)
        ((continuousOn_const.mul ha'cont.abs).mono (fun z hz => hz.1))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s₀ hδ0) hmeas hint0
      hmeas' hbd' hbint (Eventually.of_forall hdiff)).2
  have hmono := monotoneOn_exp_mul_div_sq hderI hineq
  -- the integrand `ψ_s a` is nonnegative on `B`
  have hψnn : ∀ s, 0 < s → s < S → ∀ z ∈ B, 0 ≤ ψ s z * a z := by
    intro s hs hsS z hzB
    by_cases hz : z ∈ Ω
    · by_cases hp : φ ((s ^ 2)⁻¹ * f z) = 0
      · simp [hψ, indicator_of_mem hz, hp]
      · have ht : (s ^ 2)⁻¹ * f z < 3 / 4 := by
          by_contra h; exact hp (hφ0 _ (le_of_not_gt h))
        have hw : ‖u z - q‖ < s := hclose s hs z (by linarith)
        have h2 := (hpt z (hBΩ z hzB hz) (hw.trans hsS)).2
        have hε : γ * b * (Λ * ‖u z - q‖) ≤ 1 / 4 := by
          have : Λ * ‖u z - q‖ ≤ Λ * S := mul_le_mul_of_nonneg_left (hw.trans hsS).le hΛ
          exact (mul_le_mul_of_nonneg_left this (by positivity)).trans hgbΛS
        have hN : 0 ≤ gB (fderiv ℝ u z 1) (fderiv ℝ u z 1) := (sq_nonneg _).trans (hgN _)
        have ha0 : 0 ≤ a z := le_trans (mul_nonneg hN (by linarith)) h2
        simp only [hψ, indicator_of_mem hz]
        exact mul_nonneg (hφb _).1 ha0
    · simp [hψ, hz]
  refine ⟨fun s hs => ⟨?_, hψnn s hs.1 hs.2⟩, hmono⟩
  exact hintB s hs.2 _ _ a' (hψ0 s hs.1) (hψcont s) ha'cont haeq

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal

theorem solution {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    (J₀ : F →L[ℝ] F) (hJ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ F) {b : ℝ} (hb1 : 1 ≤ b)
    (hJb : ‖J₀‖ ≤ b) (L : Submodule ℝ F) (hJL : ∀ a ∈ L, ∀ a' ∈ L, inner ℝ (J₀ a) a' = 0)
    {Λ S : ℝ} (hΛ : 0 ≤ Λ) (hS : 0 < S)
    (hΛS : Λ * S ≤ 1 / (4 * (1 + b ^ 2) ^ 2 * b)) (q : F) (hq : q ∈ L) {U : Set ℂ} {u : ℂ → F}
    (A : ℂ → F →L[ℝ] F) (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u (U ∩ closedBall 0 1))
    (hhol : ∀ z ∈ U ∩ ball 0 1, ‖u z - q‖ < S →
      fderiv ℝ u z Complex.I = A z (fderiv ℝ u z 1) ∧ ‖A z - J₀‖ ≤ Λ * ‖u z - q‖)
    (hbd : ∀ z ∈ U ∩ sphere (0 : ℂ) 1, u z ∈ L ∧
      fderivWithin ℝ u (U ∩ closedBall 0 1) z (Complex.I * z) ∈ L)
    (hprop : ∀ ρ, ρ < S → IsCompact {z | z ∈ U ∩ closedBall 0 1 ∧ ‖u z - q‖ ≤ ρ})
    {φ : ℝ → ℝ} (hφc : ContDiff ℝ 1 φ) (hφ0 : ∀ t, 3 / 4 ≤ t → φ t = 0)
    (hφb : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1) (hφd : ∀ t, deriv φ t ≤ 0)
    (hφd0 : ∀ t, 3 / 4 < t → deriv φ t = 0) {Mφ : ℝ} (hMφ : ∀ t, |deriv φ t| ≤ Mφ) :
    (∀ s ∈ Ioo 0 S, IntegrableOn (fun z => (U ∩ closedBall 0 1).indicator (fun z => φ ((s ^ 2)⁻¹ *
          (inner ℝ (u z - q) (u z - q) + inner ℝ (J₀ (u z - q)) (J₀ (u z - q))))) z *
          (inner ℝ (J₀ (fderiv ℝ u z 1)) (fderiv ℝ u z Complex.I) +
          inner ℝ (J₀ (J₀ (fderiv ℝ u z 1))) (J₀ (fderiv ℝ u z Complex.I)))) (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (U ∩ closedBall 0 1).indicator (fun z => φ ((s ^ 2)⁻¹ *
          (inner ℝ (u z - q) (u z - q) + inner ℝ (J₀ (u z - q)) (J₀ (u z - q))))) z *
          (inner ℝ (J₀ (fderiv ℝ u z 1)) (fderiv ℝ u z Complex.I) +
          inner ℝ (J₀ (J₀ (fderiv ℝ u z 1))) (J₀ (fderiv ℝ u z Complex.I)))) ∧
    MonotoneOn (fun s => Real.exp (2 * (((1 + b ^ 2) * b + 2 * (1 + b ^ 2) ^ 2 * b) * Λ) * s) *
      (∫ z in ball (0 : ℂ) 1, (U ∩ closedBall 0 1).indicator (fun z => φ ((s ^ 2)⁻¹ *
          (inner ℝ (u z - q) (u z - q) + inner ℝ (J₀ (u z - q)) (J₀ (u z - q))))) z *
          (inner ℝ (J₀ (fderiv ℝ u z 1)) (fderiv ℝ u z Complex.I) +
          inner ℝ (J₀ (J₀ (fderiv ℝ u z 1))) (J₀ (fderiv ℝ u z Complex.I)))) / s ^ 2) (Ioo 0 S) :=
  monotoneOn_energy_ratio_of_boundary_aux J₀ hJ hb1 hJb L hJL hΛ hS hΛS q hq A hU hu hhol hbd hprop hφc hφ0 hφb hφd hφd0 hMφ
