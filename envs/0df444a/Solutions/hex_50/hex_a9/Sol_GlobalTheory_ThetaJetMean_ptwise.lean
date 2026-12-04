-- Prove2me | solution 1 for GlobalTheory.ThetaJetMean.ptwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:32:39.026794+00:00
-- url     : https://prove2.me/submissions/244c19ce-cf85-4cbf-99e7-0e68da377021

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeGaussianBoundStatement
import Definitions.hex_2e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValueHolomorphicEllipsoidStatement
import Definitions.hex_7d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeHermitianEllipsoidStatement
import Definitions.hex_c1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeFundamentalDomainHermitianStatement
import Definitions.hex_3e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicIntegralLeFundamentalDomainStatement
import Definitions.hex_49.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicContinuousIntegrableDomainStatement
import Definitions.hex_a3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianNormTriangleInequalityStatement
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaJetMeanL2Bound
import Theorems.hex_94.hex_49.Thm_GlobalTheory_ThetaJetMean_L_subMean
import Theorems.hex_f6.hex_81.Thm_GlobalTheory_ThetaJetMean_L_ellVol
import Theorems.hex_ce.hex_07.Thm_GlobalTheory_ThetaJetMean_L_covol
import Theorems.hex_53.hex_3f.Thm_GlobalTheory_ThetaJetMean_L_fold
import Theorems.hex_e6.hex_03.Thm_GlobalTheory_ThetaJetMean_L_integ
import Theorems.hex_21.hex_37.Thm_GlobalTheory_ThetaJetMean_L_tri
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_ThetaJetMean_re_herm_pos
import Theorems.hex_83.hex_9f.Thm_GlobalTheory_ThetaJetMean_herm_add_re
import Theorems.hex_a7.hex_c5.Thm_GlobalTheory_ThetaJetMean_herm_neg
import Theorems.hex_f0.hex_8f.Thm_GlobalTheory_ThetaJetMean_herm_zero_left
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ThetaJetMean
namespace GlobalTheory.ThetaJetMean
theorem _root_.solution (g n : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ] (Hm : Matrix (Fin g) (Fin g) ℂ)
    (Ef : LinearMap.BilinForm ℤ Λ) (ρ : ℝ) (θ : (Fin g → ℂ) → ℂ) (Fd : Set (Fin g → ℂ)) (hn : 1 ≤ n)
    (hs : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) (hH : Hm.PosDef)
    (hE : ∀ a b : Λ, (Ef a b : ℝ) = (hermForm Hm a b).im) (hEb : Function.Bijective Ef)
    (hρ : IsLeast {t | ∃ z ∈ Λ, z ≠ 0 ∧ t = √(hermForm Hm z z).re} ρ) (hθ : Differentiable ℂ θ)
    (hper : ∀ (l : Λ) z, ‖θ (z + l)‖ ^ 2 * Real.exp (-(Real.pi * n * (hermForm Hm (z + l) (z + l)).re)) =
      ‖θ z‖ ^ 2 * Real.exp (-(Real.pi * n * (hermForm Hm z z).re)))
    (hFd : IsAddFundamentalDomain Λ Fd volume) (z0 : Fin g → ℂ) :
    ‖θ z0‖ ^ 2 * Real.exp (-(Real.pi * n * (hermForm Hm z0 z0).re)) ≤
      (√(Real.exp 1 * g.factorial) * max ((√Real.pi / 2 * ρ)⁻¹ ^ g) (√n ^ g)) ^ 2 *
      ((∫ z in Fd, ‖θ z‖ ^ 2 * Real.exp (-(Real.pi * n * (hermForm Hm z z).re))) / (volume Fd).toReal) := by
  set F : (Fin g → ℂ) → ℝ := fun z => ‖θ z‖ ^ 2 * Real.exp (-(Real.pi * n * (hermForm Hm z z).re)) with hFdef
  have hdet : 0 < Hm.det.re := (Complex.pos_iff.1 hH.det_pos).1
  have hHc : Continuous (fun z => hermForm Hm z z) := by unfold hermForm dotProduct Matrix.mulVec; fun_prop
  have hFc : Continuous F := by
    have := hθ.continuous
    fun_prop
  have hp : ∀ (l : Λ) z, F (z + l) = F z := hper
  have hint : IntegrableOn F Fd volume := L_integ g Λ F Fd hs hFc hp hFd
  have hvol : volume Fd = ENNReal.ofReal (1 / Hm.det.re) := L_covol g Λ Hm Ef Fd hs hH hE hEb hFd
  have hvolR : (volume Fd).toReal = 1 / Hm.det.re := by rw [hvol, ENNReal.toReal_ofReal (by positivity)]
  have hF0 : ∀ z, 0 ≤ F z := fun z => by positivity
  have hI0 : 0 ≤ ∫ z in Fd, F z := integral_nonneg hF0
  obtain ⟨⟨z1, -, hz1, hρeq⟩, hρle⟩ := hρ
  have hρpos : 0 < ρ := hρeq ▸ Real.sqrt_pos.2 (re_herm_pos hH hz1)
  set a : ℝ := (√Real.pi / 2 * ρ)⁻¹ with ha
  set b : ℝ := √(n : ℝ) with hb
  set m : ℝ := max a b with hm
  set M : ℝ := max (a ^ g) (b ^ g) with hM
  have hpi : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hapos : 0 < a := by positivity
  have hbpos : 0 < b := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hmpos : 0 < m := lt_max_of_lt_left hapos
  set r : ℝ := 1 / (√Real.pi * m) with hr
  have hrpos : 0 < r := by positivity
  have hpr2 : Real.pi * r ^ 2 = 1 / m ^ 2 := by
    rw [hr, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; field_simp
  have hnr : Real.pi * n * r ^ 2 ≤ 1 := by
    have hb2 : (n : ℝ) = b ^ 2 := by rw [hb, Real.sq_sqrt (by positivity)]
    have hbm : b ≤ m := le_max_right _ _
    have e : Real.pi * n * r ^ 2 = n / m ^ 2 := by rw [mul_right_comm, hpr2]; field_simp
    rw [e, div_le_one (by positivity), hb2]
    exact pow_le_pow_left₀ hbpos.le hbm 2
  have h2r : 2 * r ≤ ρ := by
    have ham : a ≤ m := le_max_left _ _
    have : r ≤ 1 / (√Real.pi * a) := by
      rw [hr]; exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ham hpi.le)
    have e : 1 / (√Real.pi * a) = ρ / 2 := by rw [ha]; field_simp
    linarith
  have hmM : m ^ g ≤ M := by
    rcases le_total a b with h | h
    · rw [hm, max_eq_right h]; exact le_max_right _ _
    · rw [hm, max_eq_left h]; exact le_max_left _ _
  have key : 1 ≤ (Real.pi * r ^ 2) ^ g * M ^ 2 := by
    rw [hpr2, div_pow, one_pow, ← pow_mul]
    rw [one_div_mul_eq_div, one_le_div (by positivity)]
    calc m ^ (2 * g) = (m ^ g) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hmM 2

  set φ : (Fin g → ℂ) → ℂ := fun w => θ (z0 + w) *
    Complex.exp (-(Real.pi * n * hermForm Hm w z0) - Real.pi * n / 2 * hermForm Hm z0 z0) with hφ
  have hlin : Differentiable ℂ (fun w : Fin g → ℂ => hermForm Hm w z0) := by
    unfold hermForm dotProduct
    fun_prop
  have hφd : Differentiable ℂ φ := by
    have h1 : Differentiable ℂ (fun w : Fin g → ℂ => θ (z0 + w)) := hθ.comp (differentiable_const _ |>.add differentiable_id)
    have h2 := hlin
    fun_prop
  have hφnorm : ∀ w, ‖φ w‖ ^ 2 = F (z0 + w) * Real.exp (Real.pi * n * (hermForm Hm w w).re) := by
    intro w
    simp only [hφ, hFdef, norm_mul, Complex.norm_exp, mul_pow]
    rw [herm_add_re hH z0 w, mul_assoc (‖θ (z0 + w)‖ ^ 2), ← Real.exp_add, ← Real.exp_nat_mul]
    congr 2
    simp [Complex.mul_re, Complex.div_ofNat_re]
    ring
  have hφ0 : ‖φ 0‖ ^ 2 = F z0 := by
    rw [hφnorm 0]; simp [herm_zero_left]
  set B : Set (Fin g → ℂ) := {w | (w ⬝ᵥ Hm.mulVec (star w)).re < r ^ 2} with hB
  set U : Set (Fin g → ℂ) := {u | ((u - z0) ⬝ᵥ Hm.mulVec (star (u - z0))).re < r ^ 2} with hU
  have hBm : MeasurableSet B := (isOpen_lt (Complex.continuous_re.comp hHc) continuous_const).measurableSet
  have hUm : MeasurableSet U :=
    (isOpen_lt (Complex.continuous_re.comp (hHc.comp (continuous_id.sub continuous_const))) continuous_const).measurableSet
  have hinj : ∀ u ∈ U, ∀ v ∈ U, u - v ∈ Λ → u = v := by
    intro u hu v hv hl
    by_contra hne
    have hl0 : u - v ≠ 0 := sub_ne_zero.2 hne
    have h1 : ρ ≤ √(hermForm Hm (u - v) (u - v)).re := hρle ⟨u - v, hl, hl0, rfl⟩
    have h2 : √(hermForm Hm (u - v) (u - v)).re ≤
        √(hermForm Hm (u - z0) (u - z0)).re + √(hermForm Hm (z0 - v) (z0 - v)).re := by
      have := L_tri g Hm (u - z0) (z0 - v) hH
      rwa [sub_add_sub_cancel] at this
    have e : hermForm Hm (z0 - v) (z0 - v) = hermForm Hm (v - z0) (v - z0) := by rw [← neg_sub, herm_neg]
    have h3 : √(hermForm Hm (u - z0) (u - z0)).re < r := (Real.sqrt_lt' hrpos).2 hu
    have h4 : √(hermForm Hm (v - z0) (v - z0)).re < r := (Real.sqrt_lt' hrpos).2 hv
    rw [e] at h2
    have k : ρ < 2 * r := by
      calc ρ ≤ _ := h1
        _ ≤ _ := h2
        _ < r + r := add_lt_add h3 h4
        _ = 2 * r := by ring
    exact absurd h2r (not_le.2 k)
  have c1 := L_subMean g Hm φ r hH hφd hrpos
  have c2 : ∫⁻ w in B, ENNReal.ofReal (‖φ w‖ ^ 2) ≤ ∫⁻ w in B, ENNReal.ofReal (Real.exp 1 * F (z0 + w)) := by
    refine setLIntegral_mono' hBm fun w hw => ENNReal.ofReal_le_ofReal ?_
    rw [hφnorm, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hF0 _)
    refine Real.exp_le_exp.2 ?_
    have : (hermForm Hm w w).re < r ^ 2 := hw
    have h5 := mul_le_mul_of_nonneg_left this.le (by positivity : (0 : ℝ) ≤ Real.pi * n)
    linarith
  have c3 : ∫⁻ w in B, ENNReal.ofReal (Real.exp 1 * F (z0 + w)) =
      ENNReal.ofReal (Real.exp 1) * ∫⁻ w in B, ENNReal.ofReal (F (z0 + w)) := by
    simp_rw [ENNReal.ofReal_mul (Real.exp_pos 1).le]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have c4 : ∫⁻ w in B, ENNReal.ofReal (F (z0 + w)) = ∫⁻ u in U, ENNReal.ofReal (F u) := by
    have hpre : (fun w => z0 + w) ⁻¹' U = B := by
      ext w; simp [hU, hB]
    rw [← hpre]
    exact (measurePreserving_add_left volume z0).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft z0) (fun u => ENNReal.ofReal (F u)) U
  have c5 := L_fold g Λ F Fd U hFc hp hFd hUm hinj
  have c6 : ∫⁻ z in Fd, ENNReal.ofReal (F z) = ENNReal.ofReal (∫ z in Fd, F z) :=
    (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hF0)).symm
  have hVB := L_ellVol g Hm r hH hrpos
  have hall : ENNReal.ofReal (F z0) * ENNReal.ofReal (Real.pi ^ g * r ^ (2 * g) / (g.factorial * Hm.det.re)) ≤
      ENNReal.ofReal (Real.exp 1 * ∫ z in Fd, F z) := by
    rw [← hVB, ← hφ0, ENNReal.ofReal_mul (Real.exp_pos 1).le, ← c6]
    calc _ ≤ _ := c1
      _ ≤ _ := c2
      _ = _ := c3
      _ = _ := by rw [c4]
      _ ≤ _ := by gcongr
  rw [← ENNReal.ofReal_mul (hF0 z0), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hall
  have hpow : Real.pi ^ g * r ^ (2 * g) = (Real.pi * r ^ 2) ^ g := by rw [mul_pow, pow_mul]
  rw [hvolR]
  change F z0 ≤ _
  have hg : (0 : ℝ) < g.factorial := by exact_mod_cast g.factorial_pos
  calc F z0 ≤ F z0 * ((Real.pi * r ^ 2) ^ g * M ^ 2) := le_mul_of_one_le_right (hF0 z0) key
    _ = (F z0 * (Real.pi ^ g * r ^ (2 * g) / (g.factorial * Hm.det.re))) * (g.factorial * Hm.det.re * M ^ 2) := by
      rw [hpow]; field_simp
    _ ≤ (Real.exp 1 * ∫ z in Fd, F z) * (g.factorial * Hm.det.re * M ^ 2) :=
      mul_le_mul_of_nonneg_right hall (by positivity)
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
end GlobalTheory.ThetaJetMean
