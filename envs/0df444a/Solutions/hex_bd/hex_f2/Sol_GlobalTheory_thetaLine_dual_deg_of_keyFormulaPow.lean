-- Prove2me | solution 1 for GlobalTheory.thetaLine_dual_deg_of_keyFormulaPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:31:24.901888+00:00
-- url     : https://prove2.me/submissions/7edf053b-09f7-4fa0-ad17-b505c8445a3e

import Mathlib
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
import Definitions.hex_72.hex_65.Def_ReciprocityTheory_SemistableReduction_LemmaH
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_48.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ThetaLineDualDegreeOfKeyFormulaPowerForm
import Theorems.hex_e0.hex_a0.Thm_GlobalTheory_isLocGen_pow_div_pow
import Theorems.hex_93.hex_61.Thm_Formalism_L2_LamCM_count_eq_of_valuation_le
import Theorems.hex_a3.hex_0c.Thm_Formalism_L2_LamCM_eq_of_count_eq
import Theorems.hex_7c.hex_a3.Thm_Formalism_L2_LamCM_sum_log_norm_embeddings
import Theorems.hex_03.hex_72.Thm_Formalism_L2_LamCM_valuation_le_of_eq_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory IsLocalRing Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM
open scoped nonZeroDivisors ComplexOrder
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.KeyFormulaPow → ∀ (K : Type) [Field K] [NumberField K] (x : KeyIn K)
    (T abelian₂ : MLine K), T.Good → abelian₂.Good → (∀ p, KeyLocAt x T abelian₂ p) → (∀ σ, KeyArchAt x T abelian₂ σ) →
    T.dual.deg = (1 / 2) * abelian₂.dual.deg + (x.P.g : ℝ) / 4 * (Module.finrank ℚ K : ℝ) * Real.log (2 * Real.pi) := by
  intro hKF K _ _ x T abelian₂ hT hL hloc harch
  obtain ⟨N, hN, κ, hH, hF, hU1, -, hU2⟩ := hKF
  obtain ⟨n, hn⟩ : ∃ n, n = N x.P.g := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := hn ▸ hN _
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set k : K := (κ K x : K) with hkdef
  have hk : k ≠ 0 := (κ K x).ne_zero
  have hloc' : ∀ p : HeightOneSpectrum (𝓞 K), ∃ ca cd : K, IsLocGen p ca T.I ∧ IsLocGen p cd abelian₂.I ∧
      p.valuation K k ≤ p.valuation K (ca ^ (8 * n) / cd ^ (4 * n)) ∧
      p.valuation K k⁻¹ ≤ p.valuation K (ca ^ (8 * n) / cd ^ (4 * n))⁻¹ := by
    intro p
    obtain ⟨K', _, _, R, _, _, _, _, _, f, x', a, d, ca, cd, ua, ud, hPB, hInt, hval, ha, hd, hca, hcd⟩ := hloc p
    obtain ⟨th', hth', v', hv', M, xR, hth'eq, hv'eq, hMdet, hPBR⟩ := hInt
    have hFx : (κ K' x' : K') = f k := hF K K' f x x' hPB
    have hg : x'.P.g = x.P.g := by obtain ⟨-, -, -, hg, -⟩ := hPB; exact hg
    have hn2 : N x'.P.g = n := by rw [hg, hn]
    have hHx : a ^ (8 * N x'.P.g) * (κ K' ⟨x'.P, x'.g_pos, x'.rig, x'.rig_gen, th', hth', v', hv'⟩ : K') =
        M.det ^ (4 * N x'.P.g) * (κ K' x' : K') :=
      hH K' x'.P x'.g_pos x'.rig x'.rig_gen x'.th x'.th_ne x'.v x'.basis th' hth' v' hv' a M hth'eq hv'eq
    obtain ⟨u, hu, -⟩ := hU1 R K' xR _ hPBR
    rw [hn2, hu, hFx, hMdet, ha, hd] at hHx
    generalize 8 * n = r at hHx ⊢
    generalize 4 * n = s at hHx ⊢
    have hfa : f ca ≠ 0 := (map_ne_zero f).2 hca.1
    have hfd : f cd ≠ 0 := (map_ne_zero f).2 hcd.1
    have hD : algebraMap R K' (ud : R) ≠ 0 := (ud.isUnit.map (algebraMap R K')).ne_zero
    have hc : ca ^ r / cd ^ s ≠ 0 := div_ne_zero (pow_ne_zero _ hca.1) (pow_ne_zero _ hcd.1)
    have hfk : f k = (f ca * algebraMap R K' (ua : R)) ^ r * algebraMap R K' (u : R) /
        (f cd * algebraMap R K' (ud : R)) ^ s := by
      rw [eq_div_iff (pow_ne_zero _ (mul_ne_zero hfd hD)), hHx]; ring
    have hw : f (k / (ca ^ r / cd ^ s)) = algebraMap R K' ((ua ^ r * u * ud⁻¹ ^ s : Rˣ) : R) := by
      rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_mul, map_mul,
        map_pow, map_pow, map_units_inv, map_div₀, map_div₀, map_pow, map_pow, hfk, mul_pow, mul_pow, inv_pow]
      field_simp
    have hw' : f (k⁻¹ / (ca ^ r / cd ^ s)⁻¹) = algebraMap R K' (((ua ^ r * u * ud⁻¹ ^ s)⁻¹ : Rˣ) : R) := by
      rw [inv_div_inv, ← inv_div, map_inv₀, hw, map_units_inv]
    exact ⟨ca, cd, hca, hcd, valuation_le_of_eq_algebraMap p f hval hc _ hw,
      valuation_le_of_eq_algebraMap p f hval (inv_ne_zero hc) _ hw'⟩
  have hJ : T.I ^ (8 * n) * (abelian₂.I ^ (4 * n))⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hT.1) (inv_ne_zero (pow_ne_zero _ hL.1))
  have hspan : FractionalIdeal.spanSingleton (𝓞 K)⁰ k = T.I ^ (8 * n) * (abelian₂.I ^ (4 * n))⁻¹ := by
    have hsk : FractionalIdeal.spanSingleton (𝓞 K)⁰ k ≠ 0 := by
      rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hk
    refine eq_of_count_eq hsk hJ (fun p => ?_)
    obtain ⟨ca, cd, h1, h2, h3, h4⟩ := hloc' p
    have h5 := isLocGen_pow_div_pow (8 * n) (4 * n) hT.1 hL.1 h1 h2
    rw [count_eq_of_valuation_le p hk h5.1 h3 h4, h5.2]
  have hNT : ((FractionalIdeal.absNorm T.I : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.2 hT.1)
  have hNL : ((FractionalIdeal.absNorm abelian₂.I : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.2 hL.1)
  have hNk : Real.log ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰ k) : ℚ) : ℝ) =
      n * (8 * Real.log ((FractionalIdeal.absNorm T.I : ℚ) : ℝ) -
        4 * Real.log ((FractionalIdeal.absNorm abelian₂.I : ℚ) : ℝ)) := by
    rw [hspan, map_mul, map_inv₀, map_pow, map_pow]
    push_cast
    rw [Real.log_mul (pow_ne_zero _ hNT) (inv_ne_zero (pow_ne_zero _ hNL)), Real.log_inv, Real.log_pow,
      Real.log_pow]
    push_cast
    ring
  have harch' : ∀ σ : K →+* ℂ, Real.log ‖σ k‖ + 8 * n * Real.log (T.n σ) - 4 * n * Real.log (abelian₂.n σ) =
      2 * (x.P.g : ℝ) * n * Real.log (2 * Real.pi) := by
    intro σ
    obtain ⟨xσ, u, Hm, W, χ, θ, Fd, hPB, hAH, hRig, hFn, hDiff, hFD, hTn, hLn⟩ := harch σ
    have hFσ : (κ ℂ xσ : ℂ) = σ k := hF K ℂ σ x xσ hPB
    obtain ⟨_, _, _, hg, _⟩ := hPB
    have he : (volume Fd).toReal / (Real.pi ^ xσ.P.g * ‖W.det‖ ^ 2) = (abelian₂.n σ ^ 2)⁻¹ := by
      rw [hLn, inv_div]
    have hU := hU2 xσ u Hm W χ θ Fd _ _ hAH hRig hFn hDiff hFD hTn rfl
    rw [he, hFσ, hg, ← hn] at hU
    have hsk0 : 0 < ‖σ k‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hk)
    have ht := hT.2 σ
    have hl := hL.2 σ
    have := congrArg Real.log hU
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at this
    simp only [Real.log_pow, Real.log_inv] at this
    push_cast at this
    linarith
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (K →+* ℂ))) rfl (fun σ _ => harch' σ)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, NumberField.Embeddings.card K ℂ, nsmul_eq_mul, sum_log_norm_embeddings hk, hNk] at hsum
  simp only [MLine.deg, MLine.dual, map_inv₀, Rat.cast_inv, Real.log_inv, Finset.sum_neg_distrib]
  refine mul_left_cancel₀ hn' ?_
  linarith
end GlobalTheory
