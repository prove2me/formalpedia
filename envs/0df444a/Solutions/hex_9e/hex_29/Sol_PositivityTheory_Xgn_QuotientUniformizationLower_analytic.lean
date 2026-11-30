-- Prove2me | solution 1 for PositivityTheory.Xgn.QuotientUniformizationLower.analytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:29:58.584977+00:00
-- url     : https://prove2.me/submissions/50bd044c-eb79-4848-90a9-4dc43af1fda7

import Mathlib
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_c5.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPushAlongMap
import Definitions.hex_09.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactSphere
import Definitions.hex_28.hex_3c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_QuotientUniformizationLower
import Theorems.hex_5f.hex_dc.Thm_PositivityTheory_Xgn_QuotientUniformizationLower_core_gram
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_89.hex_e8.Thm_GlobalTheory_CompanionTheory_GramCompact_isCompact_sphere
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif Metric
namespace PositivityTheory.Xgn.QuotientUniformizationLower
open scoped ComplexOrder
private theorem norm_sq_add_norm_sq_sub_eq_complete_square {N : ℕ} (D : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) (hD : ∀ i j, ‖D i j‖ ≤ ε)
    (hε : 0 ≤ ε) (c : Fin N → ℂ) : ‖star c ⬝ᵥ (D *ᵥ c)‖ ≤ N * N * ε * ‖c‖ ^ 2 := by
  simp only [dotProduct, mulVec, Pi.star_apply]
  calc ‖∑ i, star (c i) * ∑ j, D i j * c j‖ ≤ ∑ i, ‖star (c i) * ∑ j, D i j * c j‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, ε * ‖c‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul, norm_star]
        have h1 := norm_le_pi_norm c i
        have h2 := norm_le_pi_norm c j
        calc ‖c i‖ * (‖D i j‖ * ‖c j‖) ≤ ‖c‖ * (ε * ‖c‖) := by
              gcongr
              exact hD i j
          _ = ε * ‖c‖ ^ 2 := by ring
    _ = N * N * ε * ‖c‖ ^ 2 := by simp [Finset.sum_const]; ring
private theorem exists_pos_mul_norm_sq_le_re_quadratic {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ)
    (hpos : ∀ c : Fin N → ℂ, c ≠ 0 → 0 < (star c ⬝ᵥ (G *ᵥ c)).re) :
    ∃ δ > 0, ∀ c : Fin N → ℂ, δ * ‖c‖ ^ 2 ≤ (star c ⬝ᵥ (G *ᵥ c)).re := by
  by_cases hN : N = 0
  · subst hN
    refine ⟨1, one_pos, fun c => ?_⟩
    have hc : c = 0 := Subsingleton.elim _ _
    subst hc
    simp
  haveI : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
  have hne : (sphere (0 : Fin N → ℂ) 1).Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    rw [mem_sphere_zero_iff_norm, pi_norm_const]
    simp
  have hcont : Continuous fun c : Fin N → ℂ => (star c ⬝ᵥ (G *ᵥ c)).re := by
    simp only [dotProduct, mulVec, Pi.star_apply]
    fun_prop
  obtain ⟨c0, hc0, hmin⟩ := (isCompact_sphere (0 : Fin N → ℂ) 1).exists_isMinOn hne hcont.continuousOn
  have hc0n : ‖c0‖ = 1 := mem_sphere_zero_iff_norm.1 hc0
  have hc0z : c0 ≠ 0 := fun h => by rw [h, norm_zero] at hc0n; exact zero_ne_one hc0n
  refine ⟨(star c0 ⬝ᵥ (G *ᵥ c0)).re, hpos c0 hc0z, fun c => ?_⟩
  by_cases hc : c = 0
  · subst hc
    simp
  set t : ℝ := ‖c‖ with ht_def
  have ht : 0 < t := norm_pos_iff.2 hc
  set c' : Fin N → ℂ := ((t⁻¹ : ℝ) : ℂ) • c with hc'_def
  have hc' : c' ∈ sphere (0 : Fin N → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, hc'_def, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_of_pos ht, inv_mul_cancel₀ ht.ne']
  have hcc : c = ((t : ℝ) : ℂ) • c' := by
    rw [hc'_def, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne', Complex.ofReal_one, one_smul]
  have hq : (star c ⬝ᵥ (G *ᵥ c)).re = t ^ 2 * (star c' ⬝ᵥ (G *ᵥ c')).re := by
    rw [hcc, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← _root_.mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    ring
  have hm : (star c0 ⬝ᵥ (G *ᵥ c0)).re ≤ (star c' ⬝ᵥ (G *ᵥ c')).re := hmin hc'
  rw [hq, mul_comm]
  exact mul_le_mul_of_nonneg_left hm (sq_nonneg t)
end PositivityTheory.Xgn.QuotientUniformizationLower
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif Metric
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.QuotientUniformizationLower
open scoped ComplexOrder
namespace PositivityTheory.Xgn.QuotientUniformizationLower
theorem _root_.solution {U : Type} [MetricSpace U] [ProperSpace U] (o : U) {N g : ℕ}
    (b : U → Fin N → Fin g → ℂ) (hb : ∀ i j, ContinuousOn (fun u => b u i j) (ball o 1))
    (Γ : U → Matrix (Fin N) (Fin N) ℂ) (hΓ : ∀ i j, ContinuousOn (fun u => Γ u i j) (ball o 1))
    (hc : ∀ u ∈ ball o 1, ∃ core : InnerProductSpace.Core ℂ (Fin g → ℂ),
      ∀ i j, Γ u i j = core.inner (b u i) (b u j))
    (h0 : LinearIndependent ℂ (b o) ∧ Submodule.span ℂ (Set.range (b o)) = ⊤) :
    ∃ ρ Kc : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 0 < Kc ∧ ∀ u ∈ ball o ρ, ∀ core : InnerProductSpace.Core ℂ (Fin g → ℂ),
      (∀ i j, Γ u i j = core.inner (b u i) (b u j)) → ∀ x : Fin g → ℂ,
        ∑ i, ‖x i‖ ^ 2 ≤ Kc * (core.inner x x).re := by
  obtain ⟨core0, hcore0⟩ := hc o (mem_ball_self one_pos)
  have hpos0 : ∀ c : Fin N → ℂ, c ≠ 0 → 0 < (star c ⬝ᵥ (Γ o *ᵥ c)).re := by
    intro c hc0
    have hpd := (core_gram core0 (b o) (Γ o) hcore0).1 h0.1
    exact (Complex.pos_iff.1 (hpd.dotProduct_mulVec_pos hc0)).1
  obtain ⟨δ, hδ, hδc⟩ := exists_pos_mul_norm_sq_le_re_quadratic (Γ o) hpos0
  have hNg : Module.finrank ℂ (Fin N → ℂ) = Module.finrank ℂ (Fin g → ℂ) := by
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]
    have hB := Module.finrank_eq_card_basis (Module.Basis.mk h0.1 h0.2.ge)
    simpa using hB.symm
  set Mb : ℝ := ∑ i, (‖b o i‖ + 1) with hMb_def
  have hMb : 0 ≤ Mb := Finset.sum_nonneg fun i _ => by positivity
  set ε : ℝ := δ / (2 * (N * N + 1)) with hε_def
  have hε : 0 < ε := by positivity
  have hmem : ball o 1 ∈ 𝓝 o := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  have hcont : ∀ᶠ u in 𝓝 o, (∀ i j, ‖Γ u i j - Γ o i j‖ < ε) ∧ (∀ i, ‖b u i‖ < ‖b o i‖ + 1) := by
    refine Filter.Eventually.and ?_ ?_
    · rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      have hca := (hΓ i j).continuousAt hmem
      exact (hca.eventually (Metric.ball_mem_nhds (Γ o i j) hε)).mono fun u hu => by
        rwa [dist_eq_norm] at hu
    · rw [Filter.eventually_all]
      intro i
      have hcb : ContinuousAt (fun u => b u i) o :=
        continuousAt_pi.2 fun j => (hb i j).continuousAt hmem
      exact hcb.norm.eventually (gt_mem_nhds (lt_add_one ‖b o i‖))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hcont
  refine ⟨min r 1, (g * Mb ^ 2 + 1) * (2 / δ), lt_min hr one_pos, min_le_right _ _, by positivity, ?_⟩
  intro u hu core hcore x
  have hu' : u ∈ ball o r := ball_subset_ball (min_le_left _ _) hu
  obtain ⟨hΓu, hbu⟩ := hball u hu'
  have hid := (core_gram core (b u) (Γ u) hcore).2
  have h5 : (N : ℝ) * N * ε ≤ δ / 2 := by
    have hN : (0 : ℝ) ≤ N * N := by positivity
    have e1 : (N : ℝ) * N * ε = δ / 2 * ((N * N) / (N * N + 1)) := by
      rw [hε_def]; field_simp
    rw [e1]
    calc δ / 2 * ((N * N) / (N * N + 1)) ≤ δ / 2 * 1 := by
          gcongr
          exact (div_le_one (by positivity)).2 (by linarith)
      _ = δ / 2 := mul_one _
  have hlow : ∀ c : Fin N → ℂ, δ / 2 * ‖c‖ ^ 2 ≤ (star c ⬝ᵥ (Γ u *ᵥ c)).re := by
    intro c
    have h1 := hδc c
    have h2 := norm_sq_add_norm_sq_sub_eq_complete_square (Γ u - Γ o) ε (fun i j => (hΓu i j).le) hε.le c
    have h3 : star c ⬝ᵥ (Γ u *ᵥ c) = star c ⬝ᵥ (Γ o *ᵥ c) + star c ⬝ᵥ ((Γ u - Γ o) *ᵥ c) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
      ring
    have h4 : |(star c ⬝ᵥ ((Γ u - Γ o) *ᵥ c)).re| ≤ N * N * ε * ‖c‖ ^ 2 :=
      (Complex.abs_re_le_norm _).trans h2
    have h6 := neg_abs_le (star c ⬝ᵥ ((Γ u - Γ o) *ᵥ c)).re
    have h7 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖c‖)
    rw [h3, Complex.add_re]
    nlinarith
  have hz : core.inner (0 : Fin g → ℂ) 0 = 0 := by
    have h := core.smul_left 0 0 0
    simpa using h
  let B := Fintype.linearCombination ℂ (b u)
  have hinj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc0
    by_contra hne
    have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hne
    have h1 := hlow c
    have hs : ∑ i, c i • b u i = 0 := by
      rw [Fintype.linearCombination_apply] at hc0
      exact hc0
    rw [hid c, hs, hz, Complex.zero_re] at h1
    have : 0 < δ / 2 * ‖c‖ ^ 2 := by positivity
    linarith
  obtain ⟨c, hcx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hNg).1 hinj x
  have hcx' : ∑ i, c i • b u i = x := by
    rw [Fintype.linearCombination_apply] at hcx
    exact hcx
  have hxc : ‖x‖ ≤ Mb * ‖c‖ := by
    rw [← hcx']
    calc ‖∑ i, c i • b u i‖ ≤ ∑ i, ‖c i • b u i‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖c‖ * (‖b o i‖ + 1) := Finset.sum_le_sum fun i _ => by
          rw [norm_smul]
          exact mul_le_mul (norm_le_pi_norm c i) (hbu i).le (norm_nonneg _) (norm_nonneg _)
      _ = Mb * ‖c‖ := by rw [← Finset.mul_sum, hMb_def]; ring
  have hsum : ∑ i, ‖x i‖ ^ 2 ≤ g * ‖x‖ ^ 2 := by
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin g, ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
      _ = g * ‖x‖ ^ 2 := by simp
  have hre := hlow c
  rw [hid c, hcx'] at hre
  have hg0 : (0 : ℝ) ≤ g := by positivity
  calc ∑ i, ‖x i‖ ^ 2 ≤ g * ‖x‖ ^ 2 := hsum
    _ ≤ g * (Mb * ‖c‖) ^ 2 := by gcongr
    _ ≤ (g * Mb ^ 2 + 1) * ‖c‖ ^ 2 := by nlinarith [sq_nonneg ‖c‖]
    _ = (g * Mb ^ 2 + 1) * (2 / δ) * (δ / 2 * ‖c‖ ^ 2) := by field_simp
    _ ≤ (g * Mb ^ 2 + 1) * (2 / δ) * (core.inner x x).re := by gcongr
end PositivityTheory.Xgn.QuotientUniformizationLower
