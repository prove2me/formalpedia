-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RiemannLimit.at_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:36:51.312934+00:00
-- url     : https://prove2.me/submissions/ce3e51c2-2b9c-454d-a481-c793a6e87064

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_49.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ImLowerOnKernel
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular
import Definitions.hex_42.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SymplecticPolydiscPeriodBasisStatement
import Definitions.hex_5e.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SiegelLimitImagBoundStatement
import Definitions.hex_a5.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLatticeStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Theorems.hex_e9.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_cst_add
import Theorems.hex_64.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_cst_zero
import Theorems.hex_96.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_cst_mulVec
import Theorems.hex_1e.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_uCo_mk
import Theorems.hex_7e.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_vCo_mk
import Theorems.hex_1a.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_eq_of_coords
import Theorems.hex_35.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_form_coords
import Theorems.hex_12.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_tendsto_inv_transpose
import Theorems.hex_dd.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_unim
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_37.hex_ff.Thm_GlobalTheory_CompanionTheory_ChartBlockLower_im_lower_on_kernel
import Theorems.hex_1d.hex_87.Thm_GlobalTheory_CompanionTheory_ToricBasis_symm_of_posSemidef
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_a4.hex_e0.Thm_GlobalTheory_T_riemann_form_hermitian_lattice
import Theorems.hex_47.hex_08.Thm_GlobalTheory_T_siegel_limit_imag_bound
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RiemannLimit
open GroundTheory.Heights₂.Heights.Regular
namespace GlobalTheory.CompanionTheory.Ar.RiemannLimit
theorem _root_.solution {n a g : ℕ} {Λ : Type} [AddCommGroup Λ] (L : Flat.LogPeriods n a g Λ)
    (bas : Module.Basis (Fin g ⊕ Fin g) ℤ Λ) (A T0 : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ)
    (B : Fin a → Matrix (Fin g) (Fin g) ℤ) (c K ρ : ℝ) (hc : 0 < c) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1)
    (hE : ∀ i j, L.E (bas (.inl i)) (bas (.inl j)) = 0 ∧ L.E (bas (.inr i)) (bas (.inr j)) = 0 ∧
      L.E (bas (.inl i)) (bas (.inr j)) = if i = j then -1 else 0)
    (hAc : ContinuousOn A (Metric.ball 0 1)) (hTc : ContinuousOn T0 (Metric.ball 0 1))
    (hK : 0 ≤ K)
    (hAinv : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) ρ, (A z).det ≠ 0 ∧
      ∀ y : Fin g → ℂ, ∑ i, ‖y i‖ ^ 2 ≤ K * ∑ i, ‖((A z)ᵀ *ᵥ y) i‖ ^ 2)
    (hB : ∀ j, ((B j).map (fun x : ℤ => (x : ℝ))).PosSemidef)
    (hY : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) ρ, ∀ l : Fin a → ℂ,
      (∀ j, Complex.exp (l j) = z (Fin.castLE L.a_le j)) →
      ((T0 z + ∑ j, (l j / (2 * Real.pi * Complex.I)) • (B j).map (fun x : ℤ => (x : ℂ))).map
        Complex.im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef)
    (hsym : ∀ w ∈ logCover L.a_le, (T0 (expCover a w) + ∑ j, (w (Fin.castLE L.a_le j) /
      (2 * Real.pi * Complex.I)) • (B j).map (fun x : ℤ => (x : ℂ)))ᵀ =
      T0 (expCover a w) + ∑ j, (w (Fin.castLE L.a_le j) /
      (2 * Real.pi * Complex.I)) • (B j).map (fun x : ℤ => (x : ℂ)))
    (hP : ∀ w ∈ logCover L.a_le, ∀ x, L.P w x = (A (expCover a w))ᵀ *ᵥ (cst (uCo bas x) +
      (T0 (expCover a w) + ∑ j, (w (Fin.castLE L.a_le j) / (2 * Real.pi * Complex.I)) •
        (B j).map (fun x : ℤ => (x : ℂ))) *ᵥ cst (vCo bas x)))
    (z : Fin n → ℂ) (hz : z ∈ Metric.ball (0 : Fin n → ℂ) ρ) :
    ∃ (ws : ℕ → Fin n → ℂ) (W : Submodule ℤ Λ) (per : W →+ (Fin g → ℂ)), (∀ m, ws m ∈ logCover L.a_le) ∧ Tendsto (fun m => expCover a (ws m)) atTop (𝓝 z) ∧ (∀ x : W, Tendsto (fun m => L.P (ws m) x) atTop (𝓝 (per x))) ∧ (∀ (x : ℕ → Λ) (p : Fin g → ℂ), Tendsto (fun m => L.P (ws m) (x m)) atTop (𝓝 p) → ∃ x₀ : W, p = per x₀ ∧ ∀ᶠ m in atTop, x m = x₀) ∧ (∀ φ : W →+ ℤ, (∀ x : W, (∀ x' : W, L.E x x' = 0) → φ x = 0) → ∃ x₀ : W, ∀ x : W, φ x = L.E x₀ x) ∧ ∀ Hb : Matrix (Fin g) (Fin g) ℂ, Hb.IsHermitian → (∀ x x' : W, (per x ⬝ᵥ Hb *ᵥ star (per x')).im = L.E x x') → (∀ x : W, (∀ x' : W, L.E x x' = 0) → Hb *ᵥ star (per x) = 0) → ∀ v : Fin g → ℂ, 0 ≤ (v ⬝ᵥ Hb *ᵥ star v).re ∧ (v ⬝ᵥ Hb *ᵥ star v).re ≤ (c⁻¹ * K) * ∑ i, ‖v i‖ ^ 2 ∧ ((v ⬝ᵥ Hb *ᵥ star v).re = 0 → v ∈ Submodule.span ℂ {p | ∃ x : W, (∀ x' : W, L.E x x' = 0) ∧ p = per x}) := by
  classical
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hzk : ∀ k, ‖z k‖ < ρ := fun k =>
    lt_of_le_of_lt (norm_le_pi_norm z k) (by simpa [dist_zero_right] using hz)
  have hzball : z ∈ Metric.ball (0 : Fin n → ℂ) 1 := Metric.ball_subset_ball hρ hz
  set cj : Fin a → Fin n := Fin.castLE L.a_le with hcj
  set l : Fin a → ℂ := fun j => if z (cj j) = 0 then 0 else Complex.log (z (cj j)) with hl
  set Bs : Matrix (Fin g) (Fin g) ℤ := ∑ j, if z (cj j) = 0 then B j else 0 with hBs
  set r : ℕ → ℝ := fun m => ρ⁻¹ + m with hr
  set t : ℕ → ℂ := fun m => ((r m / (2 * Real.pi) : ℝ) : ℂ) * Complex.I with ht
  set ws : ℕ → Fin n → ℂ := fun m k =>
    if k.val < a then (if z k = 0 then -(r m : ℂ) else Complex.log (z k)) else z k with hws
  set σf : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun z' =>
    T0 z' + ∑ j, (l j / (2 * Real.pi * Complex.I)) • (B j).map (fun x : ℤ => (x : ℂ)) with hσf
  have hrpos : ∀ m, 0 < r m := fun m => by
    have : 0 < ρ⁻¹ := inv_pos.2 hρ0
    have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    simp only [hr]; linarith
  have hexpr : ∀ m, Real.exp (-(r m)) < ρ := by
    intro m
    have h1 : r m + 1 ≤ Real.exp (r m) := Real.add_one_le_exp _
    have h3 : ρ⁻¹ ≤ r m := by
      have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      simp only [hr]; linarith
    rw [Real.exp_neg]
    have h4 : ρ⁻¹ < Real.exp (r m) := by linarith
    exact inv_lt_of_inv_lt₀ hρ0 h4

  have hws_mem : ∀ m, ws m ∈ logCover L.a_le := by
    intro m
    refine ⟨fun i => ?_, fun k hk => ?_⟩
    · have hi : (Fin.castLE L.a_le i).val < a := i.2
      simp only [hws, hi, if_true]
      by_cases h0 : z (Fin.castLE L.a_le i) = 0
      · simp [h0, hrpos m]
      · simp only [h0, if_false, Complex.log_re]
        exact Real.log_neg (norm_pos_iff.2 h0) ((hzk _).trans_le hρ)
    · have hk' : ¬ k.val < a := not_lt.2 hk
      simp only [hws, hk', if_false]
      exact (hzk k).trans_le hρ
  set zs : ℕ → Fin n → ℂ := fun m => expCover a (ws m) with hzs
  have hzs_k : ∀ m k, zs m k = if k.val < a ∧ z k = 0 then ((Real.exp (-(r m)) : ℝ) : ℂ) else z k := by
    intro m k
    simp only [hzs, expCover, hws]
    by_cases hk : k.val < a
    · by_cases h0 : z k = 0
      · simp [hk, h0]
      · simp [hk, h0, Complex.exp_log h0]
    · simp [hk]
  have hzs_ball : ∀ m, zs m ∈ Metric.ball (0 : Fin n → ℂ) ρ := by
    intro m
    rw [mem_ball_zero_iff, pi_norm_lt_iff hρ0]
    intro k
    rw [hzs_k]
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; exact hexpr m
    · exact hzk k
  have hrtop : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hzs_lim : Tendsto zs atTop (𝓝 z) := by
    rw [tendsto_pi_nhds]
    intro k
    simp only [hzs_k]
    by_cases h : k.val < a ∧ z k = 0
    · simp only [h, and_self, if_true]
      have h1 : Tendsto (fun m => Real.exp (-(r m))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hrtop)
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
      simpa only [Function.comp_def, Complex.ofReal_zero] using h2
    · simp only [h, if_false]
      exact tendsto_const_nhds
  have hlexp : ∀ j, z (cj j) ≠ 0 → Complex.exp (l j) = z (cj j) := by
    intro j hj
    simp only [hl, hj, if_false]
    exact Complex.exp_log hj
  have hl0 : ∀ j, z (cj j) = 0 → l j = 0 := by
    intro j hj
    simp only [hl, hj, if_true]
  have hBsR : Bs.map (fun x : ℤ => (x : ℝ)) =
      ∑ j, if z (cj j) = 0 then (B j).map (fun x : ℤ => (x : ℝ)) else 0 := by
    ext p q
    simp only [hBs, Matrix.map_apply, Matrix.sum_apply]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hBsC : Bs.map (fun x : ℤ => (x : ℂ)) =
      ∑ j, if z (cj j) = 0 then (B j).map (fun x : ℤ => (x : ℂ)) else 0 := by
    ext p q
    simp only [hBs, Matrix.map_apply, Matrix.sum_apply]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hBsPSD : (Bs.map (fun x : ℤ => (x : ℝ))).PosSemidef := by
    rw [hBsR]
    refine posSemidef_sum _ fun j _ => ?_
    split_ifs
    · exact hB j
    · exact PosSemidef.zero
  have hBsT : Bsᵀ = Bs := GlobalTheory.CompanionTheory.ToricBasis.symm_of_posSemidef hBsPSD
  have hker_each : ∀ v : Fin g → ℝ, Bs.map (fun x : ℤ => (x : ℝ)) *ᵥ v = 0 →
      ∀ j, z (cj j) = 0 → (B j).map (fun x : ℤ => (x : ℝ)) *ᵥ v = 0 := by
    intro v hv j hj
    have h0 : v ⬝ᵥ (Bs.map (fun x : ℤ => (x : ℝ)) *ᵥ v) = 0 := by rw [hv]; simp
    rw [hBsR, Matrix.sum_mulVec, dotProduct_sum] at h0
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ v ⬝ᵥ ((if z (cj i) = 0 then
        (B i).map (fun x : ℤ => (x : ℝ)) else 0) *ᵥ v) := by
      intro i _
      split_ifs
      · simpa using (hB i).dotProduct_mulVec_nonneg v
      · simp
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 j (Finset.mem_univ j)
    rw [if_pos hj] at h1
    exact ((hB j).dotProduct_mulVec_zero_iff v).1 (by simpa using h1)
  have htm : ∀ m, (-(r m : ℂ)) / (2 * Real.pi * Complex.I) = t m := by
    intro m
    rw [div_eq_iff h2pi]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [ht]
    push_cast
    field_simp
    simp
  have hdecomp : ∀ m, T0 (zs m) + ∑ j, (ws m (cj j) / (2 * Real.pi * Complex.I)) •
      (B j).map (fun x : ℤ => (x : ℂ)) = σf (zs m) + t m • Bs.map (fun x : ℤ => (x : ℂ)) := by
    intro m
    simp only [hσf]
    rw [add_assoc, hBsC, Finset.smul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (cj j).val < a := j.2
    by_cases h : z (cj j) = 0
    · simp only [hws, hj, if_true, h, hl, htm m]
      simp
    · simp only [hws, hj, if_true, h, hl, if_false]
      simp
  have hlower : ∀ v : Fin g → ℝ, Bs.map (fun x : ℤ => (x : ℝ)) *ᵥ v = 0 →
      c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((σf z).map Complex.im) *ᵥ v) := fun v hv =>
    GlobalTheory.CompanionTheory.ChartBlockLower.im_lower_on_kernel n a g L.a_le (Metric.ball 0 ρ) T0 B c
      Metric.isOpen_ball (hTc.mono (Metric.ball_subset_ball hρ)) hB hc hY z hz l hlexp hl0 v
      (fun j hj => hker_each v hv j hj)
  have hT0lim : Tendsto (fun m => T0 (zs m)) atTop (𝓝 (T0 z)) :=
    ((hTc.continuousAt (Metric.isOpen_ball.mem_nhds hzball)).tendsto).comp hzs_lim
  have hAlim : Tendsto (fun m => A (zs m)) atTop (𝓝 (A z)) :=
    ((hAc.continuousAt (Metric.isOpen_ball.mem_nhds hzball)).tendsto).comp hzs_lim
  have hσlim : Tendsto (fun m => σf (zs m)) atTop (𝓝 (σf z)) :=
    hT0lim.add tendsto_const_nhds
  have hσsym : (σf z)ᵀ = σf z := by
    have each : ∀ m, (σf (zs m))ᵀ = σf (zs m) := by
      intro m
      have h1 := hsym (ws m) (hws_mem m)
      have h2 := hdecomp m
      simp only [hzs] at h2
      rw [h2] at h1
      have h3 : (Bs.map (fun x : ℤ => (x : ℂ)))ᵀ = Bs.map (fun x : ℤ => (x : ℂ)) := by
        rw [← Matrix.transpose_map, hBsT]
      rw [Matrix.transpose_add, Matrix.transpose_smul, h3] at h1
      exact add_right_cancel h1
    have hc1 : Continuous (fun N : Matrix (Fin g) (Fin g) ℂ => Nᵀ) := continuous_id.matrix_transpose
    exact tendsto_nhds_unique ((hc1.tendsto _).comp hσlim)
      (hσlim.congr fun m => (each m).symm)
  have hPm : ∀ m x, L.P (ws m) x = (A (zs m))ᵀ *ᵥ (cst (uCo bas x) +
      (σf (zs m) + t m • Bs.map (fun x : ℤ => (x : ℂ))) *ᵥ cst (vCo bas x)) := by
    intro m x
    rw [← hdecomp m]
    exact hP _ (hws_mem m) x
  set W : Submodule ℤ Λ := LinearMap.ker (Bs.mulVecLin ∘ₗ vCo bas) with hW
  have hWmem : ∀ x, x ∈ W ↔ Bs *ᵥ vCo bas x = 0 := by
    intro x
    simp [hW, LinearMap.mem_ker]
  set perF : Λ → Fin g → ℂ := fun x => (A z)ᵀ *ᵥ (cst (uCo bas x) + σf z *ᵥ cst (vCo bas x)) with hperF
  have hperF_add : ∀ x y, perF (x + y) = perF x + perF y := by
    intro x y
    simp only [hperF, map_add, cst_add, mulVec_add]
    abel_nf
  set per : W →+ (Fin g → ℂ) := AddMonoidHom.mk' (fun x => perF x) (fun x y => hperF_add x y) with hper
  have hper_apply : ∀ x : W, per x = perF x := fun x => rfl
  have hmk : ∀ (u v : Fin g → ℤ), Bs *ᵥ v = 0 → mk bas u v ∈ W := by
    intro u v hv
    rw [hWmem, vCo_mk]; exact hv
  have halt := L.alt
  have hform := form_coords bas L.E hE halt

  have hrad : ∀ u : Fin g → ℤ, (∀ v : Fin g → ℤ, Bs *ᵥ v = 0 → u ⬝ᵥ v = 0) →
      ∀ x' : W, L.E (mk bas u 0) x' = 0 := by
    intro u hu x'
    rw [hform, vCo_mk, uCo_mk, hu _ ((hWmem _).1 x'.2)]
    simp
  refine ⟨ws, W, per, hws_mem, hzs_lim, ?_, ?_, ?_, ?_⟩
  ·
    intro x
    have hx : Bs *ᵥ vCo bas x = 0 := (hWmem _).1 x.2
    have e : ∀ m, L.P (ws m) x = (A (zs m))ᵀ *ᵥ (cst (uCo bas x) + σf (zs m) *ᵥ cst (vCo bas x)) := by
      intro m
      rw [hPm, Matrix.add_mulVec, Matrix.smul_mulVec, cst_mulVec, hx, cst_zero, smul_zero, add_zero]
    have hcts : Continuous (fun p : Matrix (Fin g) (Fin g) ℂ × Matrix (Fin g) (Fin g) ℂ =>
        p.1ᵀ *ᵥ (cst (uCo bas x) + p.2 *ᵥ cst (vCo bas x))) :=
      (continuous_fst.matrix_transpose).matrix_mulVec
        (continuous_const.add (continuous_snd.matrix_mulVec continuous_const))
    have := (hcts.tendsto (A z, σf z)).comp (hAlim.prodMk_nhds hσlim)
    exact this.congr fun m => (e m).symm
  ·
    intro x p hp
    have hdetz : (A z).det ≠ 0 := (hAinv z hz).1
    have hdetm : ∀ m, ((A (zs m))ᵀ).det ≠ 0 := fun m => by
      rw [det_transpose]; exact (hAinv _ (hzs_ball m)).1
    have hinv := tendsto_inv_transpose hAlim hdetz
    have hy := (((continuous_fst.matrix_mulVec continuous_snd :
      Continuous fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => q.1 *ᵥ q.2)).tendsto
        (((A z)ᵀ)⁻¹, p)).comp (hinv.prodMk_nhds hp)
    have hyeq : ∀ m, ((A (zs m))ᵀ)⁻¹ *ᵥ L.P (ws m) (x m) = cst (uCo bas (x m)) +
        (σf (zs m) + t m • Bs.map (fun x : ℤ => (x : ℂ))) *ᵥ cst (vCo bas (x m)) := by
      intro m
      rw [hPm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit (hdetm m)), Matrix.one_mulVec]
    have hy' : Tendsto (fun m => (fun k => ((uCo bas (x m) k : ℤ) : ℂ)) +
        (σf (zs m) + t m • Bs.map (fun x : ℤ => (x : ℂ))) *ᵥ (fun k => ((vCo bas (x m) k : ℤ) : ℂ)))
        atTop (𝓝 (((A z)ᵀ)⁻¹ *ᵥ p)) := hy.congr fun m => hyeq m
    have him : Tendsto (fun m => (t m).im) atTop atTop := by
      have h1 : ∀ m, (t m).im = r m / (2 * Real.pi) := fun m => by simp only [ht, Complex.mul_I_im, Complex.ofReal_re]
      simp only [h1]
      exact hrtop.atTop_div_const (by positivity)
    have hYm : ∀ m, ((σf (zs m) + t m • Bs.map (fun x : ℤ => (x : ℂ))).map Complex.im -
        c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
      intro m
      rw [← hdecomp m]
      refine hY _ (hzs_ball m) (fun j => ws m (cj j)) fun j => ?_
      have hj : (cj j).val < a := j.2
      simp [hzs, expCover, hj]
    obtain ⟨u, v, hv, hyv, hev⟩ := GlobalTheory.T.siegel_limit_imag_bound g Bs (σf z) (fun m => σf (zs m))
      (fun m => σf (zs m) + t m • Bs.map (fun x : ℤ => (x : ℂ))) t c (fun m => uCo bas (x m))
      (fun m => vCo bas (x m)) _ hc hσlim him (fun _ => rfl) hYm hlower hy'
    refine ⟨⟨mk bas u v, hmk u v hv⟩, ?_, ?_⟩
    · rw [hper_apply]
      simp only [hperF, uCo_mk, vCo_mk]
      have : cst u + σf z *ᵥ cst v = ((A z)ᵀ)⁻¹ *ᵥ p := hyv.symm
      rw [this, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (Ne.isUnit (by rw [det_transpose]; exact hdetz)), Matrix.one_mulVec]
    · filter_upwards [hev] with m hm
      refine eq_of_coords bas ?_ ?_
      · rw [hm.1]; exact (uCo_mk bas u v).symm
      · rw [hm.2]; exact (vCo_mk bas u v).symm
  ·
    intro φ hφ
    let i₁ : (Fin g → ℤ) →+ W := AddMonoidHom.mk' (fun u => ⟨mk bas u 0, hmk u 0 (by simp)⟩) (by
      intro u u'
      refine Subtype.ext (eq_of_coords bas ?_ ?_)
      · simp [uCo_mk]
      · simp [vCo_mk])
    let i₂ : LinearMap.ker Bs.mulVecLin →+ W := AddMonoidHom.mk'
      (fun k => ⟨mk bas 0 k, hmk 0 k (by simpa only [Matrix.mulVecLin_apply] using LinearMap.mem_ker.1 k.2)⟩) (by
      intro k k'
      refine Subtype.ext (eq_of_coords bas ?_ ?_)
      · simp [uCo_mk]
      · simp [vCo_mk])
    obtain ⟨p, q, hp, h1, h2⟩ := unim g Bs hBsT (φ.comp i₁) (φ.comp i₂) (fun u hu =>
      hφ _ (fun x' => hrad u hu x'))
    refine ⟨⟨mk bas (-q) p, hmk _ _ hp⟩, fun x => ?_⟩
    have hxs : x = i₁ (uCo bas x) + i₂ ⟨vCo bas x, by simpa using (hWmem _).1 x.2⟩ := by
      refine Subtype.ext (eq_of_coords bas ?_ ?_)
      · simp [i₁, i₂, uCo_mk]
      · simp [i₁, i₂, vCo_mk]
    have e1 := h1 (uCo bas x)
    have e2 := h2 ⟨vCo bas x, by simpa using (hWmem _).1 x.2⟩
    simp only [AddMonoidHom.comp_apply] at e1 e2
    conv_lhs => rw [hxs]
    rw [map_add, e1, e2, hform, vCo_mk, uCo_mk, dotProduct_comm (uCo bas x) p]
    simp
  ·
    intro Hb hHb hIm hKill v
    have hdetz : (A z).det ≠ 0 := (hAinv z hz).1
    have hunit : IsUnit ((A z)ᵀ).det := Ne.isUnit (by rw [det_transpose]; exact hdetz)
    set G : Matrix (Fin g) (Fin g) ℂ := A z * Hb * (A z)ᴴ with hG
    have hGh : G.IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose (A z) hHb
    have hconj : ∀ y y' : Fin g → ℂ, ((A z)ᵀ *ᵥ y) ⬝ᵥ Hb *ᵥ star ((A z)ᵀ *ᵥ y') = y ⬝ᵥ G *ᵥ star y' := by
      intro y y'
      rw [Matrix.mulVec_transpose, Matrix.mulVec_transpose, Matrix.star_vecMul,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hrel : ∀ u u' v v' : Fin g → ℤ, Bs *ᵥ v = 0 → Bs *ᵥ v' = 0 →
        (((fun k => (u k : ℂ)) + σf z *ᵥ (fun k => (v k : ℂ))) ⬝ᵥ G *ᵥ
          star ((fun k => (u' k : ℂ)) + σf z *ᵥ (fun k => (v' k : ℂ)))).im =
          ((v ⬝ᵥ u' - u ⬝ᵥ v' : ℤ) : ℝ) := by
      intro u u' v v' hv hv'
      have h1 := hIm ⟨mk bas u v, hmk u v hv⟩ ⟨mk bas u' v', hmk u' v' hv'⟩
      rw [hper_apply, hper_apply] at h1
      simp only [hperF, uCo_mk, vCo_mk, hconj] at h1
      rw [hform] at h1
      simp only [vCo_mk, uCo_mk] at h1
      exact h1
    have hkerG : ∀ u : Fin g → ℤ, (∀ v : Fin g → ℤ, Bs *ᵥ v = 0 → u ⬝ᵥ v = 0) →
        G *ᵥ (fun k => (u k : ℂ)) = 0 := by
      intro u hu
      have h1 := hKill ⟨mk bas u 0, hmk u 0 (by simp)⟩ (fun x' => hrad u hu x')
      rw [hper_apply] at h1
      simp only [hperF, uCo_mk, vCo_mk, cst_zero, mulVec_zero, add_zero] at h1
      have h2 : star ((A z)ᵀ *ᵥ cst u) = (A z)ᴴ *ᵥ cst u := by
        funext i
        simp [cst, mulVec, dotProduct, Matrix.conjTranspose_apply, map_sum]
      rw [h2] at h1
      rw [hG, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h3 : Hb *ᵥ ((A z)ᴴ *ᵥ (fun k => (u k : ℂ))) = 0 := h1
      rw [h3, mulVec_zero]
    set y : Fin g → ℂ := ((A z)ᵀ)⁻¹ *ᵥ v with hy
    have hvy : (A z)ᵀ *ᵥ y = v := by
      rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    obtain ⟨f1, f2, f3⟩ := GlobalTheory.T.riemann_form_hermitian_lattice g Bs (σf z) G c hc hBsPSD hσsym hlower hGh hrel hkerG y
    have hval : v ⬝ᵥ Hb *ᵥ star v = y ⬝ᵥ G *ᵥ star y := by
      rw [← hconj, hvy]
    rw [hval]
    refine ⟨f1, ?_, fun h0 => ?_⟩
    · refine f2.trans ?_
      have h1 := (hAinv z hz).2 y
      rw [hvy] at h1
      rw [_root_.mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc.le)
    · have h1 := f3 h0
      rw [← hvy]
      have h2 := Submodule.mem_map_of_mem (f := ((A z)ᵀ).mulVecLin) h1
      rw [Submodule.map_span] at h2
      refine Submodule.span_mono ?_ h2
      rintro _ ⟨p, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨⟨mk bas u 0, hmk u 0 (by simp)⟩, fun x' => hrad u hu x', ?_⟩
      rw [hper_apply]
      simp only [hperF, uCo_mk, vCo_mk, cst_zero, mulVec_zero, add_zero]
      rfl
end GlobalTheory.CompanionTheory.Ar.RiemannLimit
