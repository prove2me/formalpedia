-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.root_origin_weight_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:58:01.295162+00:00
-- url     : https://prove2.me/submissions/41a11458-62f5-422d-a2e7-8689dd47a9b3

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
import Definitions.hex_26.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GenericComplexPoint
import Definitions.hex_19.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightIdentityStatement
import Definitions.hex_f0.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginDegreeCountStatement
import Definitions.hex_2b.hex_38.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginDegreeCountAltBis
import Definitions.hex_7c.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightComparisonStatement
import Definitions.hex_c7.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightComparisonShiftStatement
import Definitions.hex_0f.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginMultiplicityBoundStatement
import Definitions.hex_e6.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalMultihomogQuotientExistsStatement
import Definitions.hex_5d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginWeightFree
import Theorems.hex_68.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Small_Free_regular_bound
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_84.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Small_Fund_aeval_eq_zero_of_mem
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_Small_Fund_aeval_scale
import Theorems.hex_06.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Small_Fund_fundCo_smul
import Theorems.hex_07.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_Small_Fund_fundCo_sub
import Theorems.hex_fd.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_Small_Fund_hasVal_scale
import Theorems.hex_59.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_Small_Fund_isMultiHomog_mul
import Theorems.hex_b3.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_Small_Fund_isSmoothHerm_comb
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_02.hex_cc.Thm_GlobalTheory_T_local_multihomog_quotient_exists
import Theorems.hex_33.hex_5e.Thm_GlobalTheory_T_root_origin_degree_count
import Theorems.hex_eb.hex_62.Thm_GlobalTheory_T_root_origin_degree_count_alt
import Theorems.hex_e8.hex_2a.Thm_GlobalTheory_T_root_origin_multiplicity_bound
import Theorems.hex_83.hex_f7.Thm_GlobalTheory_T_root_origin_weight_comparison
import Theorems.hex_f9.hex_27.Thm_GlobalTheory_T_root_origin_weight_comparison_shift
import Theorems.hex_a0.hex_d2.Thm_GlobalTheory_T_root_origin_weight_identity
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_bf.hex_30.Thm_MultiProjectiveCoordinates_Val_aeval_scale
import Theorems.hex_00.hex_84.Thm_MultiProjectiveCoordinates_Val_homog
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_02.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_mcPts_not_mem_mcPts_dd9f6b21ff26
import Theorems.hex_f4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_mul_92fa4aba8533
import Theorems.hex_21.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_mul_0d39b8f19b1f
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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



set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Small.Fund
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small
namespace GlobalTheory.CompanionTheory.Ar.Small
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (RM : RootModel (CMType H) (D.p + D.q)) (Sys : PB.AnSys (dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))) (Fx : FixedData Y Sys) (Or : RootOrigin Y S RM Fx) (lam nu : Wt (CMType H) (D.p + D.q)) (n' : Option (RootIx D) → ℤ), (∀ r, (Fx.n r : ℝ) = (Fx.kA * Fx.q' : ℕ) * nu r.1 r.2) → (∀ j, (n' j : ℝ) = RM.coef lam 0 j) → ∃ (q₀ : ℕ) (n₀ : Option (RootIx D) → ℤ) (ε : RM.Ω) (u : MRing RM.ι) (C s₀ : ℝ), 0 < q₀ ∧ (∀ j, (n₀ j : ℝ) = q₀ * RM.coef nu (-1) j) ∧ ε ≠ 0 ∧ ε ∈ chartLatNm RM.y (combLine (RM.line 1) n₀).a 1 ∧ IsFormOff (mCoordIdeal RM.y) u ∧ 0 ≤ C ∧ 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ z ∈ mcPts (mCoordIdeal RM.y), aeval z u ≠ 0 → ∀ x : ℂ, HasVal RM.y (combLine (RM.line 1) n₀).a ε z x → x ≠ 0 → s / q₀ * Real.log ‖x‖ + RM.weight (scale s) (lam - s • nu) s z ≤ C * s + Real.log (∏ r, (Or.sing r).h z ^ n' (some r)) := by
  intro E _ _ _ H D l Xo c O _ β Y S RM Sys Fx Or lam nu n' hn hn'
  obtain ⟨n₀, N₀, hn₀, hN₀, hε0, hεm⟩ := GlobalTheory.T.root_origin_weight_identity E H D l Xo c O β Y S RM Sys Fx Or nu hn
  have hkA : RM.kA = Fx.kA := Or.kA_eq
  have hk0 : 0 < Fx.kA := hkA ▸ RM.kA_pos
  have hq0 : 0 < Fx.kA * Fx.q' := Nat.mul_pos hk0 Fx.q'_pos
  have hq0R : (0 : ℝ) < ((Fx.kA * Fx.q' : ℕ) : ℝ) := by exact_mod_cast hq0
  have hkR : (Fx.kA : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hns : ∀ r, n₀ (some r) = -Fx.n r := by
    intro r
    have h1 := hn₀ (some r)
    have h2 := hn r
    have : (n₀ (some r) : ℝ) = ((-Fx.n r : ℤ) : ℝ) := by
      rw [h1]
      push_cast at h2 ⊢
      rw [h2]
      simp [RootModel.coef]
    exact_mod_cast this
  have hnn : n₀ none = -(Fx.q' : ℤ) := by
    have h1 := hn₀ none
    have : (n₀ none : ℝ) = ((-(Fx.q' : ℤ) : ℤ) : ℝ) := by
      rw [h1]
      simp only [RootModel.coef, hkA]
      push_cast
      field_simp
    exact_mod_cast this
  set ε : RM.Ω := (N₀ : RM.Ω) * Or.g Fx.sE * ∏ r, Or.e r ^ Fx.n r with hε

  let m : Option (RootIx D) → ℤ := fun o => o.elim (-(Fx.q' : ℤ)) fun r =>
    Fx.n r - if h : (r.2 : ℕ) + 1 < D.p + D.q then Fx.n (r.1, ⟨r.2 + 1, h⟩) else 0
  have hm : ∀ r : RootIx D, (m (some r) : ℝ) = (Fx.kA * Fx.q' : ℕ) * fundCo (nu r.1) r.2 := by
    intro r
    simp only [m, Option.elim, fundCo]
    split_ifs with h
    · push_cast
      have e1 := hn r
      have e2 := hn (r.1, ⟨r.2 + 1, h⟩)
      push_cast at e1 e2
      rw [e1, e2]
      ring
    · have e1 := hn r
      push_cast at e1 ⊢
      rw [e1]
      ring
  have hmn : m none = -(Fx.q' : ℤ) := rfl
  set Eh : HermLine RM.ι := combLine Or.Re.ref m with hEh
  have hEa : Eh.a = (combLine (RM.line 1) n₀).a := GlobalTheory.T.root_origin_multiplicity_bound E H D l Xo c O β Y S RM Sys Fx Or nu n₀ m hn hns hnn hm hmn
  have hEs : IsSmoothHerm Eh := isSmoothHerm_comb Or.Re.ref_smooth m
  have hrep := GlobalTheory.T.root_origin_degree_count E H D l Xo c O β Y S RM Sys Fx Or n₀ N₀ hns hnn hε0
  have hbd := GlobalTheory.T.root_origin_degree_count_alt E H D l Xo c O β Y S RM Sys Fx Or n₀ N₀ hns hnn hε0
  obtain ⟨δ, C₁, hδ, hdec⟩ := GlobalTheory.T.local_multihomog_quotient_exists RM.K RM.ι RM.Ω RM.y Or.Re.J _ Or.Re.R _ Sys Or.Re.π Or.Re.holo Eh hEs ε
    (fun x => by
      obtain ⟨dg, dh, G, Hf, h1, h2, h3, h4, -, h6⟩ := hrep _ (Or.Re.R.mem x x (Or.Re.R.mem_U x))
      exact ⟨dg, dh, G, Hf, h1, h2, by rw [hEa]; exact h3, h4, h6⟩)
    (fun x dg dh G Hf h1 h2 h3 h4 h5 h6 => hbd x dg dh G Hf h1 h2 (by rw [hEa] at h3; exact h3) h4 h5 h6)

  obtain ⟨z₀, hz₀, hz₀J⟩ := GroundTheory.Heights₂.Heights.HilbertSamuel.exists_mcPts_not_mem_mcPts Or.Re.arith Or.Re.R.nondeg
  obtain ⟨dg₁, dh₁, G₁, H₁, hG₁, hH₁, hd₁, hy₁, hy₁', hz₁⟩ := hrep z₀ hz₀
  obtain ⟨T, hT, hJT⟩ := Or.Re.R.homog
  obtain ⟨f, hfT, hfP⟩ : ∃ f ∈ T, f ∉ RM.P := by
    by_contra hc
    push_neg at hc
    exact Or.Re.R.nondeg (hJT ▸ Ideal.span_le.2 hc)
  obtain ⟨df, hf⟩ := hT f hfT
  have hfJ : f ∈ Or.Re.J := hJT ▸ Ideal.subset_span hfT
  have hPprime : (mCoordIdeal RM.y).IsPrime := RingHom.ker_isPrime _
  have hG₁P : G₁ ∉ mCoordIdeal RM.y := fun h => by
    have := aeval_eq_zero_of_mem RM.y h
    rw [hy₁] at this
    exact (mul_ne_zero hε0 hy₁') this
  have hH₁P : H₁ ∉ mCoordIdeal RM.y := fun h => hy₁' (aeval_eq_zero_of_mem RM.y h)
  have hu : IsFormOff (mCoordIdeal RM.y) (f * (G₁ * H₁)) := by
    refine ⟨⟨_, isMultiHomog_mul hf (isMultiHomog_mul hG₁ hH₁)⟩, fun h => ?_⟩
    rcases hPprime.mem_or_mem h with h | h
    · exact hfP h
    · rcases hPprime.mem_or_mem h with h | h
      · exact hG₁P h
      · exact hH₁P h

  let nA : Option (RootIx D) → ℝ := fun o => o.elim 0 fun r => fundCo (nu r.1) r.2
  let lE : Sys.X → ℝ := fun y => -(δ / ((Fx.kA * Fx.q' : ℕ) : ℝ)) * rW Sys.L Sys.s y + C₁ / ((Fx.kA * Fx.q' : ℕ) : ℝ)
  let abelian₂ : ℝ := ∑ r : RootIx D, (|fundCo (lam r.1) r.2| + |fundCo (nu r.1) r.2|)
  have ht₀ : 0 < Sys.t₀ := (Sys.reg none).1
  obtain ⟨C', s₁, hs₁, hA⟩ := Free.regular_bound Sys nA lE (δ / ((Fx.kA * Fx.q' : ℕ) : ℝ)) (C₁ / ((Fx.kA * Fx.q' : ℕ) : ℝ)) abelian₂
    (div_pos hδ hq0R) ht₀ (fun y _ => le_refl _)

  set L₀ := -Real.log Sys.t₀ with hL₀
  refine ⟨Fx.kA * Fx.q', n₀, ε, f * (G₁ * H₁), max C' 0, min s₁ (min 1 (1 / (|L₀| + 1))), hq0, hn₀, hε0, hεm, hu, le_max_right _ _,
    lt_min hs₁ (lt_min one_pos (by positivity)), ?_⟩
  intro s hs hsle z hz huz v hv hv0
  have hsA : s ≤ s₁ := hsle.trans (min_le_left _ _)
  have hsC : s ≤ 1 := hsle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsD : s ≤ 1 / (|L₀| + 1) := hsle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hscale : scale s ≤ Sys.t₀ := by
    have h1 : L₀ ≤ (s ^ 2)⁻¹ := by
      have h2 : s ^ 2 ≤ 1 / (|L₀| + 1) := by nlinarith
      have h3 : 0 < s ^ 2 := by positivity
      have h4 : |L₀| + 1 ≤ (s ^ 2)⁻¹ := by
        rw [le_inv_comm₀ (by positivity) h3]
        simpa using h2
      linarith [le_abs_self L₀]
    unfold scale
    rw [← Real.exp_log ht₀]
    refine Real.exp_le_exp.2 ?_
    linarith

  simp only [map_mul, mul_ne_zero_iff] at huz
  obtain ⟨hfz, hGz, hHz⟩ := huz
  have hzJ : z ∉ mcPts Or.Re.J := fun hh => hfz (by
    have := hh.2 f hfJ
    rw [eval_map] at this
    rw [aeval_def, algebraMap_int_eq]
    exact this)
  obtain ⟨x, cc, hcc, hx⟩ := Or.Re.R.surj z hz hzJ
  have hGx : aeval (Or.Re.R.lift x x) G₁ ≠ (0 : ℂ) := by
    rw [hx, aeval_scale hG₁]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hcc k)) hGz
  have hHx : aeval (Or.Re.R.lift x x) H₁ ≠ (0 : ℂ) := by
    rw [hx, aeval_scale hH₁]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hcc k)) hHz
  have hπ : Or.Re.π x ∈ Sys.open' := hbd x dg₁ dh₁ G₁ H₁ hG₁ hH₁ hd₁ hy₁ hGx hHx
  have hv' : HasVal RM.y Eh.a ε (Or.Re.R.lift x x) (v * ∏ k, cc k ^ (combLine (RM.line 1) n₀).a k) := by
    rw [hEa, hx]
    exact hasVal_scale cc hcc hv
  have hv'0 : v * ∏ k, cc k ^ (combLine (RM.line 1) n₀).a k ≠ 0 :=
    mul_ne_zero hv0 (Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hcc k))
  have hD := hdec x hπ _ hv' hv'0
  have hO := GlobalTheory.T.root_origin_weight_comparison_shift E H D l Xo c O β Y S RM Sys Fx Or lam nu n' n₀ (Fx.kA * Fx.q') s (scale s) cc z v hq0 hn' hn₀ hcc hz.1 hv0
  rw [← hx] at hO
  have hI := GlobalTheory.T.root_origin_weight_comparison E H D l Xo c O β Y S RM Sys Fx Or lam nu n' s x hn' hscale hπ

  let co : Option (RootIx D) → ℝ := fun o => o.elim 0 fun r => fundCo ((lam - s • nu) r.1) r.2
  have hco : ∀ r : RootIx D, fundCo ((lam - s • nu) r.1) r.2 = fundCo (lam r.1) r.2 - s * fundCo (nu r.1) r.2 := by
    intro r
    have : (lam - s • nu) r.1 = lam r.1 - s • nu r.1 := rfl
    rw [this, fundCo_sub, fundCo_smul]
  have hLam : ∑ o, |co o| ≤ abelian₂ := by
    rw [Fintype.sum_option]
    simp only [co, Option.elim, abs_zero, zero_add]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [hco]
    have h1 : |s * fundCo (nu r.1) r.2| ≤ |fundCo (nu r.1) r.2| := by
      rw [abs_mul, abs_of_pos hs]
      nlinarith [abs_nonneg (fundCo (nu r.1) r.2)]
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith
  have hAe := hA s hs hsA co hLam _ hπ
  rw [Fintype.sum_option, Fintype.sum_option] at hAe
  simp only [co, nA, Option.elim, zero_mul, mul_zero, add_zero, zero_add] at hAe
  have hlog : Real.log (Eh.h (Or.Re.R.lift x x)) = ∑ r : RootIx D, (m (some r) : ℝ) * Real.log ((Or.Re.ref (some r)).h (Or.Re.R.lift x x)) - Fx.q' * Real.log (RM.A.h (Or.Re.R.lift x x)) := by
    have hwb := (Or.Re.R.mem x x (Or.Re.R.mem_U x)).1
    show Real.log (∏ o, (Or.Re.ref o).h (Or.Re.R.lift x x) ^ m o) = _
    rw [Real.log_prod (fun o _ => zpow_ne_zero _ ((Or.Re.ref o).pos _ hwb).ne'), Fintype.sum_option]
    simp only [Real.log_zpow]
    rw [Or.ref_none.2 _ (Or.Re.R.mem x x (Or.Re.R.mem_U x)), hmn]
    push_cast
    ring
  have hsum : ∑ r : RootIx D, (m (some r) : ℝ) * Real.log ((Or.Re.ref (some r)).h (Or.Re.R.lift x x)) =
      ((Fx.kA * Fx.q' : ℕ) : ℝ) * ∑ r : RootIx D, fundCo (nu r.1) r.2 * Real.log ((Or.Re.ref (some r)).h (Or.Re.R.lift x x)) := by
    simp only [hm, Finset.mul_sum, mul_assoc]
  have hq'R : (Fx.q' : ℝ) ≠ 0 := by exact_mod_cast Fx.q'_pos.ne'
  have hq : s / ((Fx.kA * Fx.q' : ℕ) : ℝ) * Real.log (Eh.h (Or.Re.R.lift x x)) =
      s * ∑ r : RootIx D, fundCo (nu r.1) r.2 * Real.log ((Or.Re.ref (some r)).h (Or.Re.R.lift x x)) -
        s / RM.kA * Real.log (RM.A.h (Or.Re.R.lift x x)) := by
    rw [hlog, hsum, hkA]
    push_cast
    field_simp
  have hmul := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ s / ((Fx.kA * Fx.q' : ℕ) : ℝ))
  rw [mul_sub] at hmul
  have hlE : s * lE (Or.Re.π x) = s / ((Fx.kA * Fx.q' : ℕ) : ℝ) * (-δ * rW Sys.L Sys.s (Or.Re.π x) + C₁) := by
    simp only [lE]
    field_simp
  have hsumeq : ∑ r : RootIx D, (fundCo ((lam - s • nu) r.1) r.2 + s * fundCo (nu r.1) r.2) * Sys.ph (some r) (Or.Re.π x) =
      ∑ r : RootIx D, fundCo (lam r.1) r.2 * Sys.ph (some r) (Or.Re.π x) :=
    Finset.sum_congr rfl fun r _ => by rw [hco]; ring
  have hsc : Real.exp (-(s ^ 2)⁻¹) = scale s := rfl
  rw [hsumeq, hsc] at hAe
  have hC : C' * s ≤ max C' 0 * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le
  linarith
end GlobalTheory.CompanionTheory.Ar.Small
