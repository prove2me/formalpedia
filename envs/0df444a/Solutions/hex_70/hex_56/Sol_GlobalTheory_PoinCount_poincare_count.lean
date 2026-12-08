-- Prove2me | solution 1 for GlobalTheory.PoinCount.poincare_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T02:41:49.037858+00:00
-- url     : https://prove2.me/submissions/3837c59a-1435-448e-a927-235ab2f26e66

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_47.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharInfinityEqCoeffMulHalfNormPow
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPow
import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
import Definitions.hex_de.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumProductWeightsLeOfSeparatedGeometricMeanStatement
import Definitions.hex_f4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCommonDenominatorSelfDualLevelStatement
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFinitePartDenominatorLeHeightPowStatement
import Definitions.hex_f1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PoincareSeriesUnitaryAbsolutelyConvergentModerat
import Theorems.hex_27.hex_a8.Thm_GlobalTheory_PoinCount_norm_entry_le_hsn
import Theorems.hex_d3.hex_46.Thm_GlobalTheory_PoinCount_hsn_mul_le
import Theorems.hex_37.hex_a6.Thm_GlobalTheory_PoinCount_one_le_prod_tauE
import Theorems.hex_23.hex_7a.Thm_GlobalTheory_PoinCount_exists_rat
import Theorems.hex_76.hex_4e.Thm_GlobalTheory_PoinCount_cmp_rat
import Theorems.hex_f9.hex_94.Thm_GlobalTheory_PoinCount_exists_den
import Theorems.hex_78.hex_8b.Thm_GlobalTheory_PoinCount_sum_sep_le
import Theorems.hex_1d.hex_01.Thm_GlobalTheory_PoinCount_hsn_cmp_le
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_0e.hex_05.Thm_Formalism_L2_Indef_IndefColsR_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_bf.hex_f5.Thm_Formalism_L2_Pj_DatLin_exists_den
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_ab.hex_bc.Thm_GlobalTheory_AdelicU_height_inv
import Theorems.hex_ac.hex_e6.Thm_GlobalTheory_AdelicU_one_le_height
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_90.hex_ee.Thm_GlobalTheory_GridWeil_exists_den
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_29.hex_81.Thm_GlobalTheory_HermDen_exists_den
import Theorems.hex_67.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LieAlgebraExponentialFamilies_one_le_height
import Theorems.hex_fa.hex_20.Thm_GlobalTheory_LevelSeries_mk_tauE_bij
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_1f.hex_71.Thm_GlobalTheory_SeriesTie_Faithful_injective
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_49.hex_7f.Thm_P2M_GlobalTheory_SmoothForms_HeightCoset_infMat_mul__652bf5f82d5c
import Theorems.hex_50.hex_96.Thm_P2M_GlobalTheory_SmoothForms_NormInf_infMat_mul__d98322397751
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PoinCount
variable {D : D7}
namespace GlobalTheory.PoinCount
theorem _root_.solution : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (V : HSp D) (Λ : Lat V), IsSelfDualC V Λ → ∀ c : GA D V,
    ∃ (C : ℝ) (A : ℕ), ∀ (g : GA D V) (s : Finset (GQ V)),
      (∀ γ ∈ s, Lev.finE V (c * (γ : GA D V) * g) ∈ congLev D.sp.cm V.gram Λ ⊤) →
      ∑ γ ∈ s, ∏ τ, ((1 + hsn (GlobalTheory.SepPer.cmp θ τ (c * (γ : GA D V) * g))) ^ (2 * V.rank ^ 2 + 1))⁻¹ ≤
        C * height V g ^ A := by
  intro D θ hθ V Λ hΛ c
  haveI : Nonempty D.what₂.Tau := ⟨((GlobalTheory.LevelSeries.mk_tauE_bij D).2 (Classical.arbitrary _)).choose⟩
  obtain ⟨C3, A3, h3⟩ := exists_den D V Λ hΛ c
  obtain ⟨C4, hC4, h4⟩ := hsn_cmp_le hθ V
  obtain ⟨C5, hC5, h5⟩ := sum_sep_le D.what₂.Tau V.rank
  set N := 2 * V.rank ^ 2 + 1 with hN
  set f := Fintype.card D.what₂.Tau with hf
  set Kc : ℝ := ∑ τ, hsn (cmp θ τ c⁻¹) with hKc
  have hKc0 : 0 ≤ Kc := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  set B : ℝ := 1 + Kc * C4 with hB
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (mul_nonneg hKc0 hC4)
  refine ⟨B ^ (N * f) * C5 * (max C3 1) ^ (2 * V.rank ^ 2 * f), N * f + A3 * (2 * V.rank ^ 2 * f),
    fun g s hs => ?_⟩
  obtain ⟨m, hm0, hmH, hm⟩ := h3 g
  set H := height V g with hHdef
  have hH : 1 ≤ H := GlobalTheory.Grow.one_le_height V g
  choose δ hδ using fun γ : GQ V => exists_rat V γ
  let x : GQ V → D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ := fun γ τ => cmp θ τ (γ : GA D V)
  have hx : ∀ γ τ, x γ τ = (δ γ : Matrix (Fin V.rank) (Fin V.rank) D.host.E).map (tauE D τ) :=
    fun γ τ => cmp_rat hθ V γ (δ γ) (hδ γ) τ
  have hinj : Set.InjOn x s := by
    intro γ _ γ' _ e
    have e1 : (δ γ : Matrix (Fin V.rank) (Fin V.rank) D.host.E) = δ γ' := by
      obtain ⟨τ⟩ := ‹Nonempty D.what₂.Tau›
      have := congrFun e τ
      rw [hx, hx] at this
      exact Matrix.ext fun i j => (tauE D τ).injective (congrFun (congrFun this i) j)
    have e2 : δ γ = δ γ' := Units.ext e1
    have e3 : matHom V (γ : GA D V) = matHom V (γ' : GA D V) := by rw [← hδ, ← hδ, e2]
    have e4 : (γ : GA D V) = γ' := by
      unfold Formalism.L2.Theta.matHom at e3
      exact Subgroup.subtype_injective _ e3
    exact Subtype.ext e4
  have hsep : ∀ y ∈ s.image x, ∀ y' ∈ s.image x, y ≠ y' →
      ((m : ℝ)⁻¹) ^ f ≤ ∏ τ, hsn (y τ - y' τ) := by
    intro y hy y' hy' hne
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.1 hy'
    have hδne : (δ γ : Matrix (Fin V.rank) (Fin V.rank) D.host.E) ≠ δ γ' := by
      intro e; apply hne; funext τ; rw [hx, hx, e]
    obtain ⟨i, j, hij⟩ : ∃ i j, (δ γ : Matrix (Fin V.rank) (Fin V.rank) D.host.E) i j ≠
        (δ γ' : Matrix (Fin V.rank) (Fin V.rank) D.host.E) i j := by
      by_contra hc; push_neg at hc; exact hδne (Matrix.ext hc)
    set z := (δ γ : Matrix (Fin V.rank) (Fin V.rank) D.host.E) i j -
      (δ γ' : Matrix (Fin V.rank) (Fin V.rank) D.host.E) i j with hz
    have hz0 : z ≠ 0 := sub_ne_zero.2 hij
    have hint : IsIntegral ℤ ((m : D.host.E) * z) := by
      rw [hz, mul_sub]
      exact (hm _ (hs γ hγ) _ (hδ γ) i j).sub (hm _ (hs γ' hγ') _ (hδ γ') i j)
    have h1 := one_le_prod_tauE D (mul_ne_zero (Nat.cast_ne_zero.2 hm0.ne') hz0) hint
    have h2 : ∀ τ, ‖tauE D τ ((m : D.host.E) * z)‖ ≤ m * hsn (x γ τ - x γ' τ) := by
      intro τ
      have ez : (x γ τ - x γ' τ) i j = tauE D τ z := by
        rw [hx, hx, Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply, hz, map_sub]
      rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast, ← ez]
      exact mul_le_mul_of_nonneg_left (norm_entry_le_hsn _ i j) (Nat.cast_nonneg _)
    have h3 : (1 : ℝ) ≤ (m : ℝ) ^ f * ∏ τ, hsn (x γ τ - x γ' τ) := by
      calc (1 : ℝ) ≤ ∏ τ, ‖tauE D τ ((m : D.host.E) * z)‖ := h1
        _ ≤ ∏ τ, ((m : ℝ) * hsn (x γ τ - x γ' τ)) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun τ _ => h2 τ
        _ = (m : ℝ) ^ f * ∏ τ, hsn (x γ τ - x γ' τ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have hmpos : (0 : ℝ) < (m : ℝ) ^ f := by positivity
    rw [inv_pow, inv_le_iff_one_le_mul₀' hmpos]
    exact h3
  have hterm : ∀ γ ∈ s, ∏ τ, ((1 + hsn (cmp θ τ (c * (γ : GA D V) * g))) ^ N)⁻¹ ≤
      (B * H) ^ (N * f) * ∏ τ, ((1 + hsn (x γ τ)) ^ N)⁻¹ := by
    intro γ _
    rw [pow_mul, hf, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun τ _ => inv_nonneg.2 (pow_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) _)) fun τ _ => ?_
    set h := hsn (cmp θ τ (c * (γ : GA D V) * g)) with hh
    have hh0 : 0 ≤ h := Real.sqrt_nonneg _
    have e : (γ : GA D V) = c⁻¹ * (c * (γ : GA D V) * g) * g⁻¹ := by group
    have hx' : x γ τ = cmp θ τ c⁻¹ * cmp θ τ (c * (γ : GA D V) * g) * cmp θ τ g⁻¹ := by
      show infMat D.sp.cm.sig V.gram (θ τ) (γ : GA D V) = _
      conv_lhs => rw [e]
      rw [GlobalTheory.SmoothForms.HeightCoset.infMat_mul', GlobalTheory.SmoothForms.HeightCoset.infMat_mul']
    have hg : hsn (cmp θ τ g⁻¹) ≤ C4 * H := by
      have := h4 g⁻¹ τ; rwa [GlobalTheory.Grow.height_inv] at this
    have hc : hsn (cmp θ τ c⁻¹) ≤ Kc :=
      Finset.single_le_sum (f := fun τ => hsn (cmp θ τ c⁻¹)) (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ τ)
    have hb : hsn (x γ τ) ≤ Kc * C4 * H * h := by
      rw [hx']
      calc _ ≤ hsn (cmp θ τ c⁻¹ * cmp θ τ (c * (γ : GA D V) * g)) * hsn (cmp θ τ g⁻¹) := hsn_mul_le _ _
        _ ≤ (hsn (cmp θ τ c⁻¹) * h) * (C4 * H) :=
          mul_le_mul (hsn_mul_le _ _) hg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hh0)
        _ ≤ (Kc * h) * (C4 * H) := by gcongr
        _ = Kc * C4 * H * h := by ring
    have hK : 0 ≤ Kc * C4 := mul_nonneg hKc0 hC4
    have hH0 : 0 ≤ H := zero_le_one.trans hH
    have t1 : 0 ≤ H * h := mul_nonneg hH0 hh0
    have t2 : 0 ≤ Kc * C4 * H := mul_nonneg hK hH0
    have t3 : 0 ≤ Kc * C4 * H * h := mul_nonneg t2 hh0
    have eB : B * H * (1 + h) = H + H * h + Kc * C4 * H + Kc * C4 * H * h := by rw [hB]; ring
    have hle : 1 + hsn (x γ τ) ≤ B * H * (1 + h) := by rw [eB]; linarith
    have hp : 0 < (1 + hsn (x γ τ)) ^ N := pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)) _
    have hq : 0 < (1 + h) ^ N := pow_pos (add_pos_of_pos_of_nonneg zero_lt_one hh0) _
    rw [← div_eq_mul_inv, le_div_iff₀ hp, ← div_eq_inv_mul, div_le_iff₀ hq, ← mul_pow]
    exact pow_le_pow_left₀ (add_nonneg zero_le_one (Real.sqrt_nonneg _)) hle N
  have hla : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
  have hla1 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm0)
  have hsum := h5 _ hla hla1 (s.image x) hsep
  rw [inv_inv] at hsum
  have hmle : (m : ℝ) ≤ max C3 1 * H ^ A3 :=
    hmH.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  calc ∑ γ ∈ s, ∏ τ, ((1 + hsn (cmp θ τ (c * (γ : GA D V) * g))) ^ N)⁻¹
      ≤ ∑ γ ∈ s, (B * H) ^ (N * f) * ∏ τ, ((1 + hsn (x γ τ)) ^ N)⁻¹ := Finset.sum_le_sum hterm
    _ = (B * H) ^ (N * f) * ∑ y ∈ s.image x, ∏ τ, ((1 + hsn (y τ)) ^ N)⁻¹ := by
      rw [← Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ (B * H) ^ (N * f) * (C5 * (m : ℝ) ^ (2 * V.rank ^ 2 * f)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (B * H) ^ (N * f) * (C5 * (max C3 1 * H ^ A3) ^ (2 * V.rank ^ 2 * f)) := by
      gcongr
    _ = B ^ (N * f) * C5 * (max C3 1) ^ (2 * V.rank ^ 2 * f) * H ^ (N * f + A3 * (2 * V.rank ^ 2 * f)) := by
      rw [mul_pow, mul_pow, ← pow_mul, pow_add]; ring
end GlobalTheory.PoinCount
