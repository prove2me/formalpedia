-- Prove2me | solution 1 for GlobalTheory.SW.kernel_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:30:33.829954+00:00
-- url     : https://prove2.me/submissions/78a5eeb4-6d59-4875-88bb-e8007a6941b6

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivConstMul
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_fa.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MapConjInv
import Definitions.hex_05.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteClsAndStab
import Definitions.hex_2d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EisAutomorphyLinear
import Definitions.hex_07.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpecStatement
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MaximalIsotropicDoubledGraphOrIsotropicStatement
import Definitions.hex_ac.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EisensteinSeriesTermUnitaryGraphStatement
import Definitions.hex_fc.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilDoubledTestFunctionZeroEqZeroStatement
import Definitions.hex_13.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionZeroAndNormStatement
import Definitions.hex_d1.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesTestFunctionHolomorphicWeightStatement
import Definitions.hex_b4.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianWeilActionSiegelParabolicExplicitStatement
import Definitions.hex_7b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsHeatSwdStatement
import Definitions.hex_47.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolyDerivKillsDoubledHeatSolutionStatement
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SiegelWeilDefiniteHermitianOfFourMulLtStatement
import Definitions.hex_3a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernelIdentity
import Theorems.hex_0e.hex_05.Thm_GlobalTheory_SW_KernSum_hasSum_eis
import Theorems.hex_6c.hex_57.Thm_GlobalTheory_DoubledSpace_reducedForm_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_SW_Base_isType_data
import Theorems.hex_57.hex_05.Thm_GlobalTheory_SW_KernSum_analyticAt_conj
import Theorems.hex_49.hex_54.Thm_GlobalTheory_SW_KernSum_bd_add
import Theorems.hex_6a.hex_bd.Thm_GlobalTheory_SW_KernSum_bd_const_mul
import Theorems.hex_b3.hex_bb.Thm_GlobalTheory_SW_KernSum_bd_hasSum
import Theorems.hex_25.hex_56.Thm_GlobalTheory_SW_KernSum_bd_prod
import Theorems.hex_02.hex_2c.Thm_GlobalTheory_SW_KernSum_bd_sum
import Theorems.hex_2c.hex_c5.Thm_GlobalTheory_SW_KernSum_exists_majorant
import Theorems.hex_eb.hex_83.Thm_GlobalTheory_SW_KernSum_kZero_quad
import Theorems.hex_3f.hex_12.Thm_GlobalTheory_SW_finite_cls_and_stab
import Theorems.hex_c8.hex_0f.Thm_GlobalTheory_SW_rowEmb_apply
import Theorems.hex_1e.hex_28.Thm_GlobalTheory_T_doubledHermitianTestFunction_spec
import Theorems.hex_7b.hex_f7.Thm_GlobalTheory_T_doubledHermitianTestFunction_zero_and_norm
import Theorems.hex_57.hex_16.Thm_GlobalTheory_T_invariant_polyDeriv_kills_doubled_heat_solution
import Theorems.hex_7e.hex_9d.Thm_GlobalTheory_T_isHeat_swd_of_adm
import Theorems.hex_ae.hex_16.Thm_GlobalTheory_T_siegelWeil_definiteHermitian_of_four_mul_lt
import Theorems.hex_04.hex_33.Thm_GlobalTheory_T_thetaSeries_testFunction_holomorphic_weight
import Theorems.hex_ff.hex_dc.Thm_GlobalTheory_ThFr_mix_self
import Theorems.hex_52.hex_1e.Thm_GlobalTheory_isoTransvection_conj
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_d9.hex_0d.Thm_GlobalTheory_spanCovol_bot
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.DoubledSpace.reducedForm_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SW.rowEmb_apply
attribute [local simp] GlobalTheory.ThFr.mix_self
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.spanCovol_bot
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero


section
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
namespace GlobalTheory.SW
namespace KernSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r}
end KernSum
private theorem analyticAt_mul_cexp_bilin_diag {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (A : ℂ) (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (p : V) :
    AnalyticAt ℂ (fun v => A * cexp (B v v)) p := by
  let B' : V →L[ℂ] V →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B)
  have h0 : AnalyticAt ℂ (fun v : V => (v, v)) p := analyticAt_id.prod analyticAt_id
  have h1 : AnalyticAt ℂ (fun v : V => B' v v) p := AnalyticAt.comp (g := fun x : V × V => B' x.1 x.2)
    (f := fun v : V => (v, v)) (B'.analyticAt_bilinear (p, p)) h0
  exact analyticAt_const.mul h1.cexp
private theorem analyticAt_and_hasSum_bd_of_hasSum_gaussian {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {σ : Type} (P Q : MvPolynomial σ ℂ) (u : σ → W) {ι : Type}
    (F : ι → W × W → ℂ) (S : W × W → ℂ) (A : ι → ℂ) (B : ι → (W × W) →ₗ[ℂ] (W × W) →ₗ[ℂ] ℂ)
    (hF : ∀ i p, F i p = A i * cexp (B i p p)) (hS : ∀ p, HasSum (fun i => F i p) (S p)) :
    (∀ p, AnalyticAt ℂ S p) ∧ HasSum (fun i => KernSum.bd P Q u (F i)) (KernSum.bd P Q u S) := by
  have hFa : ∀ i p, AnalyticAt ℂ (F i) p := by
    intro i p
    have e : F i = fun v => A i * cexp (B i v v) := funext (hF i)
    rw [e]
    exact analyticAt_mul_cexp_bilin_diag (A i) (B i) p
  refine KernSum.bd_hasSum P Q u hFa hS fun R => ?_
  have hsum : ∀ v, Summable fun i => A i * cexp (B i v v) := by
    intro v
    have e : (fun i => A i * cexp (B i v v)) = fun i => F i v := funext fun i => (hF i v).symm
    rw [e]
    exact (hS v).summable
  obtain ⟨v, hv, hle⟩ := KernSum.exists_majorant A B hsum R
  refine ⟨v, hv, fun i p hp => ?_⟩
  rw [hF i p]
  exact hle i p hp
private theorem analyticAt_mul_conj_comp_star_prod {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [StarAddMonoid W] [StarModule ℂ W] [ContinuousStar W] {f h : W → ℂ}
    (hf : ∀ p, AnalyticAt ℂ f p) (hh : ∀ p, AnalyticAt ℂ h p) (p : W × W) :
    AnalyticAt ℂ (fun q : W × W => f q.1 * conj (h (star q.2))) p := by
  have h1 : AnalyticAt ℂ (fun q : W × W => f q.1) p := (hf p.1).comp analyticAt_fst
  have h2 : AnalyticAt ℂ (fun q : W × W => conj (h (star q.2))) p :=
    (KernSum.analyticAt_conj hh p.2).comp analyticAt_snd
  exact h1.mul h2
private theorem bd_sum_prod_lemma_4 {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [StarAddMonoid W] [StarModule ℂ W] [ContinuousStar W] {σ : Type}
    (P : MvPolynomial σ ℂ) (u : σ → W) (hu : ∀ s, star (u s) = u s) {κ : Type} [Fintype κ]
    (wv : κ → ℂ) (f h : κ → W → ℂ) (hf : ∀ k p, AnalyticAt ℂ (f k) p)
    (hh : ∀ k p, AnalyticAt ℂ (h k) p) :
    (∀ p, AnalyticAt ℂ (fun q : W × W => ∑ k, wv k * (f k q.1 * conj (h k (star q.2)))) p) ∧
      KernSum.bd P (barP P) u (fun q : W × W => ∑ k, wv k * (f k q.1 * conj (h k (star q.2)))) =
        ∑ k, wv k * (ReciprocityTheory.ChartRestriction.G.I2.polyDeriv P u (f k) 0 *
          conj (ReciprocityTheory.ChartRestriction.G.I2.polyDeriv P u (h k) 0)) := by
  have hA : ∀ k p, AnalyticAt ℂ (fun q : W × W => wv k * (f k q.1 * conj (h k (star q.2)))) p :=
    fun k p => analyticAt_const.mul (analyticAt_mul_conj_comp_star_prod (hf k) (hh k) p)
  refine ⟨fun p => ?_, ?_⟩
  · have h1 := Finset.analyticAt_sum (𝕜 := ℂ) (Finset.univ : Finset κ) fun k _ => hA k p
    rw [Finset.sum_fn] at h1
    exact h1
  · rw [KernSum.bd_sum P (barP P) u Finset.univ fun k => hA k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [KernSum.bd_const_mul P (barP P) u (wv k) fun p => analyticAt_mul_conj_comp_star_prod (hf k) (hh k) p,
      KernSum.bd_prod P P u hu (hf k) (hh k)]
end GlobalTheory.SW
end

set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW
open KernSum
namespace GlobalTheory.SW
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g q0 : ℕ) (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → 4 * r < n → ∀ (M : ℕ) (Δ : Subgroup (GL (Fin r) E)) (𝓛 : Set (Lt E r)) (Φ : Lt E r → Lt E n → TF n g) (μ : GL (Fin r) E → Lt E r → ℂ), 0 < M → IsSystem X bas idx M Δ 𝓛 Φ μ → ∃ a : ℂ, a ≠ 0 ∧ ∀ (c : X.Ψ → Fin q0 → ℕ) (c' : X.Ψ → Fin X.p0 → ℕ), ∀ (m : ℕ) (P : Fin m → Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)), (∀ j, P j ∈ Harm.rowHighest ℂ c c') → InvFam P → ∀ L₁ ∈ 𝓛, ∀ L₂ ∈ 𝓛, ∀ x₁ ∈ X.dom, ∀ x₂ ∈ X.dom, HasSum (fun γ : Δ => a * classSum M (fun Λ => ip (Φ L₁ Λ) (Φ (mapL γ L₂) Λ)) * conj (μ γ L₂) * kern X hr idx P x₁ (lact γ x₂)) (classSum M (fun Λ => ∑ j, thP X hr bas idx (Φ L₁ Λ) (P j) x₁ * conj (thP X hr bas idx (Φ L₂ Λ) (P j) x₂))) := by
  intro E _ _ _ r X g q0 hr bas idx n hb hn h4 M Δ 𝓛 Φ μ hM hS
  obtain ⟨a, ha0, b, -, hab⟩ := GlobalTheory.T.doubledHermitianTestFunction_zero_and_norm E r X g bas idx n hb hn
  refine ⟨a, ha0, ?_⟩
  intro c c' m P hP hInv L₁ h₁ L₂ h₂ x₁ hx₁ x₂ hx₂
  have ha : ∀ φ₁ φ₂ : TF n g, IsSB φ₁ → IsSB φ₂ → dbl X bas idx φ₁ φ₂ 0 = a * ip φ₁ φ₂ :=
    fun φ₁ φ₂ e₁ e₂ => (hab φ₁ φ₂ e₁ e₂).1
  have hT : IsType X.Ψ := Base.isType_data X
  have : Fintype (Cls E n M) := @Fintype.ofFinite _ (finite_cls_and_stab E n M hM).1
  have hcs : ∀ f : Lt E n → ℂ, classSum M f =
      ∑ cl : Cls E n M, (wt M (Quot.out cl).1 : ℂ) * f (Quot.out cl).1 :=
    fun f => finsum_eq_sum_of_fintype _
  have hu : ∀ s : Harm.Var X.Ψ q0 X.p0 (Fin n), star (letterDir X hr idx s) = letterDir X hr idx s := by
    intro s
    funext k i
    unfold letterDir
    simp only [Pi.star_apply, Pi.single_apply]
    split_ifs
    · simp only [Pi.single_apply]
      split_ifs <;> simp
    · simp
  have hφ : ∀ (L : Lt E r), L ∈ 𝓛 → ∀ cl : Cls E n M, IsSB (Φ L (Quot.out cl).1) :=
    fun L hL cl => hS.sb L hL _ (Quot.out cl).2
  have hthA : ∀ (j : Fin m) (L : Lt E r), L ∈ 𝓛 → ∀ cl : Cls E n M, ∀ x ∈ X.dom, ∀ p,
      AnalyticAt ℂ (thA X bas idx (Φ L (Quot.out cl).1) x) p := by
    intro j L hL cl x hx p
    exact (GlobalTheory.T.thetaSeries_testFunction_holomorphic_weight E r X g q0 hr bas idx n hb hn c c' _ (hφ L hL cl) (P j) (hP j)).2.2.2
      x hx p (Set.mem_univ p)
  have hq := fun γ : Δ => KernSum.kZero_quad (n := n) X idx x₁ (lact (γ : GL (Fin r) E) x₂)
  choose A B hAB using hq
  have hK0 : ∀ γ : Δ, ∀ p, AnalyticAt ℂ (fun q : (Fin n → Fin g → ℂ) × (Fin n → Fin g → ℂ) =>
      kZero X idx x₁ (lact (γ : GL (Fin r) E) x₂) q.1 q.2) p := by
    intro γ p
    have e : (fun q : (Fin n → Fin g → ℂ) × (Fin n → Fin g → ℂ) =>
        kZero X idx x₁ (lact (γ : GL (Fin r) E) x₂) q.1 q.2) = fun q => A γ * cexp (B γ q q) :=
      funext (hAB γ)
    rw [e]
    exact analyticAt_mul_cexp_bilin_diag (A γ) (B γ) p
  obtain ⟨S, hSd⟩ : ∃ S : (Fin n → Fin g → ℂ) × (Fin n → Fin g → ℂ) → ℂ, ∀ p, S p =
      ∑ cl : Cls E n M, (wt M (Quot.out cl).1 : ℂ) * (kZero X idx x₁ x₂ p.1 p.2 *
        eis X.Ψ (dbl X bas idx (Φ L₁ (Quot.out cl).1) (Φ L₂ (Quot.out cl).1)) (dblZ X x₁ x₂)
          (dblz X idx x₁ x₂ p.1 p.2) (dblz' X idx x₁ x₂ p.1 p.2)) := ⟨_, fun p => rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T : (Fin n → Fin g → ℂ) × (Fin n → Fin g → ℂ) → ℂ, ∀ p, T p =
      ∑ cl : Cls E n M, (wt M (Quot.out cl).1 : ℂ) *
        (thA X bas idx (Φ L₁ (Quot.out cl).1) x₁ p.1 *
          conj (thA X bas idx (Φ L₂ (Quot.out cl).1) x₂ (star p.2))) := ⟨_, fun p => rfl⟩
  have hpt : ∀ p : (Fin n → Fin g → ℂ) × (Fin n → Fin g → ℂ), HasSum (fun γ : Δ =>
      (a * classSum M (fun Λ => ip (Φ L₁ Λ) (Φ (mapL γ L₂) Λ)) * conj (μ γ L₂)) *
        kZero X idx x₁ (lact (γ : GL (Fin r) E) x₂) p.1 p.2) (S p) := by
    intro p
    have h := hasSum_sum (s := (Finset.univ : Finset (Cls E n M))) fun cl _ =>
      (KernSum.hasSum_eis hb hn h4 hS ha h₁ h₂ hx₁ hx₂ (Quot.out cl).2 p.1 p.2).mul_left
        (wt M (Quot.out cl).1 : ℂ)
    have e : ∀ γ : Δ, (a * classSum M (fun Λ => ip (Φ L₁ Λ) (Φ (mapL γ L₂) Λ)) *
        conj (μ γ L₂)) * kZero X idx x₁ (lact (γ : GL (Fin r) E) x₂) p.1 p.2 =
        ∑ cl : Cls E n M, (wt M (Quot.out cl).1 : ℂ) * (a * ip (Φ L₁ (Quot.out cl).1)
          (Φ (mapL γ L₂) (Quot.out cl).1) * conj (μ γ L₂) *
            kZero X idx x₁ (lact (γ : GL (Fin r) E) x₂) p.1 p.2) := by
      intro γ
      rw [hcs, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun cl _ => ?_
      ring
    simp only [e]
    rw [hSd p]
    exact h
  have hHS : ∀ j, (∀ p, AnalyticAt ℂ S p) ∧ HasSum (fun γ : Δ =>
      KernSum.bd (P j) (barP (P j)) (letterDir X hr idx) (fun p =>
        (a * classSum M (fun Λ => ip (Φ L₁ Λ) (Φ (mapL γ L₂) Λ)) * conj (μ γ L₂)) *
          kZero X idx x₁ (lact (γ : GL (Fin r) E) x₂) p.1 p.2))
      (KernSum.bd (P j) (barP (P j)) (letterDir X hr idx) S) := by
    intro j
    refine analyticAt_and_hasSum_bd_of_hasSum_gaussian (P j) (barP (P j)) (letterDir X hr idx) _ S
      (fun γ => (a * classSum M (fun Λ => ip (Φ L₁ Λ) (Φ (mapL γ L₂) Λ)) * conj (μ γ L₂)) * A γ)
      B (fun γ p => ?_) hpt
    beta_reduce
    rw [hAB γ p]
    ring
  have eT : T = fun q : (Fin n → Fin g → ℂ) × (Fin n → Fin g → ℂ) =>
      ∑ cl : Cls E n M, (fun cl => (wt M (Quot.out cl).1 : ℂ)) cl *
        ((fun cl => thA X bas idx (Φ L₁ (Quot.out cl).1) x₁) cl q.1 *
          conj ((fun cl => thA X bas idx (Φ L₂ (Quot.out cl).1) x₂) cl (star q.2))) :=
    funext hTd
  have hTP := fun j : Fin m => bd_sum_prod_lemma_4 (P j) (letterDir X hr idx) hu
    (fun cl : Cls E n M => (wt M (Quot.out cl).1 : ℂ))
    (fun cl => thA X bas idx (Φ L₁ (Quot.out cl).1) x₁)
    (fun cl => thA X bas idx (Φ L₂ (Quot.out cl).1) x₂)
    (fun cl => hthA j L₁ h₁ cl x₁ hx₁) (fun cl => hthA j L₂ h₂ cl x₂ hx₂)
  have hTa : ∀ j : Fin m, ∀ p, AnalyticAt ℂ T p := by
    intro j p
    rw [eT]
    exact (hTP j).1 p
  have hTj : ∀ j : Fin m, KernSum.bd (P j) (barP (P j)) (letterDir X hr idx) T =
      ∑ cl : Cls E n M, (wt M (Quot.out cl).1 : ℂ) *
        (thP X hr bas idx (Φ L₁ (Quot.out cl).1) (P j) x₁ *
          conj (thP X hr bas idx (Φ L₂ (Quot.out cl).1) (P j) x₂)) := by
    intro j
    rw [eT]
    exact (hTP j).2
  obtain ⟨R, hAdm⟩ := hS.adm L₁ h₁ L₂ h₂
  have hheat := GlobalTheory.T.isHeat_swd_of_adm E X.Ψ hT n r hn h4 M R _ hAdm
  have hsw : ∀ Z ∈ Hn X.Ψ r, swd X.Ψ M (fun Λ => dbl X bas idx (Φ L₁ Λ) (Φ L₂ Λ)) Z 0 0 = 0 :=
    fun Z hZ => GlobalTheory.T.siegelWeil_definiteHermitian_of_four_mul_lt E X.Ψ hT n r hn h4 M R _ hAdm Z hZ
  have hrn : r ≤ n := by omega
  have h0 := GlobalTheory.T.invariant_polyDeriv_kills_doubled_heat_solution E r X g q0 hr idx n m P hrn hInv _ hheat hsw x₁ hx₁ x₂ hx₂
  have hTS : (fun p => T p + (-1) * S p) = fun p : (Fin n → Fin g → ℂ) × (Fin n → Fin g → ℂ) =>
      kZero X idx x₁ x₂ p.1 p.2 * swd X.Ψ M (fun Λ => dbl X bas idx (Φ L₁ Λ) (Φ L₂ Λ))
        (dblZ X x₁ x₂) (dblz X idx x₁ x₂ p.1 p.2) (dblz' X idx x₁ x₂ p.1 p.2) := by
    funext p
    have e : swd X.Ψ M (fun Λ => dbl X bas idx (Φ L₁ Λ) (Φ L₂ Λ)) (dblZ X x₁ x₂)
        (dblz X idx x₁ x₂ p.1 p.2) (dblz' X idx x₁ x₂ p.1 p.2) = classSum M (fun Λ =>
          thH X.Ψ (dbl X bas idx (Φ L₁ Λ) (Φ L₂ Λ)) (dblZ X x₁ x₂) (dblz X idx x₁ x₂ p.1 p.2)
            (dblz' X idx x₁ x₂ p.1 p.2) -
          eis X.Ψ (dbl X bas idx (Φ L₁ Λ) (Φ L₂ Λ)) (dblZ X x₁ x₂) (dblz X idx x₁ x₂ p.1 p.2)
            (dblz' X idx x₁ x₂ p.1 p.2)) := rfl
    rw [hTd p, hSd p, e, hcs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun cl _ => ?_
    have hD := (GlobalTheory.T.doubledHermitianTestFunction_spec E r X g bas idx n hb hn _ _ (hφ L₁ h₁ cl) (hφ L₂ h₂ cl)).2.1
      x₁ hx₁ x₂ hx₂ p.1 p.2
    have hst : star p.2 = fun k i => conj (p.2 k i) := rfl
    rw [hst, hD]
    ring
  have hsplit : ∀ j, KernSum.bd (P j) (barP (P j)) (letterDir X hr idx)
      (fun p => T p + (-1) * S p) = KernSum.bd (P j) (barP (P j)) (letterDir X hr idx) T +
        (-1) * KernSum.bd (P j) (barP (P j)) (letterDir X hr idx) S := by
    intro j
    have e1 := KernSum.bd_add (P j) (barP (P j)) (letterDir X hr idx) (hTa j)
      (fun p => (analyticAt_const.mul ((hHS j).1 p) : AnalyticAt ℂ (fun q => (-1 : ℂ) * S q) p))
    have e2 := KernSum.bd_const_mul (P j) (barP (P j)) (letterDir X hr idx) (-1) ((hHS j).1)
    rw [← e2]
    exact e1
  have hzero : ∑ j, KernSum.bd (P j) (barP (P j)) (letterDir X hr idx)
      (fun p => T p + (-1) * S p) = 0 := by
    rw [hTS]
    exact h0
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum] at hzero
  have hval : classSum M (fun Λ => ∑ j, thP X hr bas idx (Φ L₁ Λ) (P j) x₁ *
      conj (thP X hr bas idx (Φ L₂ Λ) (P j) x₂)) =
      ∑ j, KernSum.bd (P j) (barP (P j)) (letterDir X hr idx) S := by
    have e : ∑ j, KernSum.bd (P j) (barP (P j)) (letterDir X hr idx) T =
        ∑ j, KernSum.bd (P j) (barP (P j)) (letterDir X hr idx) S := by
      linear_combination hzero
    rw [← e, hcs]
    simp only [hTj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun cl _ => ?_
    rw [Finset.mul_sum]
  have hfun : ∀ γ : Δ, a * classSum M (fun Λ => ip (Φ L₁ Λ) (Φ (mapL γ L₂) Λ)) *
      conj (μ γ L₂) * kern X hr idx P x₁ (lact (γ : GL (Fin r) E) x₂) =
      ∑ j, KernSum.bd (P j) (barP (P j)) (letterDir X hr idx) (fun p =>
        (a * classSum M (fun Λ => ip (Φ L₁ Λ) (Φ (mapL γ L₂) Λ)) * conj (μ γ L₂)) *
          kZero X idx x₁ (lact (γ : GL (Fin r) E) x₂) p.1 p.2) := by
    intro γ
    have e : kern X hr idx P x₁ (lact (γ : GL (Fin r) E) x₂) = ∑ j, KernSum.bd (P j)
        (barP (P j)) (letterDir X hr idx)
          (fun p => kZero X idx x₁ (lact (γ : GL (Fin r) E) x₂) p.1 p.2) := rfl
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (KernSum.bd_const_mul (P j) (barP (P j)) (letterDir X hr idx) _ (hK0 γ)).symm
  simp only [hfun]
  rw [hval]
  exact hasSum_sum fun j _ => (hHS j).2
end GlobalTheory.SW
