-- Prove2me | solution 1 for GlobalTheory.T.theta_lift_diagonal_function_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:05:34.523467+00:00
-- url     : https://prove2.me/submissions/8fa58d88-2cda-4153-9890-d18e79c0a3ea

import Mathlib
import Definitions.hex_cc.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftDiagonalFunctionBound
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_a6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftDiagonalFunctionBoundStatement
import Theorems.hex_61.hex_bf.Thm_Formalism_L2_Theta_xi_zero_im_pos
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_47.hex_a6.Thm_GlobalTheory_AdelicU_absFin_add_le
import Theorems.hex_b0.hex_4b.Thm_GlobalTheory_AdelicU_absFin_le_normFin
import Theorems.hex_24.hex_51.Thm_GlobalTheory_AdelicU_absFin_sum_le
import Theorems.hex_64.hex_89.Thm_GlobalTheory_AdelicU_absFin_tmul_le
import Theorems.hex_b8.hex_7f.Thm_GlobalTheory_AdelicU_heightGL_eq_one_iff
import Theorems.hex_2e.hex_0c.Thm_GlobalTheory_AdelicU_heightGL_inv
import Theorems.hex_b5.hex_e1.Thm_GlobalTheory_AdelicU_heightGL_mul_le
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_1a.hex_9a.Thm_GlobalTheory_AdelicU_htOf_eq_one
import Theorems.hex_9a.hex_df.Thm_GlobalTheory_AdelicU_normFin_le_iff
import Theorems.hex_d7.hex_5a.Thm_GlobalTheory_AdelicU_normFin_one_le
import Theorems.hex_d4.hex_7e.Thm_GlobalTheory_AdelicU_one_le_heightGL
import Theorems.hex_36.hex_2c.Thm_GlobalTheory_ChainFr_Model_isCartanInv_cart
import Theorems.hex_82.hex_db.Thm_GlobalTheory_ChainOnto_MultRapid_multT_apply_rapidDec
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CuspDecay_measure_lt_top
import Theorems.hex_72.hex_1f.Thm_GlobalTheory_FockDensity_aE_eq_zero
import Theorems.hex_5a.hex_ec.Thm_GlobalTheory_FockDensity_coe_cE
import Theorems.hex_f6.hex_f3.Thm_GlobalTheory_FockDensity_coe_dH
import Theorems.hex_bf.hex_83.Thm_GlobalTheory_FockDensity_coe_dH_atPl
import Theorems.hex_7a.hex_b1.Thm_GlobalTheory_FockDensity_coe_word
import Theorems.hex_a8.hex_4b.Thm_GlobalTheory_FockDensity_cplx_atPl
import Theorems.hex_f3.hex_96.Thm_GlobalTheory_FockDensity_cpt_cplx
import Theorems.hex_95.hex_cf.Thm_GlobalTheory_FockDensity_crea_mem
import Theorems.hex_bb.hex_29.Thm_GlobalTheory_FockDensity_exists_number
import Theorems.hex_db.hex_8f.Thm_GlobalTheory_FockDensity_exists_preimage
import Theorems.hex_4f.hex_2b.Thm_GlobalTheory_FockDensity_inner_translate
import Theorems.hex_58.hex_cb.Thm_GlobalTheory_FockIndep_pure_one
import Theorems.hex_1d.hex_d7.Thm_GlobalTheory_Grid_continuous_ofSgn_symm
import Theorems.hex_53.hex_06.Thm_GlobalTheory_Grow_RapidDec_decay
import Theorems.hex_dd.hex_73.Thm_GlobalTheory_Grow_norm_le_quotHeight_pow
import Theorems.hex_ac.hex_5a.Thm_GlobalTheory_KernelSeminorm_thetaGrowth
import Theorems.hex_e1.hex_7c.Thm_GlobalTheory_Mem_Lift_VacBd_sm_dH
import Theorems.hex_a7.hex_38.Thm_GlobalTheory_Mem_Lift_dH_comm
import Theorems.hex_59.hex_07.Thm_GlobalTheory_Mem_VolFin_finVol
import Theorems.hex_d3.hex_8c.Thm_GlobalTheory_OrientedHeis_theta_bounded
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_RealLineAt_exists_inverse_chart
import Theorems.hex_80.hex_40.Thm_GlobalTheory_RealWeil_Good_inversion
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_bb.hex_8c.Thm_GlobalTheory_RealWeil_Osc_good_of_sm
import Theorems.hex_c7.hex_62.Thm_GlobalTheory_RealWeil_Osc_good_proj
import Theorems.hex_bb.hex_d7.Thm_GlobalTheory_RealWeil_Osc_intw_integrable
import Theorems.hex_8c.hex_2d.Thm_GlobalTheory_RealWeil_Osc_proj_comm
import Theorems.hex_6b.hex_27.Thm_GlobalTheory_RealWeil_Osc_proj_proj
import Theorems.hex_0b.hex_3e.Thm_GlobalTheory_RealWeil_Osc_sm_heis
import Theorems.hex_0f.hex_90.Thm_GlobalTheory_RealWeil_UnitaryOsc_isHeis_comp
import Theorems.hex_2c.hex_20.Thm_GlobalTheory_RealWeil_UnitaryOsc_sm_comp_iff
import Theorems.hex_33.hex_85.Thm_GlobalTheory_RealWeil_blk_conjTranspose
import Theorems.hex_83.hex_c0.Thm_GlobalTheory_RealWeil_coe_toB
import Theorems.hex_fa.hex_1a.Thm_GlobalTheory_RealWeil_enorm_sq_inj
import Theorems.hex_ea.hex_90.Thm_GlobalTheory_RealWeil_isHeis_rhoB
import Theorems.hex_23.hex_35.Thm_GlobalTheory_RealWeil_lintegral_norm_sq_eq_toL2
import Theorems.hex_4f.hex_7e.Thm_GlobalTheory_RealWeil_lintegral_rhoB
import Theorems.hex_ff.hex_6c.Thm_GlobalTheory_RealWeil_rhoB_comm
import Theorems.hex_3f.hex_64.Thm_GlobalTheory_RealWeil_sm_of_theta
import Theorems.hex_ad.hex_38.Thm_GlobalTheory_RealWeil_theta_of_sm
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Size_exists_isCovolOne
import Theorems.hex_3f.hex_98.Thm_GlobalTheory_Size_le_wordSum
import Theorems.hex_f6.hex_e8.Thm_GlobalTheory_Size_measure_dom
import Theorems.hex_e1.hex_e1.Thm_GlobalTheory_Size_theta_word
import Theorems.hex_72.hex_f5.Thm_GlobalTheory_SmoothForms_RealPts_gramAt_herm
import Theorems.hex_47.hex_3b.Thm_GlobalTheory_T_exists_euclideanCoords_hermitian_cartanInvolution
import Theorems.hex_24.hex_80.Thm_GlobalTheory_T_vacuumProjector_range_annihilated
import Theorems.hex_63.hex_bf.Thm_GlobalTheory_UpArrowApprox_isFinVec_of_isVacF
import Theorems.hex_fc.hex_14.Thm_GlobalTheory_UpArrowApprox_ptF_eq_fock
import Theorems.hex_64.hex_5c.Thm_GlobalTheory_UpArrowConv_thetaKO_left_snd
import Theorems.hex_be.hex_e3.Thm_GlobalTheory_UpArrowConv_thetaKO_toSgn
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.FockDensity
section Abstract
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.Size
open scoped RealInnerProductSpace Real ENNReal
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {J : V ≃ₗᵢ[ℝ] V}
  {ρ : V → B →L[ℂ] B} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Φ : B →L[ℂ] H}
  {S : Submodule ℂ B}
set_option linter.unusedSectionVars false
variable (hJ : ∀ x, J (J x) = -x) (h : IsHeis (omJ J) ρ) (hΦ : ∀ v f, ‖Φ (ρ v f)‖ = ‖Φ f‖)
  (hS : ∀ f ∈ S, Sm ρ f) (hD : ∀ v, ∀ f ∈ S, dH ρ v f ∈ S)
include hJ hΦ
theorem dense_zero (hρ : ∀ w, ∀ f ∈ S, ρ w f ∈ S) (hP : ∀ f ∈ S, proj h f ∈ S) (K : Submodule ℂ S)
    (hK : ∀ z, ∀ x ∈ K, cE J hS hD z x ∈ K) (hK0 : ∀ v, (∀ z, aE J hS hD z v = 0) → v ∈ K) (f : S) {δ : ℝ}
    (hδ : 0 < δ) : ∃ g ∈ K, ‖Φ (f - g)‖ < δ := by
  let K' := K.map ((Φ : B →ₗ[ℂ] H) ∘ₗ S.subtype)
  have hf : Φ f ∈ K'.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro y hy
    have g := Osc.good_of_sm hJ h (hS _ f.2)
    have e := ((innerSL ℂ y).comp Φ).integral_comp_comm (Osc.intw_integrable h (Osc.proj_proj hJ h) g)
    rw [g.inversion hJ] at e
    refine e.symm.trans (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w => ?_))
    let v : S := ⟨proj h (ρ (-w) f), hP _ (hρ _ _ f.2)⟩
    have ha : ∀ z, aE J hS hD z v = 0 := fun z =>
      (aE_eq_zero hS hD z v).2 (GlobalTheory.T.vacuumProjector_range_annihilated V B J ρ hJ h _ z)
    exact inner_translate hJ h hΦ hS hD K hK (hK0 v ha) ha
      (fun x hx => (Submodule.mem_orthogonal' _ _).1 hy _ ⟨x, hx, rfl⟩) w
  obtain ⟨_, ⟨g, hg, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hf δ hδ
  exact ⟨g, hg, by rwa [map_sub, ← dist_eq_norm]⟩
end Abstract
end GlobalTheory.FockDensity
end
end
section
noncomputable section
namespace GlobalTheory.FockDensity
section Abstract
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.Size
open scoped RealInnerProductSpace Real ENNReal
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {J : V ≃ₗᵢ[ℝ] V}
  {ρ : V → B →L[ℂ] B} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Φ : B →L[ℂ] H}
  {S : Submodule ℂ B}
set_option linter.unusedSectionVars false
variable (hJ : ∀ x, J (J x) = -x) (h : IsHeis (omJ J) ρ) (hΦ : ∀ v f, ‖Φ (ρ v f)‖ = ‖Φ f‖)
  (hS : ∀ f ∈ S, Sm ρ f) (hD : ∀ v, ∀ f ∈ S, dH ρ v f ∈ S)
include hJ hΦ hS hD
theorem dense_words (hρ : ∀ w, ∀ f ∈ S, ρ w f ∈ S) (hP : ∀ f ∈ S, proj h f ∈ S) (F : Submodule ℂ B)
    (hF0 : ∀ f ∈ S, (∀ z, dH ρ z f + I • dH ρ (J z) f = 0) → f ∈ F)
    (hF : ∀ z, ∀ f ∈ S, f ∈ F → dH ρ z f - I • dH ρ (J z) f ∈ F) {ι : Type} [Fintype ι] (u : ι → V) (d : ℕ)
    {f : B} (hf : f ∈ S) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ g ∈ F, g ∈ S ∧ wordSum (fun i => dH ρ (u i)) (fun x => ‖Φ x‖ₑ) d (f - g) < δ := by
  obtain ⟨M, m1, m2, C, c0, c1⟩ := exists_number hJ h hΦ hS hD u d
  have k2 := exists_preimage M (r := 8 * π) (by positivity) (fun g => g.1 ∈ F) d
  generalize hK : Submodule.span ℂ {g : S | g.1 ∈ F ∧ ∃ n : ℕ, M g = (((n + 1) * (8 * π) : ℝ) : ℂ) • g} = K at k2
  have k3 : K ≤ F.comap S.subtype := hK ▸ Submodule.span_le.2 fun g hg => hg.1
  have k4 : ∀ z, K ≤ K.comap (cE J hS hD z) := fun z => by
    subst hK
    refine Submodule.span_le.2 fun g hg => Submodule.mem_comap.2 (Submodule.subset_span ?_)
    obtain ⟨n, hn⟩ := hg.2
    refine ⟨by rw [coe_cE]; exact hF z _ g.2 hg.1, n + 1, ?_⟩
    rw [← Module.End.mul_apply, m2, Module.End.mul_apply, LinearMap.add_apply, hn, LinearMap.smul_apply,
      Module.End.one_apply, ← add_smul, map_smul]
    congr 1
    push_cast
    ring
  have k5 : ∀ v, (∀ z, aE J hS hD z v = 0) → v ∈ K := fun v hv =>
    hK ▸ Submodule.subset_span ⟨hF0 _ v.2 fun z => (aE_eq_zero hS hD z v).1 (hv z), 0, by
      rw [m1 v hv, Nat.cast_zero, zero_add, one_mul]⟩
  obtain ⟨ε, hε, hε'⟩ := ENNReal.exists_nnreal_pos_mul_lt c0 hδ.ne'
  obtain ⟨g, hg, hd⟩ := dense_zero hJ h hΦ hS hD hρ hP K (fun z x hx => k4 z hx) k5 ((M ^ d) ⟨f, hf⟩) (δ := ε) hε
  obtain ⟨g', hg', rfl⟩ := k2 g hg
  have c2 := c1 (⟨f, hf⟩ - g')
  rw [map_sub (M ^ d), Submodule.coe_sub, Submodule.coe_sub, mul_comm] at c2
  refine ⟨g', k3 hg', g'.2, c2.trans_lt (lt_of_le_of_lt ?_ hε')⟩
  refine mul_le_mul_left ?_ _
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hd.le
end Abstract
end GlobalTheory.FockDensity
end
end
section
noncomputable section
namespace GlobalTheory.FockDensity
section Abstract
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.Size
open scoped RealInnerProductSpace Real ENNReal
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {J : V ≃ₗᵢ[ℝ] V}
  {ρ : V → B →L[ℂ] B} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Φ : B →L[ℂ] H}
  {S : Submodule ℂ B}
set_option linter.unusedSectionVars false
variable (hJ : ∀ x, J (J x) = -x) (h : IsHeis (omJ J) ρ) (hΦ : ∀ v f, ‖Φ (ρ v f)‖ = ‖Φ f‖)
  (hS : ∀ f ∈ S, Sm ρ f) (hD : ∀ v, ∀ f ∈ S, dH ρ v f ∈ S)
include hJ
theorem dense_transport {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] (E : V ≃L[ℝ] V') {J' : V' → V'}
    (hE : ∀ x, E (J x) = J' (E x)) {ρ : V' → B →L[ℂ] B} (hρ : IsHeis (omJ J) fun v => ρ (E v))
    (hΦ : ∀ v f, ‖Φ (ρ v f)‖ = ‖Φ f‖) {Y : Type} (T : Y → B →L[ℂ] B) (hT : ∀ y v f, T y (ρ v f) = ρ v (T y f))
    (F : Submodule ℂ B) (hS : ∀ f, f ∈ S ↔ Sm ρ f ∧ ∀ y, T y f = f)
    (hF0 : ∀ f ∈ S, (∀ z, dH ρ z f + I • dH ρ (J' z) f = 0) → f ∈ F)
    (hF : ∀ z, ∀ f ∈ S, f ∈ F → dH ρ z f - I • dH ρ (J' z) f ∈ F) {ι : Type} [Fintype ι] (u : ι → V') (d : ℕ)
    {f : B} (hf : f ∈ S) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ g ∈ F, g ∈ S ∧ wordSum (fun i => dH ρ (u i)) (fun x => ‖Φ x‖ₑ) d (f - g) < δ := by
  have hm : ∀ G, G ∈ S ↔ Sm (fun v => ρ (E v)) G ∧ ∀ y, T y G = G :=
    fun G => (hS G).trans (and_congr_left' (UnitaryOsc.sm_comp_iff E _ G).symm)
  have hd : ∀ z, dH (fun v => ρ (E v)) z = dH ρ (E z) := fun z => funext fun G => by
    have := E.comp_right_fderiv (f := fun v => ρ v G) (x := 0)
    rw [map_zero] at this
    exact DFunLike.congr_fun this z
  have a1 : ∀ G ∈ S, Sm (fun v => ρ (E v)) G := fun G hG => ((hm G).1 hG).1
  have a2 : ∀ v, ∀ G ∈ S, dH (fun v => ρ (E v)) v G ∈ S := fun v G hG =>
    (hm _).2 ⟨VacBd.sm_dH hρ (a1 G hG) v, fun y => by
      rw [← (dH_comm (T y) (fun v => hT y (E v)) (a1 G hG)).2, ((hm G).1 hG).2]⟩
  have a3 : ∀ w, ∀ G ∈ S, ρ (E w) G ∈ S := fun w G hG =>
    (hm _).2 ⟨Osc.sm_heis hρ w (a1 G hG), fun y => by rw [hT, ((hm G).1 hG).2]⟩
  have a4 : ∀ G ∈ S, proj hρ G ∈ S := fun G hG => (hm _).2 ⟨(Osc.good_proj hJ hρ G).sm hJ, fun y => by
    rw [Osc.proj_comm hρ _ (fun v => hT y (E v)), ((hm G).1 hG).2]⟩
  have := dense_words hJ hρ (fun v => hΦ (E v)) a1 a2 a3 a4 F
    (fun G hG hv => hF0 G hG fun z => by simpa only [hd, hE, E.apply_symm_apply] using hv (E.symm z))
    (fun z G hG hG' => by simpa only [hd, hE] using hF (E z) G hG hG') (fun i => E.symm (u i)) d hf hδ
  simpa only [hd, E.apply_symm_apply] using this
end Abstract
end GlobalTheory.FockDensity
end
end
section
noncomputable section
namespace GlobalTheory.FockDensity
section Coord
open Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.Size
open scoped ENNReal ComplexOrder
theorem dense_coord {κ : Type} [Fintype κ] [DecidableEq κ] {Q s : Matrix κ κ ℂ} (hQ : Qᴴ = Q) (hs : s * s = 1)
    (hp : (Q * s).PosDef) {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    {ρ : (κ → ℂ) → B →L[ℂ] B} (h : IsHeis (fun x y => (star y ⬝ᵥ Q *ᵥ x).im) ρ) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Φ : B →L[ℂ] H) (hΦ : ∀ v f, ‖Φ (ρ v f)‖ = ‖Φ f‖) {Y : Type}
    (T : Y → B →L[ℂ] B) (hT : ∀ y v f, T y (ρ v f) = ρ v (T y f)) (S F : Submodule ℂ B)
    (hS : ∀ f, f ∈ S ↔ Sm ρ f ∧ ∀ y, T y f = f)
    (hF0 : ∀ f ∈ S, (∀ z, dH ρ z f + I • dH ρ (I • s *ᵥ z) f = 0) → f ∈ F)
    (hF : ∀ z, ∀ f ∈ S, f ∈ F → dH ρ z f - I • dH ρ (I • s *ᵥ z) f ∈ F) {ι : Type} [Fintype ι] (u : ι → κ → ℂ) (d : ℕ)
    {f : B} (hf : f ∈ S) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ g ∈ F, g ∈ S ∧ wordSum (fun i => dH ρ (u i)) (fun x => ‖Φ x‖ₑ) d (f - g) < δ := by
  obtain ⟨E, J, hJ, hE, hom⟩ := GlobalTheory.T.exists_euclideanCoords_hermitian_cartanInvolution κ Q s hQ hs hp
  have hρ : IsHeis (omJ J) fun v => ρ (E v) :=
    UnitaryOsc.isHeis_comp h (E : EuclideanSpace ℂ κ →L[ℝ] (κ → ℂ)) fun x y => hom x y
  exact dense_transport hJ E (J' := fun z => I • s *ᵥ z) hE hρ hΦ T hT F hS hF0 hF u d hf hδ
end Coord
end GlobalTheory.FockDensity
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
namespace GlobalTheory.RealWeil
section Quasi
variable {X Γ : Type} [AddCommGroup X] [TopologicalSpace X] {r : Γ → X} {q : Γ → X → ℂ}
end Quasi
end GlobalTheory.RealWeil
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
namespace GlobalTheory.RealWeil
section Quasi
variable {X Γ : Type} [AddCommGroup X] [TopologicalSpace X] {r : Γ → X} {q : Γ → X → ℂ}
variable [ContinuousAdd X]
theorem coe_trB (b : X → ℂ) (w : X) (hb hn hq) (f : QB r q) :
    ((trB b w hb hn hq f).1 : X → ℂ) = fun x => b x * f.1 (x + w) := rfl
end Quasi
end GlobalTheory.RealWeil
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
namespace GlobalTheory.RealWeil
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem coe_rhoB (hψ : IsStdChar D ψ (-1)) (w : WO S T) (f : BB ψ S T) :
    ((rhoB hψ w f).1 : WO S T → ℂ) = heisO ψ S T w f.1 := coe_trB _ _ _ _ _ f
end GlobalTheory.RealWeil
end
end
section
noncomputable section
namespace GlobalTheory.FockDensity
section Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.Size GlobalTheory.ChainFr GlobalTheory.FockCompare GlobalTheory.OrientedHeis
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D}
variable (h : Chart θ σ) (hψ : IsStdChar D ψ (-1))
include h
theorem mem_level {U : AddSubgroup (WO V W)} (hU : IsOpen (U : Set (WO V W))) (G : BB ψ V W) :
    G ∈ (thetaLevel ψ V W U).comap (coeL ψ V W) ↔ GlobalTheory.RealWeil.Sm (rhoV hψ σ V W) G ∧
      ∀ u ∈ U, u.map (infPart D) = 0 → rhoB hψ u G = G := by
  refine ⟨fun hG => ⟨sm_of_theta h hψ G hG.1, fun u hu h0 => QB_ext fun x => ?_⟩, fun hG => ?_⟩
  · rw [coe_rhoB]
    exact congrFun (hG.2 u hu h0) x
  · have e : ∀ u ∈ U, u.map (infPart D) = 0 → heisO ψ V W u G.1 = G.1 := fun u hu h0 => by
      rw [← coe_rhoB hψ, hG.2 u hu h0]
    exact ⟨theta_of_sm h hψ G hG.1 ⟨U, hU, e⟩, e⟩
end Theta
end GlobalTheory.FockDensity
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.VacUnique
namespace GlobalTheory.RealSymplForm
section Mat
open scoped ComplexOrder MatrixOrder
variable {k m n : ℕ}
theorem cartanInvolution_inv_eq_self {G s : Matrix (Fin k) (Fin k) ℂ} (h : IsCartanInv G s) : s⁻¹ = s :=
  Matrix.inv_eq_left_inv h.1
end Mat
end GlobalTheory.RealSymplForm
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.VacUnique
namespace GlobalTheory.RealSymplForm
section Mat
open scoped ComplexOrder MatrixOrder
variable {k m n : ℕ}
theorem cartan_inv_mul {G s : Matrix (Fin k) (Fin k) ℂ} (h : IsCartanInv G s) : (G * s)⁻¹ = s * G⁻¹ := by
  rw [Matrix.mul_inv_rev, cartanInvolution_inv_eq_self h]
end Mat
end GlobalTheory.RealSymplForm
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
namespace GlobalTheory.RealWeil
section Mat
variable {O : Type} [Fintype O] [DecidableEq O] {m n : ℕ}
end Mat
end GlobalTheory.RealWeil
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
namespace GlobalTheory.RealWeil
section Mat
variable {O : Type} [Fintype O] [DecidableEq O] {m n : ℕ}
omit [Fintype O]
end Mat
end GlobalTheory.RealWeil
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
namespace GlobalTheory.RealWeil
section Mat
variable {O : Type} [Fintype O] [DecidableEq O] {m n : ℕ}
theorem blockDiagonal_mulVec {κ : Type} [Fintype κ] (M : O → Matrix κ κ ℂ) (v : κ × O → ℂ) (i : κ) (τ : O) :
    (blockDiagonal M *ᵥ v) (i, τ) = (M τ *ᵥ fun j => v (j, τ)) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
end Mat
end GlobalTheory.RealWeil
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
namespace GlobalTheory.RealWeil
section Mat
variable {O : Type} [Fintype O] [DecidableEq O] {m n : ℕ}
theorem blk_posDef {b : O → Matrix (Fin m) (Fin m) ℂ} {a : O → Matrix (Fin n) (Fin n) ℂ} (hb : ∀ τ, (b τ).PosDef)
    (ha : ∀ τ, (a τ).PosDef) : (blk b a).PosDef := by
  have hk : ∀ τ, (b τ ⊗ₖ (a τ)ᵀ).PosDef := fun τ => (hb τ).kronecker (ha τ).transpose
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · unfold IsHermitian blk
    rw [blockDiagonal_conjTranspose]
    congr 1
    funext τ
    exact (hk τ).1
  · have e : star x ⬝ᵥ blk b a *ᵥ x = ∑ τ, star (fun j => x (j, τ)) ⬝ᵥ (b τ ⊗ₖ (a τ)ᵀ) *ᵥ fun j => x (j, τ) := by
      rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun i _ => ?_
      rw [blk, blockDiagonal_mulVec]
      rfl
    rw [e]
    obtain ⟨⟨i, τ⟩, h⟩ := Function.ne_iff.1 hx
    exact Finset.sum_pos' (fun τ _ => (hk τ).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨τ, Finset.mem_univ _, (hk τ).dotProduct_mulVec_pos (Function.ne_iff.2 ⟨i, h⟩)⟩
end Mat
end GlobalTheory.RealWeil
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
namespace GlobalTheory.RealWeil
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem two_im_pos (τ : D.what₂.Tau) : (0 : ℂ) < ((2 * (tauE D τ D.host.xi0).im : ℝ) : ℂ) := by
  have := xi_zero_im_pos D τ
  exact Complex.zero_lt_real.2 (by linarith)
end GlobalTheory.RealWeil
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
namespace GlobalTheory.RealWeil
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
open Classical
theorem HM_cartan {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ}
    {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ} (hS : ∀ τ, IsCartanInv (gramAt D S τ) (sS τ))
    (hT : ∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) :
    blk sT sS * blk sT sS = 1 ∧ (HM S T * blk sT sS).PosDef := by
  constructor
  · rw [blk_mul]
    simp only [fun τ => (hS τ).1, fun τ => (hT τ).1]
    exact blk_one
  · unfold HM
    rw [blk_mul]
    refine blk_posDef (fun τ => ?_) fun τ => ?_
    · rw [Matrix.smul_mul]
      exact (hT τ).2.2.smul (two_im_pos τ)
    · rw [← GlobalTheory.RealSymplForm.cartan_inv_mul (hS τ)]
      exact (hS τ).2.2.inv
end GlobalTheory.RealWeil
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
namespace GlobalTheory.RealWeil
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem HM_herm : (HM S T)ᴴ = HM S T := by
  classical
  unfold HM
  rw [blk_conjTranspose]
  congr 1 <;> funext τ
  · rw [conjTranspose_smul, GlobalTheory.SmoothForms.RealPts.gramAt_herm]
    simp
  · rw [conjTranspose_nonsing_inv, GlobalTheory.SmoothForms.RealPts.gramAt_herm]
end GlobalTheory.RealWeil
end
end
section
noncomputable section
namespace GlobalTheory.FockDensity
section Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.Size GlobalTheory.ChainFr GlobalTheory.FockCompare GlobalTheory.OrientedHeis
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D}
variable (h : Chart θ σ) (hψ : IsStdChar D ψ (-1))
include h
theorem dense_vec (A : Fr V) (B : Fr W) {U : AddSubgroup (WO V W)} (hU : IsOpen (U : Set (WO V W)))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (Φ : BB ψ V W →L[ℂ] H)
    (hΦ : ∀ w G, ‖Φ (rhoB hψ w G)‖ = ‖Φ G‖) {ι : Type} [Fintype ι] (u : ι → Ix V W → ℂ) (d : ℕ) {f : BB ψ V W}
    (hf : f ∈ (thetaLevel ψ V W U).comap (coeL ψ V W)) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ g ∈ (fockSpan ψ θ A B U).comap (coeL ψ V W), g ∈ (thetaLevel ψ V W U).comap (coeL ψ V W) ∧
      wordSum (fun i => dH (rhoV hψ σ V W) (u i)) (fun x => ‖Φ x‖ₑ) d (f - g) < δ := by
  have hc := HM_cartan (Model.isCartanInv_cart A) (Model.isCartanInv_cart B)
  refine dense_coord HM_herm hc.1 hc.2 (isHeis_rhoB h hψ) Φ (fun v => hΦ _)
    (fun u : {u : WO V W // u ∈ U ∧ u.map (infPart D) = 0} => rhoB hψ u.1) (fun u => rhoB_comm h hψ u.2.2) _ _
    (fun G => (mem_level h hψ hU G).trans
      (and_congr_right' ⟨fun a u => a u.1 u.2.1 u.2.2, fun a u h1 h2 => a ⟨u, h1, h2⟩⟩))
    (fun G hG hv => ?_) (fun z G hG hF => ?_) u d hf hδ
  · have hs := ((mem_level h hψ hU G).1 hG).1
    refine Submodule.subset_span ⟨coeL ψ V W G, 1, ⟨hG.1, fun τ y => ?_⟩, hG, (GlobalTheory.FockIndep.pure_one _).symm⟩
    have := congrArg (coeL ψ V W) (hv (atPl τ y))
    rwa [cplx_atPl, map_add, map_smul, coe_dH_atPl h hψ hs, coe_dH_atPl h hψ hs, map_zero] at this
  · have hs := ((mem_level h hψ hU G).1 hG).1
    rw [Submodule.mem_comap, map_sub, map_smul, coe_dH h hψ hs, coe_dH h hψ hs, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine sum_mem fun τ _ => ?_
    rw [cpt_cplx]
    exact crea_mem h hψ A B U τ _ hF
end Theta
end GlobalTheory.FockDensity
end
end
section
noncomputable section
namespace GlobalTheory.FockDensity
section Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.Size GlobalTheory.ChainFr GlobalTheory.FockCompare GlobalTheory.OrientedHeis
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D}
variable (h : Chart θ σ) (hψ : IsStdChar D ψ (-1))
include h
omit h
theorem fockDense : ∀ D : D7, GlobalTheory.ChainFr.FockDense D := by
  intro D V W A B θ ψ hψ hθ μ 𝓕 hm f hf
  obtain ⟨σ, h⟩ := GlobalTheory.RealLineAt.exists_inverse_chart hθ
  obtain ⟨U, hU, hl⟩ := hf.level
  refine ⟨U, hU, ⟨hf, hl⟩, fun d δ hδ => ?_⟩
  obtain ⟨-, i2, i3, i4, i5, -⟩ := GlobalTheory.AdelicMatrixLattice.lattice D W V
  haveI : BorelSpace (WO V W) := ⟨rfl⟩
  haveI : IsFiniteMeasure (μ.restrict 𝓕) := ⟨by rw [Measure.restrict_apply_univ, hm.2.2]; exact ENNReal.one_lt_top⟩
  have e0 : coeL ψ V W (toB hψ f hf) = f := coe_toB hψ f hf
  have hF : toB hψ f hf ∈ (thetaLevel ψ V W U).comap (coeL ψ V W) := by
    rw [Submodule.mem_comap, e0]
    exact ⟨hf, hl⟩
  obtain ⟨g, h1, h2, h3⟩ := dense_vec h hψ A B hU (toL2 _ _ (μ.restrict 𝓕))
    (fun v G => by
      rw [← enorm_sq_inj, ← lintegral_norm_sq_eq_toL2, ← lintegral_norm_sq_eq_toL2]
      exact lintegral_rhoB hψ μ 𝓕 hm.1 hm.2.1 _ G)
    (fun a : D.what₂.Tau × Fin W.rank × Fin V.rank × Bool =>
      atPl a.1 (Matrix.single a.2.1 a.2.2.1 (if a.2.2.2 then Complex.I else 1))) d hF hδ
  refine ⟨coeL ψ V W g, h1, h2, lt_of_eq_of_lt ?_ h3⟩
  have e1 : ∀ G : BB ψ V W, l2O μ 𝓕 (coeL ψ V W G) = ‖toL2 _ _ (μ.restrict 𝓕) G‖ₑ := fun G =>
    (eLpNorm_congr_ae (BoundedContinuousFunction.coeFn_toLp 2 (μ.restrict 𝓕) ℂ G.1)).symm.trans (Lp.enorm_def _).symm
  have e2 : f - coeL ψ V W g = coeL ψ V W (toB hψ f hf - g) := by rw [LinearMap.map_sub, e0]
  simp only [sobO, wordSum, e2, coe_word h hψ hU _ (sub_mem hF h2), e1]
end Theta
end GlobalTheory.FockDensity
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section GeneralLinearIntegers
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
end GeneralLinearIntegers
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section GeneralLinearIntegers
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {n : Type} [Fintype n] [DecidableEq n]
end GeneralLinearIntegers
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section GeneralLinearIntegers
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {n : Type} [Fintype n] [DecidableEq n]
end GeneralLinearIntegers
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section GeneralLinearIntegers
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
end GeneralLinearIntegers
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section GeneralLinearIntegers
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
end GeneralLinearIntegers
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section GeneralLinearIntegers
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {n : Type} [Fintype n] [DecidableEq n]
end GeneralLinearIntegers
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section GeneralLinearIntegers
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {n : Type} [Fintype n] [DecidableEq n]
end GeneralLinearIntegers
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section Unitary
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V W : HSp D)
end Unitary
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section Unitary
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V W : HSp D)
end Unitary
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section Unitary
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V W : HSp D)
end Unitary
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section Unitary
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V W : HSp D)
end Unitary
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section Unitary
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V W : HSp D)
end Unitary
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section Unitary
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V W : HSp D)
end Unitary
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section Unitary
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V W : HSp D)
end Unitary
end GlobalTheory.Grow
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField
open GlobalTheory.Grow GlobalTheory.Mem.AutSpace
open GlobalTheory.Ker (ipO)
open scoped TensorProduct ENNReal ComplexConjugate
namespace GlobalTheory.Size
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Theta
open GlobalTheory.OrientedHeis
variable {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) {V W : HSp D}
  (μ : Measure (WO V W)) (𝓕 : Set (WO V W))
variable {ψ θ μ 𝓕} {f f' f'' : WO V W → ℂ}
theorem memLp_theta (hψ : IsStdChar D ψ (-1)) (hμ : μ.IsAddHaarMeasure) (h𝓕 : IsAddFundamentalDomain (ratL W V) 𝓕 μ)
    (h : IsThetaFunO ψ V W f) : MemLp f 2 (μ.restrict 𝓕) := by
  have : BorelSpace (WO V W) := ⟨rfl⟩
  have : IsFiniteMeasure (μ.restrict 𝓕) := isFiniteMeasure_restrict.2 (measure_dom hμ h𝓕).2
  obtain ⟨C, hC⟩ := theta_bounded hψ h
  exact .of_bound h.cont.measurable.aestronglyMeasurable C (.of_forall hC)
end Theta
end GlobalTheory.Size
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField
open GlobalTheory.Grow GlobalTheory.Mem.AutSpace
open GlobalTheory.Ker (ipO)
open scoped TensorProduct ENNReal ComplexConjugate
namespace GlobalTheory.Size
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Theta
open GlobalTheory.OrientedHeis
variable {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) {V W : HSp D}
  (μ : Measure (WO V W)) (𝓕 : Set (WO V W))
variable {ψ θ μ 𝓕} {f f' f'' : WO V W → ℂ}
theorem l2NormOnFundamentalDomain_thetaFunction_ne_top (hψ : IsStdChar D ψ (-1)) (hμ : μ.IsAddHaarMeasure) (h𝓕 : IsAddFundamentalDomain (ratL W V) 𝓕 μ)
    (h : IsThetaFunO ψ V W f) : l2O μ 𝓕 f ≠ ∞ := (memLp_theta hψ hμ h𝓕 h).2.ne
end Theta
end GlobalTheory.Size
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField
open GlobalTheory.Grow GlobalTheory.Mem.AutSpace
open GlobalTheory.Ker (ipO)
open scoped TensorProduct ENNReal ComplexConjugate
namespace GlobalTheory.Size
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Words
variable {ι X : Type} (A : ι → X → X) (p : X → ℝ≥0∞)
variable [Fintype ι]
variable {A p}
theorem wordSum_ne_top_iff {d : ℕ} {x : X} :
    wordSum A p d x ≠ ∞ ↔ ∀ l : List ι, l.length ≤ d → p (wordAct A l x) ≠ ∞ :=
  ⟨fun h _ hl => ne_top_of_le_ne_top h (le_wordSum hl x), fun h =>
    ENNReal.sum_ne_top.2 fun k hk => ENNReal.sum_ne_top.2 fun a _ =>
      h _ (by simpa using Nat.le_of_lt_succ (Finset.mem_range.1 hk))⟩
end Words
end GlobalTheory.Size
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField
open GlobalTheory.Grow GlobalTheory.Mem.AutSpace
open GlobalTheory.Ker (ipO)
open scoped TensorProduct ENNReal ComplexConjugate
namespace GlobalTheory.Size
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Sob
open GlobalTheory.OrientedHeis GlobalTheory.FockCompare
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D}
  {μ : Measure (WO V W)} {𝓕 : Set (WO V W)} {f f' : WO V W → ℂ}
end Sob
end GlobalTheory.Size
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField
open GlobalTheory.Grow GlobalTheory.Size
open scoped ENNReal NNReal
namespace GlobalTheory.IndefiniteRowSideFullHecke.ThetaKernelGrowth
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.IndefiniteRowSideFullHecke.ThetaKernelGrowth
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped ComplexConjugate
namespace GlobalTheory.UpArrowApprox
theorem approx : GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.LiftsCuspidal → GlobalTheory.FunPr.Hypotheses₂ → ∀ (D : D7), GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.Sizes D → ∀ (G₀ : Type) [Group G₀] [Fintype G₀] (Pl0 T : Type) (A : FamIn D.what₂.LL G₀ Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (G : GlobalTheory.Grid.GridPre R), GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.RowBase R → G.Is → ∀ i, i < D.R.m → ∀ Φ, IsThetaFunO R.ψ (GlobalTheory.Grid.neg (G.P (i + 1)).V) (G.P i).V Φ → ∀ F : (G.P i).Maps, F ∈ (G.P i).Cusp R.θ → ∀ v : SmT (G.P i).M, (∀ h, IntegrableOn (fun g => starRingEnd ℂ (thetaKO (G.dn i).ω h g Φ) * F v g) (G.mP i).fd (G.mP i).ν) → ∀ C : Set (GA D (G.P (i + 1)).V), IsCompact C → ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (f : Fin n → (WO (G.P (i + 1)).V (G.P i).V → ℂ)) (p : Fin n → GlobalTheory.Grid.Pol (G.P (i + 1)) (G.P i)), (∀ l, GlobalTheory.Grid.IsFinVec R.ψ R.θ true (G.P (i + 1)) (G.P i) (f l)) ∧ ∀ h ∈ C, ‖(∫ g in (G.mP i).fd, starRingEnd ℂ (thetaKO (G.dn i).ω h g Φ) * F v g ∂(G.mP i).ν) - ∑ l, ∫ g in (G.mP i).fd, starRingEnd ℂ (thetaKO (G.dn i).ω h g (GlobalTheory.Grid.fock R.ψ R.θ true (G.P (i + 1)) (G.P i) (f l) (p l))) * F v g ∂(G.mP i).ν‖ < ε := by
  intro hLC hP D hSz G₀ _ _ Pl0 T A Ks _ _ _ R G hR hG i hi Φ hΦ F hF v hint C hC ε hε
  have hθ : IsInfFam R.θ := hR.inf
  have hω := (hG.arrows.dn i hi).weil
  have hψ : IsStdChar D R.ψ (-1) := IsWeilDatumO.std hω
  have hm := (hG.meas.P i hi.le).2 (by omega)
  have hCA := hLC D hSz G₀ Pl0 T A Ks R G hR hG
  obtain ⟨-, -, hFr⟩ := GlobalTheory.ChainOnto.MultRapid.multT_apply_rapidDec hP.cuspRapidDecay D _ _ _ R.θ hθ _ _ F hF v
  obtain ⟨μ, 𝓕, hμ⟩ := GlobalTheory.Size.exists_isCovolOne (GlobalTheory.Grid.neg (G.P (i + 1)).V) (G.P i).V
  obtain ⟨U, hU, hΦU, hdense⟩ := GlobalTheory.FockDensity.fockDense D _ _
    (GlobalTheory.PairLift.frSgn true (GlobalTheory.ChainFr.Fr.ofModel (G.P (i + 1)).M)) (GlobalTheory.ChainFr.Fr.ofModel (G.P i).M) R.θ R.ψ hψ hθ
    μ 𝓕 hμ Φ hΦ
  obtain ⟨a, d, H⟩ := GlobalTheory.KernelSeminorm.thetaGrowth D (GlobalTheory.Grid.neg (G.P (i + 1)).V).rank (G.P i).V.rank
  obtain ⟨K, hK0, hK⟩ := (H (GlobalTheory.Grid.neg (G.P (i + 1)).V) (G.P i).V rfl rfl).real R.ψ hθ hU
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ h ∈ C,
      GlobalTheory.Grow.height (GlobalTheory.Grid.neg (G.P (i + 1)).V) ((GlobalTheory.Grid.ofSgn true (G.P (i + 1)).V).symm h) ≤ M := by
    obtain ⟨M, hM⟩ := hC.bddAbove_image
      ((GlobalTheory.Grow.continuous_height _).comp (GlobalTheory.Grid.continuous_ofSgn_symm true _)).continuousOn
    exact ⟨M, fun h hh => hM ⟨h, hh, rfl⟩⟩
  obtain ⟨B, hB⟩ := hFr.decay a
  have hfin : (G.mP i).ν (G.mP i).fd < ⊤ := GlobalTheory.CuspDecay.measure_lt_top GlobalTheory.Mem.VolFin.finVol _ _ _ hm.1.1 hm.2
  set L : ℝ := K * max M 1 ^ a * 2 ^ a * max B 0 * ((G.mP i).ν (G.mP i).fd).toReal with hL
  have hL0 : 0 ≤ L := by
    have : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right _ _)
    have : 0 ≤ max B 0 := le_max_right _ _
    positivity
  have hδ : 0 < ε / (2 * (L + 1)) := div_pos hε (by linarith)
  obtain ⟨g₀, hg₀, hg₀U, hg₀d⟩ := hdense d (ENNReal.ofReal (ε / (2 * (L + 1)))) (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨n, c, w, hw⟩ := Submodule.mem_span_set'.1 hg₀
  choose f₀ P hvac hlev hgeq using fun l => (w l).2
  refine ⟨n, f₀, fun l => c l • P l, fun l => isFinVec_of_isVacF (hvac l), fun h hh => ?_⟩
  have hsum : g₀ = ∑ l, GlobalTheory.Grid.fock R.ψ R.θ true (G.P (i + 1)) (G.P i) (f₀ l) (c l • P l) := by
    rw [← hw]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hgeq l, ← ptF_eq_fock]
    simp only [GlobalTheory.ChainFr.ptF, map_smul]
  have he : Φ - g₀ ∈ GlobalTheory.Size.thetaLevel R.ψ (GlobalTheory.Grid.neg (G.P (i + 1)).V) (G.P i).V U := sub_mem hΦU hg₀U
  have hint' : ∀ l, IntegrableOn (fun g => starRingEnd ℂ (thetaKO (G.dn i).ω h g
      (GlobalTheory.Grid.fock R.ψ R.θ true (G.P (i + 1)) (G.P i) (f₀ l) (c l • P l))) * F v g) (G.mP i).fd (G.mP i).ν :=
    fun l => ((hCA.up i hi (f₀ l) (isFinVec_of_isVacF (hvac l)) F hF).choose_spec.2 (c l • P l) v h).1
  have hlin : ∀ g, starRingEnd ℂ (thetaKO (G.dn i).ω h g Φ) * F v g -
      ∑ l, starRingEnd ℂ (thetaKO (G.dn i).ω h g
        (GlobalTheory.Grid.fock R.ψ R.θ true (G.P (i + 1)) (G.P i) (f₀ l) (c l • P l))) * F v g =
      starRingEnd ℂ (thetaKO (G.dn i).ω h g (Φ - g₀)) * F v g := by
    intro g
    rw [hsum]
    simp only [thetaKO, map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, sub_mul, Finset.sum_mul]
  rw [← integral_finset_sum _ fun l _ => hint' l, ← integral_sub (hint h) (integrable_finset_sum _ fun l _ => hint' l)]
  have e0 : (∫ g in (G.mP i).fd, (starRingEnd ℂ (thetaKO (G.dn i).ω h g Φ) * F v g -
      ∑ l, starRingEnd ℂ (thetaKO (G.dn i).ω h g
        (GlobalTheory.Grid.fock R.ψ R.θ true (G.P (i + 1)) (G.P i) (f₀ l) (c l • P l))) * F v g) ∂(G.mP i).ν) =
      ∫ g in (G.mP i).fd, starRingEnd ℂ (thetaKO (G.dn i).ω h g (Φ - g₀)) * F v g ∂(G.mP i).ν := by
    congr 1
    funext g
    exact hlin g
  rw [e0]

  set s : ℝ := (GlobalTheory.Size.sobO R.ψ R.θ μ 𝓕 d (Φ - g₀)).toReal with hs
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  set h' := (GlobalTheory.Grid.ofSgn true (G.P (i + 1)).V).symm h with hh'
  have hpt : ∀ g, ‖starRingEnd ℂ (thetaKO (G.dn i).ω h g (Φ - g₀)) * F v g‖ ≤ K * max M 1 ^ a * 2 ^ a * max B 0 * s := by
    intro g
    have e1 : thetaKO (G.dn i).ω h g (Φ - g₀) = thetaKO ((G.dn i).ω.toSgn true) h' g (Φ - g₀) :=
      GlobalTheory.UpArrowConv.thetaKO_toSgn _ _ _ _
    have hbd : ∀ g, ‖thetaKO ((G.dn i).ω.toSgn true) h' g (Φ - g₀)‖ ≤
        (K * s * GlobalTheory.Grow.height (GlobalTheory.Grid.neg (G.P (i + 1)).V) h' ^ a) * GlobalTheory.Grow.height (G.P i).V g ^ a := fun g => by
      have := (hK _ _ _ hω μ 𝓕 hμ _ he).2 h' g
      rw [mul_pow, ← mul_assoc] at this
      exact this
    have hq := GlobalTheory.Grow.norm_le_quotHeight_pow (f := fun g => thetaKO ((G.dn i).ω.toSgn true) h' g (Φ - g₀))
      (GlobalTheory.UpArrowConv.thetaKO_left_snd hω he.1 h') hbd g
    rw [norm_mul, RCLike.norm_conj, e1]
    have hh1 : GlobalTheory.Grow.height (GlobalTheory.Grid.neg (G.P (i + 1)).V) h' ^ a ≤ max M 1 ^ a :=
      pow_le_pow_left₀ (GlobalTheory.Grow.height_pos _ _).le ((hM h hh).trans (le_max_left _ _)) a
    have hFB : ‖F v g‖ * GlobalTheory.Grow.quotHeight (G.P i).V g ^ a ≤ max B 0 := (hB g).trans (le_max_left _ _)
    have a0 : 0 ≤ K * s * GlobalTheory.Grow.height (GlobalTheory.Grid.neg (G.P (i + 1)).V) h' ^ a * 2 ^ a :=
      mul_nonneg (mul_nonneg (mul_nonneg hK0 hs0) (pow_nonneg (GlobalTheory.Grow.height_pos _ _).le _)) (by positivity)
    have a1 : K * s * GlobalTheory.Grow.height (GlobalTheory.Grid.neg (G.P (i + 1)).V) h' ^ a * 2 ^ a ≤ K * s * max M 1 ^ a * 2 ^ a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh1 (mul_nonneg hK0 hs0)) (by positivity)
    calc ‖thetaKO ((G.dn i).ω.toSgn true) h' g (Φ - g₀)‖ * ‖F v g‖
        ≤ K * s * GlobalTheory.Grow.height (GlobalTheory.Grid.neg (G.P (i + 1)).V) h' ^ a * 2 ^ a *
            GlobalTheory.Grow.quotHeight (G.P i).V g ^ a * ‖F v g‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      _ = K * s * GlobalTheory.Grow.height (GlobalTheory.Grid.neg (G.P (i + 1)).V) h' ^ a * 2 ^ a *
            (‖F v g‖ * GlobalTheory.Grow.quotHeight (G.P i).V g ^ a) := by ring
      _ ≤ K * s * max M 1 ^ a * 2 ^ a * max B 0 :=
          mul_le_mul a1 hFB (mul_nonneg (norm_nonneg _) (pow_nonneg (GlobalTheory.Grow.quotHeight_pos _ _).le _))
            (a0.trans a1)
      _ = K * max M 1 ^ a * 2 ^ a * max B 0 * s := by ring
  refine (norm_setIntegral_le_of_norm_le_const hfin fun g _ => hpt g).trans_lt ?_
  have hslt : s < ε / (2 * (L + 1)) := ENNReal.toReal_lt_of_lt_ofReal hg₀d
  calc K * max M 1 ^ a * 2 ^ a * max B 0 * s * ((G.mP i).ν (G.mP i).fd).toReal = L * s := by rw [hL]; ring
    _ ≤ (L + 1) * s := by nlinarith
    _ < (L + 1) * (ε / (2 * (L + 1))) := mul_lt_mul_of_pos_left hslt (by linarith)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith
end GlobalTheory.UpArrowApprox
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.LiftsCuspidal → GlobalTheory.FunPr.Hypotheses₂ → ∀ (D : D7), GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.Sizes D → ∀ (G₀ : Type) [Group G₀] [Fintype G₀] (Pl0 T : Type) (A : FamIn D.what₂.LL G₀ Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (G : GlobalTheory.Grid.GridPre R), GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.RowBase R → G.Is → ∀ i, i < D.R.m → ∀ Φ, IsThetaFunO R.ψ (GlobalTheory.Grid.neg (G.P (i + 1)).V) (G.P i).V Φ → ∀ F : (G.P i).Maps, F ∈ (G.P i).Cusp R.θ → ∀ v : SmT (G.P i).M, (∀ h, IntegrableOn (fun g => starRingEnd ℂ (thetaKO (G.dn i).ω h g Φ) * F v g) (G.mP i).fd (G.mP i).ν) → ∀ C : Set (GA D (G.P (i + 1)).V), IsCompact C → ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (f : Fin n → (WO (G.P (i + 1)).V (G.P i).V → ℂ)) (p : Fin n → GlobalTheory.Grid.Pol (G.P (i + 1)) (G.P i)), (∀ l, GlobalTheory.Grid.IsFinVec R.ψ R.θ true (G.P (i + 1)) (G.P i) (f l)) ∧ ∀ h ∈ C, ‖(∫ g in (G.mP i).fd, starRingEnd ℂ (thetaKO (G.dn i).ω h g Φ) * F v g ∂(G.mP i).ν) - ∑ l, ∫ g in (G.mP i).fd, starRingEnd ℂ (thetaKO (G.dn i).ω h g (GlobalTheory.Grid.fock R.ψ R.θ true (G.P (i + 1)) (G.P i) (f l) (p l))) * F v g ∂(G.mP i).ν‖ < ε := by
  first | exact @GlobalTheory.UpArrowApprox.approx | exact GlobalTheory.UpArrowApprox.approx | (intros; apply GlobalTheory.UpArrowApprox.approx <;> assumption)
