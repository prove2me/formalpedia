-- Prove2me | solution 1 for GlobalTheory.Mem.LiftBound.om_growth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:17:31.355165+00:00
-- url     : https://prove2.me/submissions/1a4f24a9-b7f9-414a-89e2-e8e4b52b75f5

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorActionUnitaryPolynomialBoundStatement
import Definitions.hex_03.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeakWeilRepEqUnitSmulOscillatorRealPointsStatement
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilRepThetaFunctionPolynomialGrowthRealPoints
import Theorems.hex_ba.hex_0b.Thm_GlobalTheory_Mem_LiftBound_sum_mM_le
import Theorems.hex_3d.hex_f7.Thm_GlobalTheory_Mem_LiftBound_one_add_normInf_mul
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_53.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toB
import Theorems.hex_da.hex_18.Thm_GlobalTheory_Mem_AutSpace_normInf_nonneg
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_RealLineAt_exists_inverse_chart
import Theorems.hex_3c.hex_3e.Thm_GlobalTheory_RealWeil_HM_det
import Theorems.hex_05.hex_33.Thm_GlobalTheory_RealWeil_HM_herm
import Theorems.hex_83.hex_c0.Thm_GlobalTheory_RealWeil_coe_toB
import Theorems.hex_ea.hex_90.Thm_GlobalTheory_RealWeil_isHeis_rhoB
import Theorems.hex_19.hex_a4.Thm_GlobalTheory_RealWeil_mM_unitary
import Theorems.hex_3f.hex_64.Thm_GlobalTheory_RealWeil_sm_of_theta
import Theorems.hex_54.hex_37.Thm_GlobalTheory_SmoothForms_normInf_nonneg
import Theorems.hex_35.hex_ab.Thm_GlobalTheory_T_adelicUnitary_realPoints_structure_realPlaces
import Theorems.hex_fe.hex_13.Thm_GlobalTheory_T_hasDerivAt_oscillatorAction_unitaryPath_quadratic
import Theorems.hex_47.hex_fe.Thm_GlobalTheory_T_weakWeilRep_eq_unit_smul_oscillator_real_points
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftBound
variable {D : D7}
namespace GlobalTheory.Mem.LiftBound
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (S T : HSp D) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), GlobalTheory.Ker.IsWeak ψ S T om → ∀ θ : InfF D, IsInfFam θ → ∃ N : ℕ, ∀ f, IsThetaFunO ψ S T f → ∀ x y, ∃ C : ℝ, ∀ a ∈ GinfC S, ∀ b ∈ GinfC T, ∀ w, ‖om (x * a, y * b) f w‖ ≤ C * ((1 + normInf θ S a) * (1 + normInf θ T b)) ^ N := by
  intro D ψ hψ S T om hom θ hθ
  obtain ⟨σ, h⟩ := GlobalTheory.RealLineAt.exists_inverse_chart hθ
  obtain ⟨Ω, hosc, ⟨N, hN⟩, -⟩ :=
    GlobalTheory.T.hasDerivAt_oscillatorAction_unitaryPath_quadratic (GlobalTheory.RealWeil.Ix S T) (GlobalTheory.RealWeil.HM S T) GlobalTheory.RealWeil.HM_herm GlobalTheory.RealWeil.HM_det
      (GlobalTheory.RealWeil.BB ψ S T) (GlobalTheory.RealWeil.rhoV hψ σ S T) (GlobalTheory.RealWeil.isHeis_rhoB h hψ) (GA D S × GA D T)
      (GlobalTheory.RealWeil.mM θ S T) (GlobalTheory.RealWeil.mM_unitary hθ)
  obtain ⟨K, hK0, hK⟩ := sum_mM_le θ S T
  obtain ⟨-, -, -, -, -, s6, s7, -⟩ := (GlobalTheory.T.adelicUnitary_realPoints_structure_realPlaces D).2 θ hθ S
  obtain ⟨-, -, -, -, -, t6, t7, -⟩ := (GlobalTheory.T.adelicUnitary_realPoints_structure_realPlaces D).2 θ hθ T
  refine ⟨N, fun f hf x y => ?_⟩
  obtain ⟨k, hk, a₀, ha₀, rfl⟩ := s7 x
  obtain ⟨k', hk', b₀, hb₀, rfl⟩ := t7 y
  have hf' := hom.om_pres (k, k') f hf
  have hF : IsThetaFunO ψ S T (GlobalTheory.RealWeil.toB hψ _ hf').1 := by
    rw [GlobalTheory.RealWeil.coe_toB]; exact hf'
  obtain ⟨C, hC⟩ := hN _ (GlobalTheory.RealWeil.sm_of_theta h hψ _ hF)
  refine ⟨|C| * (K * ((1 + normInf θ S a₀) * (1 + normInf θ T b₀))) ^ N, fun a ha b hb w => ?_⟩
  have haa := mul_mem ha₀ ha
  have hbb := mul_mem hb₀ hb
  obtain ⟨c, hc, hcF⟩ := GlobalTheory.T.weakWeilRep_eq_unit_smul_oscillator_real_points D θ σ h ψ hψ S T om hom Ω hosc _ haa _ hbb
  have e : ((k * a₀ * a, k' * b₀ * b) : GA D S × GA D T) = (a₀ * a, b₀ * b) * (k, k') := by
    rw [Prod.mk_mul_mk, s6 _ haa k hk, t6 _ hbb k' hk', mul_assoc, mul_assoc]
  have e2 := hcF _ hF
  rw [GlobalTheory.RealWeil.coe_toB] at e2
  rw [e, map_mul, Module.End.mul_apply, e2, Pi.smul_apply, norm_smul, hc, one_mul]
  refine (GlobalTheory.RealWeil.norm_ev_le w _).trans ((hC _).trans ?_)
  have n1 := GlobalTheory.SmoothForms.normInf_nonneg (θ := θ) a₀
  have n2 := GlobalTheory.SmoothForms.normInf_nonneg (θ := θ) b₀
  have n3 := GlobalTheory.SmoothForms.normInf_nonneg (θ := θ) a
  have n4 := GlobalTheory.SmoothForms.normInf_nonneg (θ := θ) b
  have n5 := GlobalTheory.SmoothForms.normInf_nonneg (θ := θ) (b₀ * b)
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) ((hK _ _).trans ?_) N) (by positivity)
    (abs_nonneg C)
  rw [mul_assoc K]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  refine (mul_le_mul (one_add_normInf_mul θ S a₀ a) (one_add_normInf_mul θ T b₀ b) (by positivity)
    (by positivity)).trans_eq ?_
  ring
end GlobalTheory.Mem.LiftBound
