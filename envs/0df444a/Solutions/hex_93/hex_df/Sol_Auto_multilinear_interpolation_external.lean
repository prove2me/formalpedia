-- Prove2me | solution 1 for Auto.multilinear_interpolation_external
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:27:58.102609+00:00
-- url     : https://prove2.me/submissions/934da7c6-706c-4449-85d5-822729ae202d

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_71.hex_06.Thm_Auto_aux_interpolatedExponent_ne_top
public import Theorems.hex_68.hex_42.Thm_Auto_aux_interpolatedExponent_reciprocal_sum
public import Theorems.hex_8b.hex_1f.Thm_Auto_aux_mainEndpointExponent_reciprocal_eq_endpointReciprocalVector
public import Theorems.hex_3d.hex_b8.Thm_Auto_aux_mainEndpointExponent_reciprocal_sum
public import Theorems.hex_03.hex_d7.Thm_Auto_aux_rv_complexEndpointEnergy_ofReal
public import Theorems.hex_28.hex_70.Thm_Auto_aux_rv_eLpNorm_ofReal_prod
public import Theorems.hex_c3.hex_50.Thm_Auto_aux_endpoint_core_bound_from_schwartz
public import Theorems.hex_d5.hex_4f.Thm_Auto_aux_multilinear_interpolation_endpointPolytope_sq_of_packed_of_reciprocal
public import Theorems.hex_c8.hex_a1.Thm_Auto_aux_target_packed_core_bound_of_totalized
public import Theorems.hex_18.hex_81.Thm_Auto_aux_target_packed_core_bound
public import Theorems.hex_ad.hex_54.Thm_Auto_aux_extendLpCMLMToSimpleFuncIntegrable_apply_of_integrable
public import Theorems.hex_33.hex_cb.Thm_Auto_aux_extendLpCMLMToSimpleFuncIntegrable_enorm_eq_zero_of_eLpNorm_eq_zero
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i)
    (hpoly : (fun i ↦ ((p i)⁻¹).toReal) ∈ endpointPolytope n)
    (J : ℕ) (hJ : 0 < J) (t : Fin (J + 1) → ℝ)
    (_ht : StrictMono t) (htpos : ∀ j, 0 < t j)
    (hendpoint : ∀ (π : Equiv.Perm (Fin n))
        (g : Fin n → SchwartzMap (rteRealVector n) ℝ),
      endpointEnergy J t unitIntervalKernel (fun i x ↦ g i x) ≤
        ENNReal.ofReal ((2 : ℝ) ^ 666) * ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (g i) (mainEndpointExponent n (π i)) volume ^ 2) :
    (∀ f : Fin n → rteRealVector n → ℂ, (∀ i, MemLp (f i) (p i) volume) →
      complexEndpointEnergy J t unitIntervalKernel f ≤
        ENNReal.ofReal (C_interpolated_real_variable_estimate n) *
          ENNReal.ofReal (jumpGrowth n J) *
            ∏ i, eLpNorm (f i) (p i) volume ^ 2) ∧
    (∀ f : Fin n → rteRealVector n → ℝ, (∀ i, MemLp (f i) (p i) volume) →
      endpointEnergy J t unitIntervalKernel f ≤
        ENNReal.ofReal (C_interpolated_real_variable_estimate n) *
          ENNReal.ofReal (jumpGrowth n J) *
            ∏ i, eLpNorm (f i) (p i) volume ^ 2) := by
  cases n with
  | zero => omega
  | succ n =>
    let : ∀ i, Fact (1 ≤ p i) := fun i => ⟨hp i⟩
    have hp_top : ∀ i, p i ≠ ∞ :=
      aux_interpolatedExponent_ne_top hn p hp hpoly
    have hsum : ∑ i, (p i)⁻¹ = (2 : ENNReal)⁻¹ :=
      aux_interpolatedExponent_reciprocal_sum hn p hp hpoly
    let D : ℝ := C_interpolated_real_variable_estimate (n + 1) *
      jumpGrowth (n + 1) J
    have hD : 0 < D := by
      dsimp [D]
      apply _root_.mul_pos
      · unfold C_interpolated_real_variable_estimate
        positivity
      · unfold jumpGrowth
        apply Real.rpow_pos_of_pos
        exact_mod_cast hJ
    let B := Auto.aux_extendLpCMLMToSimpleFuncIntegrable
      p volume hp_top (RawStability.aux_endpointLpCMLM p hp_top hsum t htpos)
    have hsimple : ∀ g : Fin (n + 1) → SimpleFunc (rteRealVector (n + 1)) ℂ,
        (∀ i, Integrable (g i : rteRealVector (n + 1) → ℂ) volume) →
          ‖B g‖ₑ ^ 2 ≤ ENNReal.ofReal D * ∏ i,
            eLpNorm (g i : rteRealVector (n + 1) → ℂ) (p i) volume ^ 2 := by
      intro g hg
      have hendpoint' : ∀ (π : Equiv.Perm (Fin (n + 1)))
          (r : Fin (n + 1) → SimpleFunc (rteRealVector (n + 1)) ℂ),
          (∀ i, Integrable (r i : rteRealVector (n + 1) → ℂ) volume) →
            ‖B r‖ₑ ^ 2 ≤ ENNReal.ofReal D * ∏ i,
              eLpNorm (r i : rteRealVector (n + 1) → ℂ)
                (mainEndpointExponent (n + 1) (π i)) volume ^ 2 := by
        intro π r hr
        have hB : B r =
            RawStability.aux_endpointLpCMLM p hp_top hsum t htpos
              (fun i ↦ ((SimpleFunc.memLp_iff_integrable
                (Auto.aux_simpleFuncExponent_ne_zero
                  (p := p i)) (hp_top i)).mpr (hr i)).toLp (r i)) := by
          dsimp [B]
          rw [
            aux_extendLpCMLMToSimpleFuncIntegrable_apply_of_integrable
              p volume hp_top (RawStability.aux_endpointLpCMLM p hp_top hsum t htpos)
              r hr]
        rw [hB]
        exact aux_endpoint_core_bound_from_schwartz hn hJ p hp_top hsum t htpos π
          (aux_mainEndpointExponent_reciprocal_sum hn π) (hendpoint π) r hr
      have hzero : ∀ (u : Fin (n + 1) → ℝ),
          (∀ i, 0 < u i ∧ u i ≤ 1) →
            ∀ (r : Fin (n + 1) → SimpleFunc (rteRealVector (n + 1)) ℂ)
              (i : Fin (n + 1)),
              eLpNorm (r i : rteRealVector (n + 1) → ℂ)
                (Auto.multilinearExponentOfReciprocal u i) volume = 0 →
                ‖B r‖ₑ = 0 := by
        intro u hu r i hzero
        dsimp [B]
        exact
          aux_extendLpCMLMToSimpleFuncIntegrable_enorm_eq_zero_of_eLpNorm_eq_zero
            p volume hp_top (RawStability.aux_endpointLpCMLM p hp_top hsum t htpos)
            u hu r i hzero
      exact aux_multilinear_interpolation_endpointPolytope_sq_of_packed_of_reciprocal
        p hp hp_top hpoly B D hD
        (fun i ↦ aux_mainEndpointExponent_reciprocal_eq_endpointReciprocalVector hn i)
        hendpoint' hzero g hg
    have hcore := aux_target_packed_core_bound_of_totalized p hp_top hsum t htpos D hsimple
    have hcomplex : ∀ f : Fin (n + 1) → rteRealVector (n + 1) → ℂ,
        (∀ i, MemLp (f i) (p i) volume) →
          complexEndpointEnergy J t unitIntervalKernel f ≤
            ENNReal.ofReal (C_interpolated_real_variable_estimate (n + 1)) *
              ENNReal.ofReal (jumpGrowth (n + 1) J) *
                ∏ i, eLpNorm (f i) (p i) volume ^ 2 := by
      intro f hf
      have h := aux_target_packed_core_bound p hp_top hsum t htpos D hD.le hcore f hf
      have hC : 0 ≤ C_interpolated_real_variable_estimate (n + 1) := by
        unfold C_interpolated_real_variable_estimate
        positivity
      simpa only [D, ENNReal.ofReal_mul hC] using h
    constructor
    · exact hcomplex
    · intro f hf
      have hfC (i : Fin (n + 1)) :
          MemLp (fun x ↦ (f i x : ℂ)) (p i) volume := by
        simpa using (hf i).continuousLinearMap_comp Complex.ofRealCLM
      calc
        endpointEnergy J t unitIntervalKernel f =
            complexEndpointEnergy J t unitIntervalKernel
              (fun i x ↦ (f i x : ℂ)) :=
          (aux_rv_complexEndpointEnergy_ofReal t unitIntervalKernel f).symm
        _ ≤ ENNReal.ofReal (C_interpolated_real_variable_estimate (n + 1)) *
            ENNReal.ofReal (jumpGrowth (n + 1) J) *
              ∏ i, eLpNorm (fun x ↦ (f i x : ℂ)) (p i) volume ^ 2 :=
          hcomplex (fun i x ↦ (f i x : ℂ)) hfC
        _ = ENNReal.ofReal (C_interpolated_real_variable_estimate (n + 1)) *
            ENNReal.ofReal (jumpGrowth (n + 1) J) *
              ∏ i, eLpNorm (f i) (p i) volume ^ 2 := by
          rw [aux_rv_eLpNorm_ofReal_prod p f]
end Auto
