-- Prove2me | solution 1 for GlobalTheory.Mem.Lift.exists_scalar_of_forall_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:28:22.487402+00:00
-- url     : https://prove2.me/submissions/9b9d7d28-6eb8-4307-85f8-39291e43eb0e

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_62.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionEqUnitSmulOfDiagonalCoefficientEqStatement
import Definitions.hex_47.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionScalarProductPreservedIsometryStatement
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_20.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurLemmaThetaFunctionsFromMatrixCoefficients
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Lift
namespace GlobalTheory.Mem.Lift
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V] (P : V → Prop)
    (hP : ∀ f g, P f → P g → P (f + g)) (M : Module.End ℂ V) (h : ∀ f, P f → ∃ c : ℂ, ‖c‖ = 1 ∧ M f = c • f) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f, P f → M f = c • f := by
  by_cases h0 : ∃ f₀, P f₀ ∧ f₀ ≠ 0
  · obtain ⟨f₀, hf₀, hne⟩ := h0
    obtain ⟨c, hc, ec⟩ := h f₀ hf₀
    refine ⟨c, hc, fun f hf => ?_⟩
    by_cases ha : ∃ a : ℂ, f = a • f₀
    · obtain ⟨a, rfl⟩ := ha
      rw [LinearMap.map_smul, ec, smul_comm]
    · obtain ⟨e, -, ee⟩ := h f hf
      obtain ⟨d, -, ed⟩ := h (f + f₀) (hP _ _ hf hf₀)
      rw [LinearMap.map_add, ec, ee, smul_add] at ed
      have k : (e - d) • f = (d - c) • f₀ := by
        rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, ed, add_comm]
      have hed : e - d = 0 := by
        by_contra hn
        exact ha ⟨(e - d)⁻¹ * (d - c), by rw [mul_smul, ← k, smul_smul, inv_mul_cancel₀ hn, one_smul]⟩
      rw [hed, zero_smul] at k
      have hdc : d - c = 0 := (smul_eq_zero.1 k.symm).resolve_right hne
      rw [ee, sub_eq_zero.1 hed, sub_eq_zero.1 hdc]
  · refine ⟨1, norm_one, fun f hf => ?_⟩
    have : f = 0 := by
      by_contra hn
      exact h0 ⟨f, hf, hn⟩
    rw [this, LinearMap.map_zero, smul_zero]
end GlobalTheory.Mem.Lift
