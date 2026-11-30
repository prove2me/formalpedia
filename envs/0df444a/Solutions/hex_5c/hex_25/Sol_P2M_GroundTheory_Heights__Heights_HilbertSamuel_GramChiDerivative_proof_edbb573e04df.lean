-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_proof_edbb573e04df
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:43:28.332711+00:00
-- url     : https://prove2.me/submissions/f5e57256-1e71-47fd-877b-3a82ce9fb34d

import Mathlib
import Definitions.hex_f7.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGramChiDerivative
import Definitions.hex_88.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralOfBergman
import Definitions.hex_5d.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricChange
import Definitions.hex_76.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_HasDerivAtDet
import Definitions.hex_df.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGramChiDerivative
import Theorems.hex_b4.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_ptInner_lerp_d7eeeee776ba
import Theorems.hex_90.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_hasDerivAt_integral_exp_1d249bb958b0
import Theorems.hex_0f.hex_de.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_gram_posDef_c485006b5d7b
import Theorems.hex_b0.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_trace_eq_08aced5e2cce
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_81.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LogDetDerivative_intersectionNumber_baseChange_380f38d27535
import Theorems.hex_e7.hex_00.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricChange_diff_continuous_5dc98860fba7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology Metric ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M IntegralOfBergman
open scoped ComplexConjugate InnerProductSpace Matrix ComplexOrder
noncomputable section
open GramChiDerivative
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace GramChiDerivative
theorem _root_.solution : GramChiDerivative.Statement := by
  intro D X _ _ _ _ _ A L W₀ W₁ dV n V _ hV e t
  have := dV.isProb
  set u := Weight.diff W₁ W₀ with hu_def
  have hu : Continuous u := MetricChange.diff_continuous W₁ W₀
  have hE : ∀ a, (e a : Fin A.n → X → ℂ) ∈ L.sections n := fun a ↦ hV (e a).2
  let G : ℝ → Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ := fun s ↦
    gram (W₀.lerp W₁ s) dV n (fun a ↦ (e a : Fin A.n → X → ℂ))
  let G' : ℝ → Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ := fun s ↦ Matrix.of fun a b ↦
    ∫ x, ((-(n : ℝ) * u x : ℝ) : ℂ) *
      ptInner (W₀.lerp W₁ s) n (e a : Fin A.n → X → ℂ) (e b) x ∂dV.μ
  have hpos : ∀ s, (G s).PosDef := fun s ↦ gram_posDef (W₀.lerp W₁ s) dV hV e
  have hder : ∀ s a b, HasDerivAt (fun r ↦ G r a b) (G' s a b) s := by
    intro s a b
    have hG : (fun r ↦ G r a b) = fun r ↦ ∫ x, ptInner W₀ n (e a : Fin A.n → X → ℂ) (e b) x *
        ((Real.exp (-(n : ℝ) * r * u x) : ℝ) : ℂ) ∂dV.μ := by
      funext r
      simp only [G, gram, Matrix.of_apply]
      congr 1
      funext x
      exact ptInner_lerp W₀ W₁ n _ _ r x
    rw [hG]
    refine (hasDerivAt_integral_exp (μ := dV.μ) (continuous_ptInner W₀ (hE a) (hE b)) hu
      (-(n : ℝ)) s).congr_deriv ?_
    simp only [G', Matrix.of_apply]
    congr 1
    funext x
    rw [ptInner_lerp]
    push_cast
    ring
  have h := LogDetDerivative.intersectionNumber_baseChange (Module.finrank ℂ V) G G' hpos hder t
  have htr : ((G t)⁻¹ * G' t).trace =
      ∫ x, ((-(n : ℝ) * u x : ℝ) : ℂ) * (bergman (W₀.lerp W₁ t) dV V n x : ℂ) ∂dV.μ :=
    trace_eq (W₀.lerp W₁ t) dV hV e _ (Complex.continuous_ofReal.comp (continuous_const.mul hu))
  refine h.congr_deriv ?_
  rw [htr]
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  ring
end GramChiDerivative
end GroundTheory.Heights₂.Heights.HilbertSamuel
