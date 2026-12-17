-- Prove2me | solution 1 for GlobalTheory.CurvInterp.opNorm_le_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:13:15.019087+00:00
-- url     : https://prove2.me/submissions/b3137a73-313d-4349-97f3-6d5230fc5bd2

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_06.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDefContinuousCompactNormEquivStatement
import Definitions.hex_a2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeModelGramNormStatement
import Definitions.hex_e5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormCompactBoundStatement
import Definitions.hex_f7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureCompactBoundStatement
import Definitions.hex_a6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionDifference
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.CurvInterp
open scoped ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.CurvInterp
open GlobalTheory.HermFrame
namespace GlobalTheory.CurvInterp
theorem _root_.solution {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} {c C : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C) (hb : ∀ v : Fin n → ℂ, c * ‖v‖ ≤ gnorm H v ∧ gnorm H v ≤ C * ‖v‖)
    (M : Matrix (Fin n) (Fin n) ℂ) : opNorm H H M ≤ C / c * ∑ a, ∑ b, ‖M a b‖ := by
  have hN : 0 ≤ ∑ a, ∑ b, ‖M a b‖ := by positivity
  refine opNorm_le_of_bound (by positivity) fun v => ?_
  have h1 : ‖M *ᵥ v‖ ≤ (∑ a, ∑ b, ‖M a b‖) * ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    calc ‖(M *ᵥ v) a‖ = ‖∑ b, M a b * v b‖ := rfl
      _ ≤ ∑ b, ‖M a b‖ * ‖v‖ := norm_sum_le_of_le _ fun b _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v b) (norm_nonneg _)
      _ = (∑ b, ‖M a b‖) * ‖v‖ := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun a => ∑ b, ‖M a b‖)
          (fun _ _ => by positivity) (Finset.mem_univ a)) (norm_nonneg _)
  have h3 : ‖v‖ ≤ gnorm H v / c := by rw [le_div_iff₀ hc]; linarith [(hb v).1]
  calc gnorm H (M *ᵥ v) ≤ C * ‖M *ᵥ v‖ := (hb _).2
    _ ≤ C * ((∑ a, ∑ b, ‖M a b‖) * ‖v‖) := mul_le_mul_of_nonneg_left h1 hC
    _ ≤ C * ((∑ a, ∑ b, ‖M a b‖) * (gnorm H v / c)) := by gcongr
    _ = C / c * (∑ a, ∑ b, ‖M a b‖) * gnorm H v := by ring
end GlobalTheory.CurvInterp
