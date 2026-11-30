-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.stSInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:29:53.508132+00:00
-- url     : https://prove2.me/submissions/dae5aa22-c891-40ea-94c0-4f0c4568328c

import Definitions.hex_53.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConvA
import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_e2.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSInt
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_9a.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_ae_prod_and
import Theorems.hex_9b.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_continuous_mulM
import Theorems.hex_c0.hex_f2.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_gN_cont_mt
import Theorems.hex_bc.hex_41.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_gN_nonneg
import Theorems.hex_32.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_isHaarOn_ae_mem
import Theorems.hex_cd.hex_bc.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_isHaarOn_sigmaFinite
import Theorems.hex_d3.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_lintegral_S_pow_AB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution (h : UnitaryGroupStructuralFacts) : StSInt := by
  intro k r Wp _ _ _ D hD b hb
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hGL, -, -, -, hCG, -⟩, -⟩ := id h
  have sW := bc_isHaarOn_sigmaFinite D.haarW
  have sN := bc_isHaarOn_sigmaFinite D.haarN
  have hfin := bc_lintegral_S_pow_AB h D (by rw [hD.μW_eq])
  have hAB1 : 1 ≤ AB k r := by
    rw [AB]; have := Nat.cast_nonneg (α := ℝ) k; have := Nat.cast_nonneg (α := ℝ) r; nlinarith
  have hmeas : Measurable (fun p : Mt k r × Mt k r => gN (Matrix.of p.2 * Matrix.of p.1) ^ (-b)) :=
    ((bc_gN_cont_mt.comp (bc_continuous_mulM.comp continuous_swap)).measurable).pow_const _
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p => Real.rpow_nonneg (bc_gN_nonneg _) _)]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
  have aeS : ∀ᵐ p1 ∂(D.μW.prod D.μN), (Matrix.of p1.1 : Mat k r) ∈ UWset k r D.z ∧
      (Matrix.of p1.2 : Mat k r) ∈ Nset k r :=
    bc_ae_prod_and (bc_isHaarOn_ae_mem D.haarW) (bc_isHaarOn_ae_mem D.haarN)
  filter_upwards [aeS] with p hp
  have hG : (Matrix.of p.2 : Mat k r) * Matrix.of p.1 ∈ GV k r := (hCG k r).mul_mem _ hp.2.1 _ hp.1.1
  change ENNReal.ofReal (gN (Matrix.of p.2 * Matrix.of p.1) ^ (-b)) ≤
    ENNReal.ofReal (gN (Matrix.of p.2 * Matrix.of p.1) ^ (-AB k r))
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (hGL k r _ hG) (by linarith))
end ReciprocityTheory.ChartRestriction.DS.Mult1
