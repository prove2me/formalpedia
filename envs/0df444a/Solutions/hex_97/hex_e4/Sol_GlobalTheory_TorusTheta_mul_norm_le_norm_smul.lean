-- Prove2me | solution 1 for GlobalTheory.TorusTheta.mul_norm_le_norm_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:18:44.167178+00:00
-- url     : https://prove2.me/submissions/cdf7ba8e-0786-4eb6-8d54-c5e8cb949757

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIInfScaleMul
import Definitions.hex_ea.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPointwiseArchimedeanDecayBoundStatement
import Definitions.hex_3e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaSumNormLePolynomialScale
import Definitions.hex_0c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameDarbouxCoordinatesStatement
import Definitions.hex_79.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordsRationalPointsStatement
import Definitions.hex_c2.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusActionModelCoordinatesStatement
import Definitions.hex_04.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzThetaPolynomialGrowthStatement
import Definitions.hex_89.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetWittFrameSchwartzBound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
open GlobalTheory GlobalTheory.TorusTheta
namespace GlobalTheory.TorusTheta
theorem _root_.solution {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] {c' : ℝ} (hc' : 0 < c')
    (s : ι → ℝ) (hs : ∀ i, c' ≤ s i) (v : ι → V) : c' * ‖v‖ ≤ ‖fun i => s i • v i‖ := by
  rw [← le_div_iff₀' hc']
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [le_div_iff₀' hc']
  have hsi : 0 < s i := hc'.trans_le (hs i)
  calc c' * ‖v i‖ ≤ s i * ‖v i‖ := mul_le_mul_of_nonneg_right (hs i) (norm_nonneg _)
    _ = ‖s i • v i‖ := by rw [norm_smul, Real.norm_of_nonneg hsi.le]
    _ ≤ ‖fun i => s i • v i‖ := norm_le_pi_norm (fun i => s i • v i) i
end GlobalTheory.TorusTheta
