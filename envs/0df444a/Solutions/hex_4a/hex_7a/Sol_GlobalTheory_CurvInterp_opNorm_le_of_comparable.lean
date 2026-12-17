-- Prove2me | solution 1 for GlobalTheory.CurvInterp.opNorm_le_of_comparable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:13:50.499478+00:00
-- url     : https://prove2.me/submissions/08a0d54b-7cc3-453e-83be-0e0fec36ecff

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_06.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDefContinuousCompactNormEquivStatement
import Definitions.hex_a2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeModelGramNormStatement
import Definitions.hex_e5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormCompactBoundStatement
import Definitions.hex_f7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureCompactBoundStatement
import Definitions.hex_a6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionDifference
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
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
theorem _root_.solution {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (h : ∀ v, a * gnorm A v ≤ gnorm B v ∧ gnorm B v ≤ b * gnorm A v)
    (T : Matrix (Fin n) (Fin n) ℂ) : opNorm B B T ≤ b / a * opNorm A A T := by
  have hT := opNorm_nonneg A A T
  refine opNorm_le_of_bound (by positivity) fun v => ?_
  have h2 := gnorm_mulVec_le hA hA.posSemidef T v
  have h3 : gnorm A v ≤ gnorm B v / a := by rw [le_div_iff₀ ha]; linarith [(h v).1]
  calc gnorm B (T *ᵥ v) ≤ b * gnorm A (T *ᵥ v) := (h _).2
    _ ≤ b * (opNorm A A T * gnorm A v) := mul_le_mul_of_nonneg_left h2 hb
    _ ≤ b * (opNorm A A T * (gnorm B v / a)) := by gcongr
    _ = b / a * opNorm A A T * gnorm B v := by ring
end GlobalTheory.CurvInterp
