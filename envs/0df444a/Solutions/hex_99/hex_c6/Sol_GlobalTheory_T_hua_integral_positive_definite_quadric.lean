-- Prove2me | solution 1 for GlobalTheory.T.hua_integral_positive_definite_quadric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T06:40:23.271518+00:00
-- url     : https://prove2.me/submissions/31055d40-9775-423e-b788-a3d4cd0a05c9

import Mathlib
import Definitions.hex_da.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HuaIntegralPositiveDefiniteQuadric
import Mathlib
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockOrderedSumEquivTrueIndex
import Definitions.hex_fb.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HuaIntegralPositiveDefiniteQuadricStatement
import Theorems.hex_64.hex_29.Thm_GlobalTheory_HuaQuadric_quadric
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fe.hex_68.Thm_GlobalTheory_SS_ArcInf_TwoVar_shear
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.HodgeDomain GlobalTheory.TrueCx GlobalTheory.FlagFibre
open scoped ComplexOrder ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q : ℕ) (A : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ), A.PosDef → ∫⁻ v : Fin p × Fin q → ℂ, ENNReal.ofReal ((shear A (toMat v)).toBlocks₂₂.det.re ^ (-((p + q : ℕ) : ℤ))) = ENNReal.ofReal (A.det.re ^ (-(q : ℤ)) / grassConst p q) := by
  first | exact @GlobalTheory.HuaQuadric.quadric | exact GlobalTheory.HuaQuadric.quadric | (intros; apply GlobalTheory.HuaQuadric.quadric <;> assumption)
end _root_.GlobalTheory.T
