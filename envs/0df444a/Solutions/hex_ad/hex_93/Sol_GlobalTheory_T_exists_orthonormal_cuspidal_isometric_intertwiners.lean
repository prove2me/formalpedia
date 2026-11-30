-- Prove2me | solution 1 for GlobalTheory.T.exists_orthonormal_cuspidal_isometric_intertwiners
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:51:08.108527+00:00
-- url     : https://prove2.me/submissions/0feabefc-05a2-4cba-b55f-85a3ed1750d7

import Mathlib
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalCuspidalIsometricIntertwiners
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_bf.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CuspidalFrames
import Definitions.hex_3e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalCuspidalIsometricIntertwinersStatement
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_34.hex_37.Thm_GlobalTheory_Dec_CuspFrameOneType_cuspidal_frame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B : RowsAut) (d : InfinitePlace B.I.F → ℝ) (h : ℝ), IsDSData B d → (∀ v, Formalism.MainNotions.S.IsKTypeOf (B.I.ε v) (B.σ v) (Formalism.QuantumDeterminants.lowK (B.I.ε v) (B.lam v)) (Formalism.MainNotions.S.lowKSub (B.I.ε v) (B.lam v) (B.σ v))) → 1 ≤ B.g → (∀ v, 120 * (B.I.n : ℝ) * ((rkR (B.I.ε v) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ h) → LocDec B h → HBig B 40 h → FiniteDimensional ℂ (B.I.eHom B.σs B.μf B.fund B.R B.Re) → ∃ Rφ : B.I.L2 B.μf B.fund →L[ℂ] B.I.L2 B.μf B.fund, B.I.IsRConv B.μf B.fund B.R (phe B d) Rφ ∧ ∃ T : Fin B.D → (B.Hs →L[ℂ] B.I.L2 B.μf B.fund), GlobalTheory.IndefiniteRowSideFullHecke.CuspidalFrames.IsCuspidalFrame B Rφ T := by
  first | exact @GlobalTheory.Dec.CuspFrameOneType.cuspidal_frame | exact GlobalTheory.Dec.CuspFrameOneType.cuspidal_frame | (intros; apply GlobalTheory.Dec.CuspFrameOneType.cuspidal_frame <;> assumption)
end _root_.GlobalTheory.T
