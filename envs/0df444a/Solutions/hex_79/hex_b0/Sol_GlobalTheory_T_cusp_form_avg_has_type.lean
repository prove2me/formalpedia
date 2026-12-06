-- Prove2me | solution 1 for GlobalTheory.T.cusp_form_avg_has_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:22:47.20961+00:00
-- url     : https://prove2.me/submissions/81054002-52f2-4c4c-b36c-00d222aee1dd

import Mathlib
import Definitions.hex_45.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspFormAvgHasType
import Mathlib
import Definitions.hex_e0.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KStabEmpty
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_f0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspFormAvgHasTypeStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ac.hex_61.Thm_GlobalTheory_KFinCuspAvgType_isTypeAt_avgN


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ {D : D7} (θ : InfFam D), IsInfFam θ → ∀ N : GlobalTheory.Grid.Node D, N.V.SigOK → ∀ (τ : D.what₂.Tau) (e : Formalism.REAL.KG (N.M.ε τ) → ℂ), Continuous e → GlobalTheory.TypeSum.KFinFun (N.M.ε τ) e → ∀ φ : GA D N.V → ℂ, GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.IsCuspOfType θ N φ → IsTypeAt θ N.V τ (N.S τ) (GlobalTheory.KFinCuspApprox.avgN θ N τ e φ) := by
  first | exact @GlobalTheory.KFinCuspAvgType.isTypeAt_avgN | exact GlobalTheory.KFinCuspAvgType.isTypeAt_avgN | (intros; apply GlobalTheory.KFinCuspAvgType.isTypeAt_avgN <;> assumption)
end _root_.GlobalTheory.T
