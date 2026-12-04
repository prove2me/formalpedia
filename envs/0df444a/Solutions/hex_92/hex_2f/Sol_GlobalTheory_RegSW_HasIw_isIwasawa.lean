-- Prove2me | solution 1 for GlobalTheory.RegSW.HasIw.isIwasawa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:40:41.252945+00:00
-- url     : https://prove2.me/submissions/6a75861c-f125-4eef-b8e9-d2e53f739907

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_30.hex_4b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SphericalZero
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Theorems.hex_99.hex_d6.Thm_GlobalTheory_RegSW_continuous_absDet
import Theorems.hex_ea.hex_05.Thm_GlobalTheory_RegSW_isClosed_stab
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_a0.hex_2e.Thm_GlobalTheory_Doubling_isCompact_levelAll
import Theorems.hex_66.hex_8c.Thm_GlobalTheory_Doubling_isIwasawa_of_isCompact
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open MeasureTheory Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSW
variable {D : D7}
variable {T T₀ : HSp D} {r : ℕ} (d : HypDec T T₀ r)
variable (b : GL (Fin T.rank) (AE D))
namespace GlobalTheory.RegSW
namespace HasIw
theorem _root_.solution {d : HypDec T T₀ r} {b : GL (Fin T.rank) (AE D)} (h : HasIw d (Kmax T b)) :
    IsIwasawa (absDet d) (Kmax T b) :=
  haveI := isLattice_frameLat_host T
  isIwasawa_of_isCompact (isClosed_stab d) (continuous_absDet d) (isCompact_levelAll (AdelicU.isCMExt_host D) _ _ _) h
end HasIw
end GlobalTheory.RegSW
