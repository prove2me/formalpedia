-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualSm.invA_infGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:39:43.676514+00:00
-- url     : https://prove2.me/submissions/dcaa29cd-a006-4c4d-8b54-20d5193e8132

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_3a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothConjugateInverseMem
import Theorems.hex_34.hex_42.Thm_GlobalTheory_CompanionTheory_DualSm_map_invT
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_UnitarySplit_ga_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec PositivityTheory.PRW.GKD GlobalTheory.ThetaPull GlobalTheory.SmGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualSm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.DualSm
theorem _root_.solution (y : GL (Fin a) (Cinf E)) :
    invA E a (infGL E a y) = infGL E a (invT a (Cinf E) y) :=
  ga_ext (by rw [invA, map_invT, pInf_infGL, pInf_infGL])
    (by rw [invA, map_invT, pFin_infGL, pFin_infGL, map_one])
end GlobalTheory.CompanionTheory.DualSm
