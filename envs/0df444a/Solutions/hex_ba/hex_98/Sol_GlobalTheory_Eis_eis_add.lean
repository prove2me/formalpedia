-- Prove2me | solution 1 for GlobalTheory.Eis.eis_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:11:59.637798+00:00
-- url     : https://prove2.me/submissions/063fa98c-a6dc-4514-84bc-9219a59308a8

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Theorems.hex_e8.hex_7c.Thm_GlobalTheory_Eis_cosetSum_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis
open scoped NNReal ENNReal ComplexConjugate
open Filter Topology Set MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D)
variable {V} {a : GL (Fin V.rank) (AE D)} {μ : (AE D)ˣ →* Circle}
variable {Φ Ψ : GA D (dblSp V) → ℂ} {g : GA D (dblSp V)} {s : ℂ}
namespace GlobalTheory.Eis
theorem _root_.solution (h : EisConv V Φ g) (h' : EisConv V Ψ g) : eis V (Φ + Ψ) g = eis V Φ g + eis V Ψ g := cosetSum_add h h'
end GlobalTheory.Eis
