-- Prove2me | solution 1 for P2M_PositivityTheory_UnitarySelfGeneration_VuOnto_evR_mul__17ab98639e98
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:35:06.517668+00:00
-- url     : https://prove2.me/submissions/0200a6b6-7eb0-4f00-aa65-de37501c8ab6

import Definitions.hex_41.hex_a2.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_FrequentlyNeZero
import Definitions.hex_41.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSecReadingDecreasingIntegerExponents
import Definitions.hex_56.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsEvenSecEvRNeZero
import Definitions.hex_e1.hex_0a.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuOntoA
import Theorems.hex_b5.hex_5f.Thm_Formalism_L2_Pj_evalAt_mul
import Theorems.hex_b3.hex_10.Thm_GlobalTheory_ShFam_Descent_BM_evR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.OntoDef GlobalTheory.CompHS
open GlobalTheory.CompanionTheory.Ar.HolExt DifferentiableLines
noncomputable section
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.VuOnto
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {r : ℕ} {σ : c.F →+* ℂ}
open Limits GlobalTheory.CxPts Filter Topology
namespace PositivityTheory.UnitarySelfGeneration.VuOnto
theorem _root_.solution (f g : Rul Xo c) (y : FrPt Xo c (CAt σ)) : evR Xo c (f * g) y = evR Xo c f y * evR Xo c g y :=
  evalAt_mul _ _ _ _ _
end PositivityTheory.UnitarySelfGeneration.VuOnto
