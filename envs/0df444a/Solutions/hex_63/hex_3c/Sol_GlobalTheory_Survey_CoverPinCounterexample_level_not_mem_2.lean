-- Prove2me | solution 2 for GlobalTheory.Survey.CoverPinCounterexample.level_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:44:35.163247+00:00
-- url     : https://prove2.me/submissions/c60480c5-affd-49cb-b7f4-35aaa8dcc579

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_8a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevelStatement
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FullIffBijective
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
import Theorems.hex_d3.hex_29.Thm_GlobalTheory_Survey_CoverPinCounterexample_pd_mem
import Theorems.hex_02.hex_b9.Thm_GlobalTheory_Survey_CoverPinCounterexample_not_both

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.CoverPinCounterexample
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l) {n : ℕ}
variable {Xo c}
namespace GlobalTheory.Survey.CoverPinCounterexample
theorem _root_.solution (d : DeltaDat Xo c n) (h : d.IsLev) {P : Ideal (𝓞 E)} (hP : P ≠ ⊤) (hI : d.I ≤ P) :
    (l.M : 𝓞 E) ∉ P := not_both h.2.2.1 hP (pd_mem d h hI)
end GlobalTheory.Survey.CoverPinCounterexample
