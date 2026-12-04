-- Prove2me | solution 1 for GlobalTheory.FieldBC.secBC_and_cuspBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:36.353753+00:00
-- url     : https://prove2.me/submissions/7c0d43f3-2556-418f-815e-5be470e31674

import Mathlib
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_42.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SectionBaseChangeOfBasis
import Definitions.hex_bd.hex_53.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SecBCAndCuspBC
import Theorems.hex_eb.hex_d9.Thm_GlobalTheory_SecFieldChange_cuspBC_holds
import Theorems.hex_9a.hex_af.Thm_GlobalTheory_SecFieldChange_secBC_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.FieldBC
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
namespace GlobalTheory.FieldBC
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c c' : Coeff l) (hle : c.F ≤ c'.F) :
    SecBC Xo hle ∧ ∀ (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r), CuspBC hle U :=
  ⟨GlobalTheory.SecFieldChange.secBC_holds hle, fun _ U => GlobalTheory.SecFieldChange.cuspBC_holds hle U⟩
end GlobalTheory.FieldBC
