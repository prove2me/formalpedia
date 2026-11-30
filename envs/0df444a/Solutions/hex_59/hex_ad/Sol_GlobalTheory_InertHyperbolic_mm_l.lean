-- Prove2me | solution 1 for GlobalTheory.InertHyperbolic.mm_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:48:30.034775+00:00
-- url     : https://prove2.me/submissions/ad6e2b21-998a-4c39-b0f4-8c29c5747310

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMatrixStandardToHyperbolicInertPlace
import Theorems.hex_68.hex_77.Thm_Formalism_L2_FormalSeriesBounds_VF_ge_l


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.InertHyperbolic
variable {C : Type} [Field C] {V : VF C}
namespace GlobalTheory.InertHyperbolic
theorem _root_.solution : V.MM (V.l : C) := mm_iff.2 ⟨1, one_pos, VF.ge_l⟩
end GlobalTheory.InertHyperbolic
