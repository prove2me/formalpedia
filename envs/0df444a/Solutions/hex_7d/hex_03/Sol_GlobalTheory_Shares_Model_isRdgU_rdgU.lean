-- Prove2me | solution 1 for GlobalTheory.Shares.Model.isRdgU_rdgU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:54:03.485772+00:00
-- url     : https://prove2.me/submissions/7220bfb2-2011-4714-8ae7-47ee105f416d

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_7f.hex_4f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotJInjRdOfConst
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_3f.hex_44.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_SumPnormMonAll
import Definitions.hex_7c.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ArchAtEmptyOfRhoZero
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.RunIn
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j)
namespace GlobalTheory.Shares.Model
theorem _root_.solution (n : SecNorm (recB h.toLawsCore)) : IsRdgU h j hj n (rdgU h j hj n) (Equiv.refl _) :=
  ⟨fun _ => rfl, fun u F y => congrFun (evG_single h j hj (deg u) F.1) y⟩
end GlobalTheory.Shares.Model
