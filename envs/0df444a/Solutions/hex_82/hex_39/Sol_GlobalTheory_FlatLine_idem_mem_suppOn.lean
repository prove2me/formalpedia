-- Prove2me | solution 1 for GlobalTheory.FlatLine.idem_mem_suppOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:11:08.691697+00:00
-- url     : https://prove2.me/submissions/1c676f34-1bc2-4b38-a915-9c74f4579dd3

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_c6.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BeSumStatementIffDefectSumBound
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Definitions.hex_42.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfD
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_59.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_BeSumPf
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Theorems.hex_f0.hex_53.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_evR
import Theorems.hex_64.hex_03.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_evR_zero
import Theorems.hex_07.hex_71.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_idem_eq_of
import Theorems.hex_af.hex_3a.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_idem_idem
import Theorems.hex_b0.hex_31.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_idem_spec
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatLine
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
  Formalism.L2.Pj.CompSplitPfB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}
variable {c : Coeff l}
variable {Xo : Moduli Dw l}
namespace GlobalTheory.FlatLine
theorem _root_.solution (Z : Comp Xo c) : idem Z ∈ suppOn Z := fun S _ _ y h => by
  by_cases ht : Tested y
  · rw [idem, cspB_evR _ _ y ht]
    refine cspB_idem_eq_of (cspB_idem_idem _ _ _ _) IsIdempotentElem.zero fun q => ?_
    rw [cspB_idem_spec]
    exact iff_of_false (h q) (not_not.2 q.asIdeal.zero_mem)
  · exact cspB_evR_zero y ht _
end GlobalTheory.FlatLine
