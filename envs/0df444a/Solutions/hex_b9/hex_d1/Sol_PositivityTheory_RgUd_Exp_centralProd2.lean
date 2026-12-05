-- Prove2me | solution 1 for PositivityTheory.RgUd.Exp.centralProd2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:02:02.319024+00:00
-- url     : https://prove2.me/submissions/f07318c1-09b7-49b9-979e-39068fa43974

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_c8.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StdQuotGenericOfStdSubGeneric
import Definitions.hex_4e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralCharacterEqProdSupercuspidalSupport
import Definitions.hex_c8.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralCharacterTheta_HasCentralCharCompThetaW
import Theorems.hex_38.hex_ce.Thm_PositivityTheory_RgUd_Exp_Facts_hasCentralChar_prodIrr_two
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp
theorem solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    CentralProd2 k := by
  exact fun x y N hd ω ω' hx hy => Facts.hasCentralChar_prodIrr_two x y N hd ω ω' hx hy
