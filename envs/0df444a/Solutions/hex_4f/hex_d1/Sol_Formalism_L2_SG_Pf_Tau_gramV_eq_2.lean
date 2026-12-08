-- Prove2me | solution 2 for Formalism.L2.SG.Pf.Tau.gramV_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:52:47.648489+00:00
-- url     : https://prove2.me/submissions/b9a1bf7e-cdab-4ef2-b706-a34ad288f63b

import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Definitions.hex_c5.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_DetGramNonneg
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
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Size Formalism.MainNotions.S
variable (I : AutInst)
theorem solution (x : I.GA) (v : InfinitePlace I.F) {j : ℕ} (b : Fin j → Fin I.n → I.E) :
    gramV I x v b = (cmat I x v b)ᴴ * cmat I x v b := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
