-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.regroupC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:48:08.685899+00:00
-- url     : https://prove2.me/submissions/f2a953d6-07c1-4fe6-ad6a-2ab1be39f86e

import Definitions.hex_f4.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DoubleCosetSingleUnfolding
import Definitions.hex_61.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfUnfold
import Definitions.hex_ba.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPf
import Theorems.hex_8b.hex_c2.Thm_Formalism_L2_SG_Pf_RegroupPf_regroup_of
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
namespace Formalism.L2.SG.Pf.RegroupPf
theorem _root_.solution (h1 : SupportReindexC) (h2 : SlabAbsC) (h3 : OrbitUnfoldC) (h4 : TermValC) :
    Formalism.L2.SG.Pf.Slab.RegroupC := by
  unfold Formalism.L2.SG.Pf.Slab.RegroupC
  intro D X Y u u' hL hF hF' hI hI' hFE hOI hOF hAW hA
  have hH : Hyps X Y u u' := ⟨hL, hF, hF', hI, hI', hFE, hOI, hOF, hAW, hA⟩
  exact regroup_of Y.TR (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') Y.hK (Y.Dt u') hA (h1 D X Y u u' hH)
    (h2 D X Y u u' hH) (h3 D X Y u u' hH) (h4 D X Y u u' hH)
end Formalism.L2.SG.Pf.RegroupPf
