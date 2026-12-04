-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.stabOrthC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:48:10.52459+00:00
-- url     : https://prove2.me/submissions/524a2328-bf13-40c9-b0c3-30a65ffbecd5

import Definitions.hex_42.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfOrbitAlg
import Definitions.hex_4b.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfStabN
import Theorems.hex_f0.hex_75.Thm_Formalism_L2_SG_Pf_RegroupPf_stab_nfin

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
open Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.RegroupPf
theorem _root_.solution (hD : StabOrthDescC)
    (hN : ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u : D.what₂.Word), X.LevelSubgroupNormalized →
      Formalism.L2.SG.PoincareInHH.Cut.NeatKu X u Y.hK) : StabOrthC := by
  intro D X Y u u' hH ρ' s σ hs hσ hS hk
  exact hD D X u' s σ hs hσ (stab_nfin hN Y u' hH.1 ρ' s hS hk)
end Formalism.L2.SG.Pf.RegroupPf
