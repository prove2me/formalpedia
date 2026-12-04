-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.liftN_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:08:40.682623+00:00
-- url     : https://prove2.me/submissions/4aa70671-ca42-454a-ad5e-619e16740669

import Definitions.hex_ba.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPf
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_42.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfOrbitAlg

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
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D}
variable (Y : Full X) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.RegroupPf
theorem _root_.solution (ρ : (Y.cs u).Cl) {y : X.B.I.Ginf} (h : y ∈ NOcol (X.Fu u) (Y.cs u) ρ) :
    ∃ n, RatLink X (liftN Y u ρ y) n ∧ y = (liftN Y u ρ y).1 ∧ n ∈ NLam ((Y.cs u).lamOf ρ) (lf D (X.Fu u)) := by
  have e : liftN Y u ρ y = h.choose := dif_pos h
  rw [e]
  exact h.choose_spec
end Formalism.L2.SG.Pf.RegroupPf
