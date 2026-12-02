-- Prove2me | solution 1 for Formalism.L2.SG.EvalTOnto.rows_eq_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:12:23.259327+00:00
-- url     : https://prove2.me/submissions/73a88af0-794c-4d09-b6cc-13e148cdf850

import Mathlib
import Definitions.hex_e2.hex_30.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTRph
import Definitions.hex_ce.hex_78.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransfer
import Definitions.hex_11.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOnto
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_e8.hex_1b.Thm_Formalism_L2_SG_Closed_RowsBij_holds
import Theorems.hex_2b.hex_b4.Thm_Formalism_L2_SG_EvalTRph_isFdeg_dv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict
open Formalism.L2.SG.ProjRows Formalism.MainNotions.S
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.EvalTOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.EvalTOnto
theorem _root_.solution
    (hL : ∀ v, Integrable (phLoc (ε := X.B.I.ε v) (X.B.σ v) (X.B.w v) (X.dv v)) (Formalism.REAL.muG (X.B.I.ε v)))
    (z : L2X X) (hz : z ∈ Formalism.L2.SG.PoincareInHH.PoincareSetting.HHX X) :
    ∃ Φ ∈ X.B.I.eHom X.B.σs X.B.μf X.B.fund X.B.R X.B.Re, Φ (X.B.tens X.B.w) = z := by
  have hB := Formalism.L2.SG.Closed.RowsBij_holds X.B.I X.B.μf X.B.fund X.B.fund_spec X.B.R X.B.R_spec X.B.e X.B.Re
    X.B.Re_spec X.B.H X.B.σ X.dv X.B.w (fun v => (X.ds v).2.2.1) (fun v => (X.ds v).2.2.2.1)
    (Formalism.L2.SG.EvalTRph.isFdeg_dv X) (fun v => (X.low v).1) hL X.Rph X.Rph_spec X.B.Hs X.B.σs X.B.tens
    X.B.tens_spec
  have hz' : z ∈ LinearMap.range (Formalism.L2.SG.RowsDef.evAt X.B.I X.B.μf X.B.fund X.B.σs X.B.R X.B.Re
      (X.B.tens X.B.w)) := by
    rw [hB.2]; exact hz
  obtain ⟨S, hS⟩ := hz'
  exact ⟨S, S.2, hS⟩
end Formalism.L2.SG.EvalTOnto
