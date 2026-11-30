-- Prove2me | solution 1 for Formalism.FourierDecayAlt.Q.TPresMain.iteratedOperator_clm_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T20:11:33.079159+00:00
-- url     : https://prove2.me/submissions/c7033c27-149d-4d9f-9d07-a8c47bdc1f43

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_2b.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinorSmoothness_HasDerivAtExt
import Definitions.hex_3a.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinorSmoothness_ExpSecondHermitianMemLevel
import Theorems.hex_60.hex_f1.Thm_Formalism_FourierDecayAlt_Q_TPresMain_top_local
import Theorems.hex_57.hex_cd.Thm_Formalism_FourierDecayAlt_Q_TPresMain_top_clm
import Theorems.hex_01.hex_38.Thm_Formalism_FourierDecayAlt_Q_TPresMain_iteratedOperator_nil
import Theorems.hex_57.hex_28.Thm_Formalism_FourierDecayAlt_Q_TPresMain_iteratedOperator_cons
import Theorems.hex_06.hex_71.Thm_Formalism_FourierDecayAlt_Q_TPresMain_iteratedOperator_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Q.TPresMain
open Formalism.REAL Formalism.QuantumDeterminants Formalism.QuantumDeterminants.GBasic Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Q.TPresLie
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {i : Fin (r + 1)} {D : Set (Mx k r)}
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
namespace Formalism.FourierDecayAlt.Q.TPresMain
theorem _root_.solution (hD : IsOpen D) (l : List (ℂ × Fin (mdim k r i) × Fin (mdim k r i)))
    (L : E →L[ℂ] E') (f : Mx k r → E) (hf : SmoothLev k r i D f) :
    ∀ g ∈ Glev k r i ∩ D, foldP k r i l (fun y => L (f y)) g = L (foldP k r i l f g) := by
  induction l with
  | nil => intro g hg; rw [iteratedOperator_nil, iteratedOperator_nil]
  | cons x l ih =>
    intro g hg
    rw [iteratedOperator_cons, iteratedOperator_cons, top_local hD x.1 x.2.1 x.2.2 _ (fun y => L (foldP k r i l f y)) ih g hg]
    exact top_clm x.1 x.2.1 x.2.2 L _ (iteratedOperator_smooth hD l f hf) g hg
end Formalism.FourierDecayAlt.Q.TPresMain
