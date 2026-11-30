-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx7.Rep.qq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:37:44.395057+00:00
-- url     : https://prove2.me/submissions/b131a5a4-cfa2-4410-85be-cf15fc723bb4

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent
import Theorems.hex_35.hex_d8.Thm_Formalism_FourierDecayAlt_P_Qx7_LL_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (β : ℂ) (n : ℤ) (l : Fin r)
variable {β n l}
namespace Formalism.FourierDecayAlt.P.Qx7
namespace Rep
theorem _root_.solution {i : Fin (r + 1)} {D : Set (Mx k r)} {T : (Mx k r → E) → Mx k r → E} (hT : Qx2.LL k r i D T)
    {Φ : Fn k r E} {L : List (Term k r E)} (h : Rep β n l (Glev k r i ∩ D) Φ L)
    (hL : AllP (SmoothLev k r i D) L) : Rep β n l (Glev k r i ∩ D) (grp T Φ) (opQ T L) := by
  intro c hc g hg
  show T (Φ c) g = _
  rw [hT.loc (Φ c) (fun x => ev β n l L c x) (fun x hx => h c hc x hx) g hg, LL_ev hT hL c hg]
end Rep
end Formalism.FourierDecayAlt.P.Qx7
