-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.TNM.gd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:12:38.772493+00:00
-- url     : https://prove2.me/submissions/ecd9212d-d845-4ffe-89b1-9e4baa15182b

import Definitions.hex_0e.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasV
import Definitions.hex_6f.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasMain
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TNM
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory Matrix
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutBP.TNM
theorem _root_.solution {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par} (p : KB.Pl P Wp Wq)
    (c : Fin (P.r + 1) → ℂ) :
    gd p c = B.gq p.T.base ((fun i : Fin P.r => c i.castSucc), c (Fin.last P.r)) := rfl
end Formalism.FourierDecayAlt.P.CutBP.TNM
