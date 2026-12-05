-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.residual_pairing_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:26:28.399313+00:00
-- url     : https://prove2.me/submissions/2625543f-d2b9-429e-871e-f445876675d4

import Definitions.hex_f6.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimET
import Definitions.hex_73.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimEvT
import Theorems.hex_6b.hex_25.Thm_Formalism_FourierDecayAlt_P_CutBP_good_positioned_of_cut
import Theorems.hex_11.hex_ac.Thm_Formalism_FourierDecayAlt_P_level_zero_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
theorem solution (p : KB.Pl P Wp Wq) {H : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} (hH : B.CkOn ⊤ (B.GV P.k P.r) H)
    {w : List C.Letter} (hw : KB.CutWord P p.l0 w) : p.RR H 0 w [] [] = ∫ q, levelZeroRadialIntegral p w H q := by
  unfold KB.Pl.RR
  rw [Formalism.FourierDecayAlt.P.level_zero_holds _ _ _ _ _ _ _ _ _ _ _ hH (good_positioned_of_cut hw)]
  rfl
