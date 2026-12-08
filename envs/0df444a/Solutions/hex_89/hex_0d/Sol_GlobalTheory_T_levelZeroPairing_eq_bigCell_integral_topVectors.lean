-- Prove2me | solution 1 for GlobalTheory.T.levelZeroPairing_eq_bigCell_integral_topVectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T01:02:56.390508+00:00
-- url     : https://prove2.me/submissions/7ba0b408-9502-4732-ae6b-971eee8ac232

import Mathlib
import Definitions.hex_b2.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroPairingEqBigCellIntegralTopVectors
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Jets_ImportsAlt
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_80.hex_97.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroPairingEqBigCellIntegralTopVectorsStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_5a.hex_2c.Thm_GlobalTheory_TopVecPol_beta_eq_integral_inner_tv
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.TopVec Filter Topology MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : P5.ThmPActualCpt → ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq) (Cb : ℝ) (H H' : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (w : List C.Letter), KB.InDDplus2 P p.l0 p.T.base Cb p.Θ → KB.CptCoef p.T.base H → KB.CptCoef p.T.base H' → KB.CutWord P p.l0 w → B.beta p.T.base (List.foldr (fun (a : Bool × ℝ) G => M.sgn P p.l0 • Q.CV P.k P.r (a.2 : ℂ) G) (H) w) H' = ∫ c, inner ℂ (tv p H' w c) (tv p H w c) := by
  first | exact @GlobalTheory.TopVecPol.beta_eq_integral_inner_tv | exact GlobalTheory.TopVecPol.beta_eq_integral_inner_tv | (intros; apply GlobalTheory.TopVecPol.beta_eq_integral_inner_tv <;> assumption)
end _root_.GlobalTheory.T
