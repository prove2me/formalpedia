-- Prove2me | solution 1 for GlobalTheory.HatNF.PtBBasic.ptB_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:54:49.373494+00:00
-- url     : https://prove2.me/submissions/66777e33-7b84-407f-aa81-5d4ac3c2aee8

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_bf.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftOfFunctions
import Definitions.hex_c9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundedRadialOpsClosureAndFunctions
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_60.hex_58.Thm_Formalism_FourierDecayAlt_P_TLB_pr_mul_fst
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_fst



set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.PtBBasic
open Formalism.FourierDecayAlt.P.TLB
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace GlobalTheory.HatNF.PtBBasic
theorem _root_.solution {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq} (a b : RA P Bs) (ha : PtB P Bs a) (hb : PtB P Bs b) :
    PtB P Bs (a * b) := by
  obtain ⟨C, hC, ha⟩ := ha
  obtain ⟨C', hC', hb⟩ := hb
  refine ⟨C * C', mul_nonneg hC hC', fun Φ x hx => ?_⟩
  rw [pr_mul_fst, Module.End.mul_apply, mul_assoc]
  exact (ha _ x hx).trans (mul_le_mul_of_nonneg_left (hb Φ x hx) hC)
end GlobalTheory.HatNF.PtBBasic
