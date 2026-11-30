-- Prove2me | solution 1 for GlobalTheory.Amp.EntryLaw.sq_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:34:19.794848+00:00
-- url     : https://prove2.me/submissions/c3b233a4-aa5f-4330-b79e-3e2ca0e8bc70

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_5c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryMulVecEqOfFormEq
import Definitions.hex_52.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarUnitaryLastDiagonalEntryLaw
import Theorems.hex_a9.hex_d1.Thm_GlobalTheory_Amp_EntryLaw_star_dot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.EntryLaw
namespace GlobalTheory.Amp.EntryLaw
theorem _root_.solution {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) (h : gᴴ * g = 1) (x : Fin n → ℂ) :
    sq (x ᵥ* g) = sq x := by
  have h' : g * gᴴ = 1 := mul_eq_one_comm.mp h
  have key : star (x ᵥ* g) ⬝ᵥ (x ᵥ* g) = star x ⬝ᵥ x := by
    rw [Matrix.star_vecMul, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h',
      Matrix.one_mulVec, dotProduct_comm]
  rw [star_dot, star_dot] at key
  exact_mod_cast key
end GlobalTheory.Amp.EntryLaw
