-- Prove2me | solution 1 for GlobalTheory.FinOrbit.inv_mul_mem_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:41:39.504718+00:00
-- url     : https://prove2.me/submissions/bdf88940-c9c0-44d0-9c02-a6cc3e1682d8

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_6e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicOrthogonalStabilizerEmbedding
import Definitions.hex_45.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSplitUnitVectorOrthComplement
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDualStatement
import Definitions.hex_48.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerTransitiveAdelicUnitLengthVectors
import Theorems.hex_59.hex_df.Thm_GlobalTheory_PointEquivariance_lamX_mul_eq_iff
import Theorems.hex_7e.hex_e7.Thm_GlobalTheory_PointLattice_lamX_selfDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FinOrbit
variable (I : AutInst) (s : Bool) (x : Fin I.n → I.E) {m : ℕ} (A : Matrix (Fin I.n) (Fin m) I.E)
namespace GlobalTheory.FinOrbit
theorem _root_.solution (a b : I.Gf) (hle : lamX I (1, b) ≤ lamX I (1, a)) : a⁻¹ * b ∈ I.Kset := by

  have hA := (GlobalTheory.PointLattice.lamX_selfDual I (1, a)).2.2.2.1
  have hB := (GlobalTheory.PointLattice.lamX_selfDual I (1, b)).2.2.2.1
  have h1 : ((1, a) * (1, a⁻¹ * b) : I.GA) = (1, b) := by
    rw [Prod.mk_mul_mk, one_mul, mul_inv_cancel_left]
  have heq : lamX I ((1, a) * (1, a⁻¹ * b)) = lamX I (1, a) := by
    rw [h1]
    apply le_antisymm hle
    intro y hy
    rw [hB]
    intro z hz
    exact (hA y).1 hy z (hle hz)
  exact (GlobalTheory.PointEquivariance.lamX_mul_eq_iff (I := I) (x := (1, a)) (k := (1, a⁻¹ * b))).2 heq
end GlobalTheory.FinOrbit
