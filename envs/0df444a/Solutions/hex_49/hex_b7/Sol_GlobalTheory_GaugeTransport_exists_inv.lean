-- Prove2me | solution 1 for GlobalTheory.GaugeTransport.exists_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:06:58.628479+00:00
-- url     : https://prove2.me/submissions/fa31f4ab-e029-4f54-a3c1-0385d7b690e0

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_11.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MuGPreimageConj
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClosedEmbeddingOfCongruenceSubgroupsConj
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_f2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeVolumeEqOfSemilinearIsometryGenus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeTransport
open Formalism.UG
namespace GlobalTheory.GaugeTransport
theorem _root_.solution {E : Type} [Field E] [StarRing E] {n m : ℕ} (h : m = n) {J : Matrix (Fin n) (Fin n) E}
    {J' : Matrix (Fin m) (Fin m) E} {A : Matrix (Fin n) (Fin m) E} (hA : Aᴴ * J * A = J') (hJ : J'.det ≠ 0) :
    ∃ A' : Matrix (Fin m) (Fin n) E, A * A' = 1 ∧ A' * A = 1 := by
  subst h
  have : IsUnit A.det := by
    refine IsUnit.mk0 _ fun h0 => hJ ?_
    rw [← hA, Matrix.det_mul, h0, mul_zero]
  exact ⟨A⁻¹, Matrix.mul_nonsing_inv _ this, Matrix.nonsing_inv_mul _ this⟩
end GlobalTheory.GaugeTransport
