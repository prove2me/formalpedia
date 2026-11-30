-- Prove2me | solution 1 for QEC.Semantics.exists_finiteKrausFamily_of_choiMatrix_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:41:54.170831+00:00
-- url     : https://prove2.me/submissions/da36cce8-6d46-4c1b-a70c-c1e697e07ed3

import Definitions.hex_d8.hex_9c.Def_QEC_Semantics_Channels_Choi
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Theorems.hex_6e.hex_57.Thm_QEC_Semantics_choiMatrix_finiteKrausFamilyOfChoiVectors_inducedMap
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_0d.hex_2c.Thm_QEC_Semantics_choiMatrix_ext
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Semantics.OperatorMatrix.matrixUnit_apply
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator



set_option autoImplicit false
universe u
open QEC
open QEC.Semantics
open scoped BigOperators ComplexOrder
noncomputable section
variable {H K : Type u}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
variable [NormedAddCommGroup K] [InnerProductSpace Complex K] [FiniteQuantumSystem K]
namespace QEC.Semantics
theorem _root_.solution {n : Nat} {betaK : Type*}
    [Fintype betaK]
    (Φ : Operator H →ₗ[Complex] Operator K)
    (bH : OrthonormalBasis (Fin n) Complex H)
    (bK : OrthonormalBasis betaK Complex K)
    (hchoi : (choiMatrix Φ bH bK).PosSemidef) :
    ∃ (m : Nat), ∃ R : FiniteKrausFamily (Fin m) H K,
      R.inducedMap = Φ := by
  classical
  rcases (Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hchoi) with ⟨m, v, hv⟩
  let R : FiniteKrausFamily (Fin m) H K := finiteKrausFamilyOfChoiVectors bH bK v
  refine ⟨m, R, ?_⟩
  exact choiMatrix_ext R.inducedMap Φ bH bK (by
    calc
      choiMatrix R.inducedMap bH bK
          = ∑ a : Fin m, Matrix.vecMulVec (v a) (star (v a)) := by
            simpa [R] using choiMatrix_finiteKrausFamilyOfChoiVectors_inducedMap bH bK v
      _ = choiMatrix Φ bH bK := hv.symm)
end QEC.Semantics
