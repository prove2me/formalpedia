-- Prove2me | solution 1 for QEC.Bounds.BPTCommutingProjectorModel.fourFactorTransport_conj_projectorCD
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T14:58:38.38573+00:00
-- url     : https://prove2.me/submissions/65e25843-190d-4179-ad90-211e055feabf

import Definitions.hex_61.hex_39.Def_QEC_Bounds_BPTDisentangling_InteractionAlgebra
import Definitions.hex_ee.hex_5d.Def_QEC_Bounds_BPTDisentangling_FourFactor
import Theorems.hex_e0.hex_db.Thm_QEC_Bounds_BPTCommutingProjectorModel_fourFactorTransport_eq_fourFactorTransportFromRegion
import Theorems.hex_1a.hex_e5.Thm_QEC_Bounds_BPTCommutingProjectorModel_extendLocalToRegister_complement_eq_extendComplementToRegister
import Theorems.hex_73.hex_5a.Thm_QEC_Bounds_BPTCommutingProjectorModel_fourFactorTransportFromRegion_conj_extendComplementToRegister
import Theorems.hex_fc.hex_2a.Thm_QEC_Bounds_BPTCommutingProjectorModel_extendLocalToRegister_projectorCDLocal
import Theorems.hex_91.hex_89.Thm_QEC_Bounds_BPTCommutingProjectorModel_composeUnitaryTransport_conjOperator


set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
namespace QEC.Bounds.BPTCommutingProjectorModel
theorem _root_.solution
    (M : BPTCommutingProjectorModel L kappa) (region : Finset L.Site) :
    (M.fourFactorTransport region).conjOperator (M.projectorCD region) =
      M.fourFactorExtendCD region (M.fourFactorProjectorCDLocal region) := by
  rw [M.fourFactorTransport_eq_fourFactorTransportFromRegion]
  rw [← M.extendLocalToRegister_projectorCDLocal region]
  rw [M.extendLocalToRegister_complement_eq_extendComplementToRegister region]
  rw [M.fourFactorTransportFromRegion_conj_extendComplementToRegister]
  rw [fourFactorProjectorCDLocal, fourFactorCDCoordinateTransport,
    composeUnitaryTransport_conjOperator]
end QEC.Bounds.BPTCommutingProjectorModel
