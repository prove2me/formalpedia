-- Prove2me | solution 1 for GlobalTheory.LeftUniQmp.qmp_left_uni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:11:37.414149+00:00
-- url     : https://prove2.me/submissions/2f7a43da-b546-4fbf-ba5c-c236918a87c9

import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_2f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructureStatement
import Definitions.hex_49.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_QuasiMeasurePreservingAdelicUnitriangularLeftMul
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory GlobalTheory.LeftUniQmp
namespace GlobalTheory.LeftUniQmp
theorem _root_.solution : ∀ (D : D7) (ρ n : ℕ) (μ : Measure (Mx D ρ n)), μ.IsAddHaarMeasure → ∀ u : UX D ρ, Measure.QuasiMeasurePreserving (fun b : Mx D ρ n => u.1.1 ⬝ b) μ μ := by
  intro D ρ n μ hμ u
  obtain ⟨i1, i2, i3, i4, -⟩ := lattice_Mx D ρ n
  haveI : BorelSpace (Mx D ρ n) := ⟨rfl⟩
  have hc : Continuous (fun b : Mx D ρ n => u.1.1 ⬝ b) := continuous_const.matrix_mul continuous_id
  have hc' : Continuous (fun b : Mx D ρ n => (u.1⁻¹).1 ⬝ b) := continuous_const.matrix_mul continuous_id
  let T : Mx D ρ n ≃+ Mx D ρ n :=
    { toFun := fun b => u.1.1 ⬝ b
      invFun := fun b => (u.1⁻¹).1 ⬝ b
      left_inv := fun b => by
        show (u.1⁻¹).1 ⬝ (u.1.1 ⬝ b) = b
        rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      right_inv := fun b => by
        show u.1.1 ⬝ ((u.1⁻¹).1 ⬝ b) = b
        rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      map_add' := fun a b => Matrix.mul_add _ _ _ }
  haveI : (μ.map T).IsAddHaarMeasure := AddEquiv.isAddHaarMeasure_map μ T hc hc'
  refine ⟨hc.measurable, ?_⟩
  have e := Measure.isAddLeftInvariant_eq_smul (μ.map T) μ
  show μ.map T ≪ μ
  rw [e]
  exact Measure.smul_absolutelyContinuous
end GlobalTheory.LeftUniQmp
