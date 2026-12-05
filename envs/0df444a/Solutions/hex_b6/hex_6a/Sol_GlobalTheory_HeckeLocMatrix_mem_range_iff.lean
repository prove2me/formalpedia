-- Prove2me | solution 1 for GlobalTheory.HeckeLocMatrix.mem_range_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:02:30.602574+00:00
-- url     : https://prove2.me/submissions/50e88f21-db74-46f3-9385-8f1831e74dc6

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_0c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceHeckeDoubleCosetCardGaussBinom
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_7e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneSubIdempotentSmulMemCompletionPrimeMul
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalHeckeMatrixIntermediateLattice
import Theorems.hex_86.hex_3e.Thm_GlobalTheory_HeckeLocMatrix_intMat_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open NumberField
open IsDedekindDomain Formalism.L2.NTheta
open scoped Matrix
open GlobalTheory GlobalTheory.HeckeLocMatrix
open Formalism.L2.Theta
open scoped TensorProduct
theorem solution {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
    (Z : GL (Fin n) (v.adicCompletion F)) (hZ : ∀ i j, Z.1 i j ∈ Formalism.UG.Ov F v) (b : Fin n → Formalism.UG.Ov F v) :
    b ∈ LinearMap.range (Matrix.toLin' (intMat Z hZ)) ↔
      ∀ i, ((Z⁻¹).1 *ᵥ fun j => (b j : v.adicCompletion F)) i ∈ Formalism.UG.Ov F v := by
  have key : ∀ c : Fin n → Formalism.UG.Ov F v, (fun i => ((intMat Z hZ *ᵥ c) i : v.adicCompletion F)) =
      Z.1 *ᵥ fun j => (c j : v.adicCompletion F) := by
    intro c
    funext i
    have := RingHom.map_mulVec (Formalism.UG.Ov F v).subtype (intMat Z hZ) c i
    rw [intMat_map] at this
    exact this
  constructor
  · rintro ⟨c, rfl⟩ i
    rw [Matrix.toLin'_apply, key, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    exact (c i).2
  · intro h
    refine ⟨fun i => ⟨_, h i⟩, ?_⟩
    rw [Matrix.toLin'_apply]
    funext i
    apply Subtype.ext
    have := congrFun (key fun i => ⟨_, h i⟩) i
    rw [this]
    change (Z.1 *ᵥ ((Z⁻¹).1 *ᵥ fun j => (b j : v.adicCompletion F))) i = b i
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
