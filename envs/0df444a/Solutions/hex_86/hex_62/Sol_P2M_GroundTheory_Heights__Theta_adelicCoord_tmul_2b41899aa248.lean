-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_adelicCoord_tmul_2b41899aa248
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:44.534955+00:00
-- url     : https://prove2.me/submissions/adf634a7-44e7-42b5-80e6-7490feba7c62

import Mathlib
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding
  IsDedekindDomain MeasureTheory Measure Matrix Module TensorProduct
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical nonZeroDivisors
noncomputable section
set_option synthInstance.maxSize 1000
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K]
variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution (b : Basis ι K X) (a : 𝔸[K]) (x : X) :
    adelicCoord b (a ⊗ₜ x) = fun i ↦ algebraMap K 𝔸[K] (b.repr x i) * a := by
  funext i
  rw [adelicCoord, Basis.equivFun_apply, Basis.baseChange_repr_tmul, Algebra.smul_def]
end GroundTheory.Heights₂.Theta
