-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.IsIntegralPeriodic.torusFun_toTorus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:08:04.658459+00:00
-- url     : https://prove2.me/submissions/46b5ad91-9c32-466c-882e-f1592297dc80

import Mathlib
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
import Definitions.hex_03.hex_9b.Def_GroundTheory_GlobalFields_TateThesis_LatticePoisson
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_aa.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AlgebraMapIntegerMemIntegralFiniteAdeles
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain
  Module
open scoped NumberField.AdeleRing FourierTransform
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.FourierWhittaker
namespace IsIntegralPeriodic
theorem _root_.solution {f : (ι → 𝔸[K]) → ℂ} (hf : IsIntegralPeriodic f)
    (t : ι × BIdx K → ℝ) :
    hf.torusFun (GroundTheory.Global.LatticePoisson.toTorus t) = f (torusPt t) :=
  DFunLike.congr_fun (GroundTheory.Global.LatticePoisson.isQuotientMap_toTorus.lift_comp
    (⟨fun t => f (torusPt t), hf.continuous.comp continuous_torusPt⟩ : C(ι × BIdx K → ℝ, ℂ))
    hf.factorsThrough) t
end IsIntegralPeriodic
end GroundTheory.Automorphic.FourierWhittaker
