-- Prove2me | solution 1 for GlobalTheory.ThK.EvAt0.PolD.dOp_apply
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:42:04.148478+00:00
-- url     : https://prove2.me/submissions/0e1dfab5-04fd-4fca-86fe-12319e283067

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeIncInf
import Definitions.hex_4b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHasTemperateGrowth
import Theorems.hex_3a.hex_0a.Thm_GlobalTheory_ThK_EvAt0_PolD_linL_apply
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThK.EvAt0
noncomputable section
open scoped Classical
namespace GlobalTheory.ThK.EvAt0.PolD
variable {F : Type} [Field F] [NumberField F]
theorem lin_hasTemperateGrowth {κ : Type} [Fintype κ] (b : κ → mixedEmbedding.mixedSpace F) :
    (lin b).HasTemperateGrowth := by
  have e : lin b = ⇑(Complex.ofRealCLM.comp (linL b)) := by
    funext x; simp [lin, linL_apply]
  rw [e]
  exact (Complex.ofRealCLM.comp (linL b)).hasTemperateGrowth
end GlobalTheory.ThK.EvAt0.PolD
end
end
section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThK.EvAt0
noncomputable section
open scoped Classical
namespace GlobalTheory.ThK.EvAt0.PolD
variable {F : Type} [Field F] [NumberField F]
theorem mulOp_apply {κ : Type} [Fintype κ] (b : κ → mixedEmbedding.mixedSpace F) (f : SInf F κ)
    (x : κ → mixedEmbedding.mixedSpace F) : mulOp b f x = lin b x * f x := by
  simp [mulOp, SchwartzMap.smulLeftCLM_apply_apply (lin_hasTemperateGrowth b)]
end GlobalTheory.ThK.EvAt0.PolD
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThK.EvAt0
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvAt0 GlobalTheory.ThK.EvAt0.PolD
variable {F : Type} [Field F] [NumberField F]
theorem solution {κ : Type} [Fintype κ] (a b : κ → mixedEmbedding.mixedSpace F) (f : SInf F κ)
    (x : κ → mixedEmbedding.mixedSpace F) :
    dOp a b f x = fderiv ℝ f x a - 2 * Real.pi * Complex.I * lin b x * f x := by
  simp [dOp, mulOp_apply, LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  ring
