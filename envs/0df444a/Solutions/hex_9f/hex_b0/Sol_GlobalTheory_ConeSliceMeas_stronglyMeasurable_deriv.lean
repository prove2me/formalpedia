-- Prove2me | solution 1 for GlobalTheory.ConeSliceMeas.stronglyMeasurable_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:15.163102+00:00
-- url     : https://prove2.me/submissions/6f6da340-fca1-4ff1-a621-b6be683553b0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicSchwartzSpaceOfLevelCompactSchwartz
import Definitions.hex_fc.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralBound
import Definitions.hex_44.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakContinuityDerivativeContinuous
import Definitions.hex_fd.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseA
import Definitions.hex_dd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseATwo
import Theorems.hex_07.hex_ab.Thm_GlobalTheory_WeakDeriv_continuous_iteratedFDeriv_of_weak
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeSliceMeas
open GlobalTheory.ConeMeasV GlobalTheory.ConeMeasSmall
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.ConeSliceMeas
theorem _root_.solution {D A L : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] (_ : SecondCountableTopology A)
    (_ : TopologicalSpace.MetrizableSpace A) [TopologicalSpace L] [MeasurableSpace L] [BorelSpace L]
    (_ : SecondCountableTopology L) (f : A → L → SchwartzMap D ℂ)
    (hA : ∀ (T : SchwartzMap D ℂ →L[ℂ] ℂ) l, Continuous fun k => T (f k l))
    (hL : ∀ (T : SchwartzMap D ℂ →L[ℂ] ℂ) k, Continuous fun l => T (f k l)) (m : ℕ) (t : D) :
    StronglyMeasurable (Function.uncurry fun k l => iteratedFDeriv ℝ m (f k l) t) :=
  stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (fun l => GlobalTheory.WeakDeriv.continuous_iteratedFDeriv_of_weak (fun k => f k l) (fun T => hA T l) m t)
    (fun k => (GlobalTheory.WeakDeriv.continuous_iteratedFDeriv_of_weak (f k) (fun T => hL T k) m t).stronglyMeasurable)
end GlobalTheory.ConeSliceMeas
