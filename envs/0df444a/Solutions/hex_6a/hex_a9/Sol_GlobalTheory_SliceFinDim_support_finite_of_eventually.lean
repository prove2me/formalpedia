-- Prove2me | solution 1 for GlobalTheory.SliceFinDim.support_finite_of_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:23:22.348702+00:00
-- url     : https://prove2.me/submissions/5ea97e2b-b67e-47d4-bc95-e734a94be9cd

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_dc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyFiniteDimSpan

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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SliceFinDim
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.SliceFinDim
theorem _root_.solution {u : ℕ → ℂ} (h : ∀ᶠ n in atTop, u n = 0) (a : ℕ → ℂ) :
    (Function.support fun n => a n * u n).Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine (Set.finite_Iio N).subset fun n hn => ?_
  by_contra hc
  exact hn (show a n * u n = 0 by rw [hN n (not_lt.1 hc), mul_zero])
end GlobalTheory.SliceFinDim
