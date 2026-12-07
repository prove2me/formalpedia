-- Prove2me | solution 2 for GlobalTheory.ArchMetric.comap_comap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:09:46.666431+00:00
-- url     : https://prove2.me/submissions/06ec000b-9f46-4125-b60c-c8d3dfbfaaa8

import Mathlib
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_75.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FinrankMulDiscrRpowLeSumSqOfMemTraceDual
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSmulMemOfMemSpanLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix
open scoped ComplexOrder ComplexConjugate
open GlobalTheory
open GlobalTheory.ArchMetric
variable {K : Type*} [Field K] {V V' V'' : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V'] [AddCommGroup V''] [Module K V'']
variable (h : ArchMetric K V)
variable (f : V' →ₗ[K] V) (hf : Function.Injective f) (σ : K →+* ℂ)
theorem solution (g : V'' →ₗ[K] V') (hg : Function.Injective g) :
    (h.comap f hf).comap g hg = h.comap (f ∘ₗ g) (hf.comp hg) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
