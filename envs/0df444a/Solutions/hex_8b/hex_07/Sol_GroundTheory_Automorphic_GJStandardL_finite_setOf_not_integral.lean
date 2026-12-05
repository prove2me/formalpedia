-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.finite_setOf_not_integral
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:11:04.32806+00:00
-- url     : https://prove2.me/submissions/07949dca-ac70-4a98-9b4f-462f24d6bdd0

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal GJMatrix GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution (y : Fin n × Fin n → FiniteAdeleRing (𝓞 K) K) :
    {v : HeightOneSpectrum (𝓞 K) | ∃ ij, y ij v ∉ v.adicCompletionIntegers K}.Finite := by
  have h : {v : HeightOneSpectrum (𝓞 K) | ∃ ij, y ij v ∉ v.adicCompletionIntegers K} =
      ⋃ ij, {v | y ij v ∉ v.adicCompletionIntegers K} := by
    ext v
    simp
  rw [h]
  exact Set.finite_iUnion fun ij ↦ Filter.eventually_cofinite.1 (y ij).2
