-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.continuous_entriesAt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:31:20.266474+00:00
-- url     : https://prove2.me/submissions/5cb0720d-ac13-4285-87e0-3d518a9f6c5d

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
theorem solution (v : HeightOneSpectrum (𝓞 K)) : Continuous (entriesAt (n := n) v) := by
  exact continuous_matrix fun i j ↦ (RestrictedProduct.continuous_eval v).comp (continuous_apply (i, j))
