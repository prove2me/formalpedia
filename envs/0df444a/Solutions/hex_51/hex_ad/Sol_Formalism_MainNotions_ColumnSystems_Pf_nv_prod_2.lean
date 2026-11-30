-- Prove2me | solution 2 for Formalism.MainNotions.ColumnSystems.Pf.nv_prod
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:09:14.054393+00:00
-- url     : https://prove2.me/submissions/b1dff4e9-8344-490e-b554-ff27a2c3d03f

import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LettersAtUpdate
import Definitions.hex_15.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ChainEmbInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
variable {K σ : Type} [Field K]

theorem solution {v : σ} {ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ K} (h1 : ∀ i ∈ s, v ∉ (f i).vars) :
    v ∉ (∏ i ∈ s, f i).vars := by
  classical
  intro h
  obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.1 (MvPolynomial.vars_prod (s := s) f h)
  exact h1 i hi hv

