-- Prove2me | solution 1 for Formalism.MainNotions.AlgebraicJets.rhoAlg_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:57:59.268497+00:00
-- url     : https://prove2.me/submissions/64b663de-b738-41bb-834c-1d1eab9a79b9

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_8a.hex_54.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlgebraicJets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.AlgebraicJets
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
namespace Formalism.MainNotions.AlgebraicJets
theorem _root_.solution {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} (O : GL3Theta.LiftObj D C)
    (h3 : GL3Theta.rhoThreeOf D C O.mt) (hp : GL3Theta.PowRatAll D) {i : ℕ} (hi : i < D.R.m) : RhoAlg C i := by
  refine ⟨fun c => ?_, fun c' => ?_⟩
  · rw [(O.c13 i hi).1 c]
    obtain ⟨h, z, hz⟩ := hp (O.dt i c)
    obtain ⟨hx, -⟩ := ((h3 i hi).1 _ h z hz).1
    exact hx
  · rw [(O.c13 i hi).2 c']
    obtain ⟨h, z, hz⟩ := hp (O.dt (i + 1) c')
    obtain ⟨hx, -⟩ := ((h3 i hi).1 _ h z hz).2
    exact hx
end Formalism.MainNotions.AlgebraicJets
