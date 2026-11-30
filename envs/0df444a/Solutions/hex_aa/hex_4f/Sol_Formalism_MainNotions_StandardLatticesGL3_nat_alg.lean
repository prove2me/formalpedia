-- Prove2me | solution 1 for Formalism.MainNotions.StandardLatticesGL3.nat_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:49:04.21886+00:00
-- url     : https://prove2.me/submissions/ddf98255-29aa-4970-9028-0b1ad6a280a0

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Theorems.hex_12.hex_52.Thm_Formalism_MainNotions_StandardLatticesGL3_admissible_self_dual_even

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLatticesGL3
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric
open scoped Pointwise
namespace Formalism.MainNotions.StandardLatticesGL3
theorem _root_.solution (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (e : FamE D) (hc : Crv D cc δ)
    (h0 : t0Ex D) (ha : useAlg D) (ht : natTie D cc δ e) :
    ∀ N N' L L', admitted D N N' L L' → CoefIn D (e N N' L L') Qbar := by
  intro N N' L L' hA
  obtain ⟨hL, hL', hE⟩ := admissible_self_dual_even hA
  obtain ⟨⟨t0, ht0⟩, -⟩ := h0 cc δ hc
  exact (ha cc δ hc t0 ht0 N N' L L' hL hL' hE _ (ht t0 ht0 N N' L L' hA)).1
end Formalism.MainNotions.StandardLatticesGL3
