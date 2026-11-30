-- Prove2me | solution 1 for Formalism.MainNotions.GL3Theta.chiUnitAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:14:11.743137+00:00
-- url     : https://prove2.me/submissions/2e24baec-31ec-4cd9-8de6-39f35f88d06f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Theta
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric
namespace Formalism.MainNotions.GL3Theta
theorem _root_.solution (D : D7) (h : chiUnitInert D) (ha : PowRatAll D) (p : ℕ) [Fact p.Prime]
    (lam : Qbar →+* ℂ_[p]) (h2 : p ≠ 2) (hp : InertK D p) (t : D.Dt) :
    ‖lamC lam ((D.chiD t : ℂˣ) : ℂ)‖ = 1 := by
  obtain ⟨n, z, hz⟩ := ha t
  exact h p lam h2 hp t n z hz
end Formalism.MainNotions.GL3Theta
