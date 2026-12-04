-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiOneP.conj_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:15:48.362498+00:00
-- url     : https://prove2.me/submissions/36863c01-fcf0-4ff7-9f65-9f28dfec2421

import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Theorems.hex_03.hex_1c.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_conj_mem
import Theorems.hex_9e.hex_9e.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_isInt_conj_oE
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiOneP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable (D : D7)
variable {p : ℕ} [hp : Fact p.Prime]
variable (D : D7)
namespace Formalism.L2.PairingIndexBounds.Xf.XiOneP
theorem _root_.solution (z : 𝓞 D.host.K) : ∃ z' : 𝓞 D.host.K, oE D z' = D.host.conj (oE D z) := by
  have hK := conj_mem D (z : D.host.K).2
  set w : D.host.K := ⟨D.host.conj (oE D z), hK⟩
  have hw : IsIntegral ℤ w := by
    rw [← isIntegral_algebraMap_iff (algebraMap D.host.K D.host.E).injective]
    exact isInt_conj_oE D z
  exact ⟨⟨w, hw⟩, rfl⟩
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
