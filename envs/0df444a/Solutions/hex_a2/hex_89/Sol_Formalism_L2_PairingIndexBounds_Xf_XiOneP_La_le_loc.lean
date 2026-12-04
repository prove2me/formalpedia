-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiOneP.La_le_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:06:13.551754+00:00
-- url     : https://prove2.me/submissions/415256f6-394e-4e2c-a80b-d1adfd013282

import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Theorems.hex_4f.hex_81.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_oE_mul
import Theorems.hex_ca.hex_e6.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_embV_smulK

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
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.PairingIndexBounds.Xf.XiOneP
theorem _root_.solution (hPsi : InducedCMType D) {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} {r : ℕ}
    {b : Fin r → Matrix (Fin N') (Fin N) D.host.E} {p : ℕ} (hLoc : LocBasis D p (YYl D L L') b) :
    La D (tor0 D cc δ) L L' ≤ locSub D cc δ p b := by
  unfold La
  apply (AddSubgroup.closure_le _).mpr
  rintro z ⟨w, hw, A, hA, rfl⟩
  have hle2 : lamOf D cc δ ≤ (locSub D cc δ p b).comap (smulHom D cc δ A) := by
    unfold lamOf
    apply (AddSubgroup.closure_le _).mpr
    rintro w' ⟨c, hc, rfl⟩
    show (δ * D.host.φ₀ (oE D c)) • embV D (tor0 D cc δ) A ∈ locSub D cc δ p b
    obtain ⟨s, hs, κ, hκ⟩ := hLoc.2.2 A hA
    refine ⟨oE D c • A, s, fun i => c * κ i, ?_, hs, ?_⟩
    · rw [embV_smulK hPsi, mul_smul]
    · rw [smul_comm, hκ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, oE_mul]
  exact hle2 hw
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
