-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiOneP.pn_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:32:16.795729+00:00
-- url     : https://prove2.me/submissions/cc0955a1-d939-4866-bccb-0a8c8e31c4bf

import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Theorems.hex_52.hex_2b.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_im_int
import Theorems.hex_7f.hex_5d.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_mem_La_smul
import Theorems.hex_58.hex_85.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_ly_eq
import Theorems.hex_b8.hex_4a.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_Xv_mem
import Theorems.hex_ec.hex_ee.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_im_natCast_pow_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
    {b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
    (hI : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.HfInt (tor0 D cc δ) (La D (tor0 D cc δ) L L'))
    (hb : ∀ i, ee D cc δ b i ∈ La D (tor0 D cc δ) L L') (p n : ℕ) [Fact p.Prime] (ε : 𝓞 D.host.K)
    (y : Fin r → Fin (p ^ n)) {v : VC D N N'} (hv : v ∈ La D (tor0 D cc δ) L L') :
    ∃ k : ℤ, (p : ℝ) ^ n * (Hf D (tor0 D cc δ) (liftY D (tor0 D cc δ) δ p n ε b y) v).im = k := by
  have hp0 : (p : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hmem : ((p : ℂ) ^ n) • liftY D (tor0 D cc δ) δ p n ε b y ∈ La D (tor0 D cc δ) L L' := by
    rw [ly_eq hPsi, smul_smul, mul_div_cancel₀ _ hp0]
    exact mem_La_smul ε (Xv_mem hb y)
  obtain ⟨k, hk⟩ := im_int _ hI hmem hv
  refine ⟨k, ?_⟩
  rw [← hk, Hf_smul_left, im_natCast_pow_mul]
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
