-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiOneP.claimC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:43:42.538715+00:00
-- url     : https://prove2.me/submissions/abbd917c-1c4b-40bb-a9c6-6f465dce39e9

import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Theorems.hex_0b.hex_89.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_alg_step
import Theorems.hex_52.hex_2b.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_im_int
import Theorems.hex_7f.hex_5d.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_mem_La_smul
import Theorems.hex_58.hex_85.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_ly_eq
import Theorems.hex_b8.hex_4a.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_Xv_mem
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_1f.hex_48.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_emb_conj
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
    (hb : ∀ i, ee D cc δ b i ∈ La D (tor0 D cc δ) L L') (p n : ℕ) [Fact p.Prime]
    (lam : Qbar →+* ℂ_[p]) (ε : 𝓞 D.host.K) (hId : IsIdem D lam (2 * n + 2) ε)
    (y : Fin r → Fin (p ^ n))
    (hgood : ∀ i, ∃ k : ℤ, (Hf D (tor0 D cc δ) (liftY D (tor0 D cc δ) δ p n ε b y) (ee D cc δ b i)).im = k)
    (μ : 𝓞 D.host.K) (i : Fin r) :
    D.host.φ₀ (oE D μ) • ee D cc δ b i ∈
      imIntSub (tor0 D cc δ) (liftY D (tor0 D cc δ) δ p n ε b y) := by
  obtain ⟨c0, w, hw⟩ := alg_step D lam ε n hId μ
  obtain ⟨k, hk⟩ := hgood i
  have hp0 : (p : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  set q : ℂ := D.host.φ₀ (oE D ε) / (p : ℂ) ^ n with hq
  have hφ := congrArg D.host.φ₀ hw
  rw [map_mul, map_add, map_mul, map_mul, map_intCast, map_pow, map_natCast] at hφ
  have hkey : D.host.φ₀ (D.host.conj (oE D μ)) * q = (c0 : ℂ) * q + D.host.φ₀ (oE D w) := by
    rw [hq]
    field_simp
    linear_combination hφ
  obtain ⟨k2, hk2⟩ := im_int _ hI (mem_La_smul w (Xv_mem hb y)) (hb i)
  refine ⟨c0 * k + k2, ?_⟩
  show (Hf D (tor0 D cc δ) (liftY D (tor0 D cc δ) δ p n ε b y) (D.host.φ₀ (oE D μ) • ee D cc δ b i)).im = _
  have hly := ly_eq (cc := cc) (δ := δ) hPsi p n ε b y
  rw [← hq] at hly
  rw [hly] at hk ⊢
  rw [Hf_smul_left] at hk hk2
  rw [Hf_smul_right, Hf_smul_left, ← Formalism.BasicNotions.Examples₂.emb_conj, ← mul_assoc, hkey, add_mul, Complex.add_im,
    hk2, mul_assoc]
  have hc : (c0 : ℂ) = ((c0 : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.im_ofReal_mul, hk]
  push_cast; ring
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
