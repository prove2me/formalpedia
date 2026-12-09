-- Prove2me | solution 1 for Formalism.L2.Col.twZeta_zpow_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T00:01:28.331777+00:00
-- url     : https://prove2.me/submissions/83635e96-1af3-4af2-b9c0-a3127d673230

import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_07.hex_42.Def_Formalism_LocalToGlobal_Columns_ChainTwPsi
import Theorems.hex_a7.hex_34.Thm_Formalism_L2_Col_twZeta_pow
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {P : HeightOneSpectrum (𝓞 X.E)}
variable {σ₀ : X.K →+* ℂ} {xi0 : X.E} {D : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hz : σ₀ (twZeta σ₀ (qOf P ^ D)) = Complex.exp (2 * Real.pi * Complex.I / ((qOf P ^ D : ℕ) : ℂ)))
    (hq : (qOf P).Prime) {b b' : ℤ} (h : ((qOf P : ℤ) ^ D) ∣ b - b') :
    twZeta σ₀ (qOf P ^ D) ^ b = twZeta σ₀ (qOf P ^ D) ^ b' := by
  apply σ₀.injective
  rw [twZeta_pow hz hq, twZeta_pow hz hq]
  obtain ⟨k, hk⟩ := h
  have hN : ((qOf P ^ D : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero _ hq.ne_zero
  have e : 2 * Real.pi * Complex.I * (b : ℂ) / ((qOf P ^ D : ℕ) : ℂ) =
      2 * Real.pi * Complex.I * (b' : ℂ) / ((qOf P ^ D : ℕ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    have hb : (b : ℂ) = (b' : ℂ) + ((qOf P ^ D : ℕ) : ℂ) * k := by
      have := congrArg (fun z : ℤ => (z : ℂ)) hk
      push_cast at this ⊢
      linear_combination this
    rw [hb]
    field_simp
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
end Formalism.L2.Col
