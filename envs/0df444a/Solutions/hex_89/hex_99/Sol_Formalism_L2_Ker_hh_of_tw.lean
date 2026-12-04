-- Prove2me | solution 1 for Formalism.L2.Ker.hh_of_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:51:47.878444+00:00
-- url     : https://prove2.me/submissions/07194504-2899-49f0-ab27-0c97632b1cb7

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_2f.hex_5a.Thm_Formalism_L2_Ker_mem_of_forall_locP
import Theorems.hex_7c.hex_f1.Thm_Formalism_L2_Ker_mem_twO
import Theorems.hex_7e.hex_e7.Thm_Formalism_L2_Ker_nat_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E]
  {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
namespace Formalism.L2.Ker
theorem _root_.solution (M : Submodule (𝓞 E) W) {c : ℕ} (hc : 0 < c) (e : HeightOneSpectrum (𝓞 E) → ℤ) (he : ∀ Q, e Q = 1 ∨ e Q = 0 ∨ e Q = -1)
    {x : W} (hx : x ∈ twist₂ M c e) : (c : 𝓞 E) • x ∈ M := by
  have hcE : (c : E) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul E]
  apply mem_of_forall_locP
  intro Q
  have hQ := (mem_twO _ _ _ _).1 hx Q
  rcases he Q with h | h | h
  · rw [h, zpow_one] at hQ
    have h2 := nat_smul_mem _ c (nat_smul_mem _ c hQ)
    rwa [smul_smul (c : E) (c : E)⁻¹, mul_inv_cancel₀ hcE, one_smul] at h2
  · rw [h, zpow_zero, inv_one, one_smul] at hQ; exact nat_smul_mem _ c hQ
  · rw [h, zpow_neg_one, inv_inv] at hQ; exact hQ
end Formalism.L2.Ker
