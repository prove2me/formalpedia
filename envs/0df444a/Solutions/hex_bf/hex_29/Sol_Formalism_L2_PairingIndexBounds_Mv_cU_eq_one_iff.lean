-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Mv.cU_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:58:04.159381+00:00
-- url     : https://prove2.me/submissions/605a8a42-d636-4451-8c48-149728b83078

import Definitions.hex_b0.hex_f8.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_HeisenbergUnitaryHolds
import Definitions.hex_99.hex_85.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_MovesU
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.PairingIndexBounds.Mv
theorem _root_.solution (H : Sesq V) (A B : AddSubgroup V) (b : B) (a : A) :
    cU H A B b a = 1 ↔ ∃ m : ℤ, altE H (a : V) (b : V) = m := by
  unfold cU
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h2 : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [hpi, Complex.I_ne_zero]
    have : ((altE H (a : V) (b : V) : ℝ) : ℂ) = ((-n : ℤ) : ℂ) := by
      apply mul_right_cancel₀ h2
      push_cast
      linear_combination -hn
    exact_mod_cast this
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    rw [hm]; push_cast; ring
end Formalism.L2.PairingIndexBounds.Mv
