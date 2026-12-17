-- Prove2me | solution 1 for GlobalTheory.AltPrim.alt_eq_zero_of_pderiv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:17:49.132278+00:00
-- url     : https://prove2.me/submissions/2d4d1acf-66c3-445d-8180-cade5ba49dc5

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_37.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapOfEqualPartialsStatement
import Definitions.hex_ed.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialPderivDifferencePrimitiveExistsStatement
import Definitions.hex_8e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingPderivDifference
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_5f.hex_c5.Thm_GlobalTheory_T_rename_swap_of_equal_partials
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AltPrim
namespace GlobalTheory.AltPrim
theorem _root_.solution {n : ℕ} (ψ : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ)
    (hψ : ∀ (σ : Equiv.Perm (Fin (n + 1))) (P : MvPolynomial (Fin (n + 1)) ℝ),
      ψ (MvPolynomial.rename σ P) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ψ P)
    {i i' : Fin (n + 1)} (hne : i ≠ i') (K : MvPolynomial (Fin (n + 1)) ℝ) (hK : pderiv i' K = pderiv i K) :
    ψ K = 0 := by
  have h2 := hψ (Equiv.swap i i') K
  rw [GlobalTheory.T.rename_swap_of_equal_partials n i i' K hK, Equiv.Perm.sign_swap hne] at h2
  push_cast at h2
  linarith
end GlobalTheory.AltPrim
