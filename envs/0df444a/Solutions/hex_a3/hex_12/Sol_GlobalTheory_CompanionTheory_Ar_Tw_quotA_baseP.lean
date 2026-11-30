-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.quotA_baseP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:48:57.304984+00:00
-- url     : https://prove2.me/submissions/8534ca45-2eba-4066-b2f7-fbd1d76b9695

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_05.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RingKrullDimTwistSucc
import Theorems.hex_66.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_Tw_quotA_mk
import Theorems.hex_7f.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Tw_baseD_mk
import Theorems.hex_75.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Tw_baseP_C
import Theorems.hex_2f.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Tw_baseP_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Tw
theorem _root_.solution (p : ℕ) (W : Ideal (MRing ι)) (g : Polynomial (MRing ι ⧸ W)) :
    quotA p W (baseP p W g) = AdjoinRoot.of _ g := by
  have h : (quotA p W).comp (baseP p W) = AdjoinRoot.of (quadP p W) := by
    apply Polynomial.ringHom_ext
    · intro a
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [RingHom.comp_apply, baseP_C, baseD_mk, quotA_mk, toA_inc]
    · rw [RingHom.comp_apply, baseP_X, quotA_mk, toA_yN]
  exact RingHom.congr_fun h g
end GlobalTheory.CompanionTheory.Ar.Tw
