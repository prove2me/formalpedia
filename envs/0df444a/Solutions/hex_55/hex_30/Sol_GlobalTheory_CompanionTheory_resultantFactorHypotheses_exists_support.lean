-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.resultantFactorHypotheses.exists_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:40:33.333953+00:00
-- url     : https://prove2.me/submissions/fe20de9b-684a-4671-8e34-b1c6a18321e9

import Mathlib
import Definitions.hex_04.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_GlobalComplexCoefficients
import Definitions.hex_4a.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_WeylSplitting_WeylSplit
import Definitions.hex_34.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLaplaceFactorisation
import Definitions.hex_d8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResultantFactorsProd
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Definitions.hex_e9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportOfStTw2NeZero
import Definitions.hex_c7.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemProdOfMemTsupport
import Definitions.hex_a6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_G2OfLocalOrbitCharacter
import Theorems.hex_92.hex_e1.Thm_GlobalTheory_CompanionTheory_resultantFactorHypotheses_match_at
import Theorems.hex_8f.hex_1b.Thm_GlobalTheory_CompanionTheory_resultantFactorHypotheses_kapOrb_finite
import Theorems.hex_20.hex_0f.Thm_GlobalTheory_CompanionTheory_resultantFactorHypotheses_delta_finite
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_bb.hex_31.Thm_GlobalTheory_BCT_GeoFin_exists_support_of_stTw2_ne_zero
import Theorems.hex_a3.hex_56.Thm_GlobalTheory_BCT_GeoFin_ne_zero_of_finprod_mem_ne_zero
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.resultantFactorHypotheses
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.G2
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.resultantFactorHypotheses
theorem _root_.solution (hEL : EllLocal) (hKO : KapOrbAE) (hU : Unr E) {n a : ℕ} (ha : a ≤ n) {μ : HChar E}
    {e : InfinitePlace E → ℤ} (hμ : IsMu μ e) {S : Set (Pl E)} {K' : ∀ w : Pl E, Subgroup (UL n w)}
    {f : ∀ w : Pl E, UL n w → ℂ} (hf : GlobalTheory.BCT.IsTest (KL n) K' f)
    {φ : ∀ w : Pl E, GLw a w × GLw (n - a) w → ℂ}
    (hM : ∀ w ∈ S, GlobalTheory.BCT.Match n a (n - a) w (μ.loc w) (f w) (φ w)) {p₁ p₂ : E[X]}
    (h₁ : p₁ ∈ Ell E a) (h₂ : p₂ ∈ Ell E (n - a)) (hc : IsCoprime p₁ p₂)
    (h : ∏ᶠ w ∈ S, stTw2 a (n - a) w (atPl w p₁) (atPl w p₂) (φ w) ≠ 0) :
    ∀ w ∈ S, ∃ y : GLw a w × GLw (n - a) w, φ w y ≠ 0 ∧ (nrmL a w y.1).val.charpoly = atPl w p₁ ∧
      (nrmL (n - a) w y.2).val.charpoly = atPl w p₂ := by
  intro w hw
  have hm := match_at hEL hM h₁ h₂ hc
  rw [finprod_mem_congr rfl hm] at h
  have hfin : (Function.mulSupport fun w : Pl E => GlobalTheory.BCT.delta w (μ.loc w) (atPl w p₁) (atPl w p₂) *
      kapOrb n w (atPl w p₁) (atPl w p₂) (f w)).Finite :=
    ((delta_finite hμ h₁ h₂ hc).union (kapOrb_finite hKO hU ha hf h₁ h₂ hc)).subset (Function.mulSupport_mul _ _)
  have h0 := GlobalTheory.BCT.GeoFin.ne_zero_of_finprod_mem_ne_zero _ S hfin h w hw
  rw [← hm w hw] at h0
  exact GlobalTheory.BCT.GeoFin.exists_support_of_stTw2_ne_zero a (n - a) w _ _ _ h0
end GlobalTheory.CompanionTheory.resultantFactorHypotheses
