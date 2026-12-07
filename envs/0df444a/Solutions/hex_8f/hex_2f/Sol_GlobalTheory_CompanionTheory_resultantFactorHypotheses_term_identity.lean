-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.resultantFactorHypotheses.term_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:17:07.305948+00:00
-- url     : https://prove2.me/submissions/c2b6b8c4-876e-42d2-af3c-2eb7a58668cd

import Mathlib
import Definitions.hex_04.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_GlobalComplexCoefficients
import Definitions.hex_4a.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_WeylSplitting_WeylSplit
import Definitions.hex_34.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLaplaceFactorisation
import Definitions.hex_d8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResultantFactorsProd
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Definitions.hex_e9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportOfStTw2NeZero
import Definitions.hex_c7.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemProdOfMemTsupport
import Definitions.hex_a6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_G2OfLocalOrbitCharacter
import Theorems.hex_6e.hex_f6.Thm_GlobalTheory_CompanionTheory_resultantFactorHypotheses_resultant_factors_prod_eq_one
import Theorems.hex_03.hex_e6.Thm_GlobalTheory_CompanionTheory_resultantFactorHypotheses_prod_stTw2
import Theorems.hex_8c.hex_01.Thm_GlobalTheory_CompanionTheory_resultantFactorHypotheses_chW_expand
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_9b.hex_ae.Thm_GlobalTheory_BCT_KapMul_kap_mul
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
    {e : InfinitePlace E → ℤ} (hμ : IsMu μ e) {S : Set (Pl E)} (hS : IsSection S)
    (lam : InfinitePlace E → DomWeight n)
    (κ : InfinitePlace E → Type) [∀ v, Fintype (κ v)] (l₁ : ∀ v, κ v → DomWeight a)
    (l₂ : ∀ v, κ v → DomWeight (n - a)) (ε : ∀ v, κ v → ℂ)
    (hL : ∀ v, ∀ Q₁ Q₂ : ℂ[X], Q₁.Monic → Q₂.Monic → Q₁.natDegree = a → Q₂.natDegree = n - a → (Q₁ * Q₂).Separable →
      (∀ z ∈ (Q₁ * Q₂).roots, ‖z‖ = 1) →
      ((resultant Q₁ Q₂ / (‖resultant Q₁ Q₂‖ : ℂ)) ^ e v * ‖resultant Q₁ Q₂‖) * (starRingEnd ℂ) (chAt (lam v) (Q₁ * Q₂)) =
        ∑ j, ε v j * (starRingEnd ℂ) (chAt (l₁ v j) Q₁) * (starRingEnd ℂ) (chAt (l₂ v j) Q₂))
    {K' : ∀ w : Pl E, Subgroup (UL n w)} {f : ∀ w : Pl E, UL n w → ℂ} (hf : GlobalTheory.BCT.IsTest (KL n) K' f)
    {φ : ∀ w : Pl E, GLw a w × GLw (n - a) w → ℂ}
    (hM : ∀ w ∈ S, GlobalTheory.BCT.Match n a (n - a) w (μ.loc w) (f w) (φ w)) {p₁ p₂ : E[X]}
    (h₁ : p₁ ∈ Ell E a) (h₂ : p₂ ∈ Ell E (n - a)) (hc : IsCoprime p₁ p₂) :
    kap (p₁ * p₂) * chW lam (p₁ * p₂) * ∏ᶠ w ∈ S, kapOrb n w (atPl w p₁) (atPl w p₂) (f w) =
      ∑ s : ∀ v, κ v, (∏ v, ε v (s v)) * (kap p₁ * kap p₂ * chW (fun v => l₁ v (s v)) p₁ *
        chW (fun v => l₂ v (s v)) p₂ * ∏ᶠ w ∈ S, stTw2 a (n - a) w (atPl w p₁) (atPl w p₂) (φ w)) := by
  have hDA := resultant_factors_prod_eq_one μ e hμ S hS a (n - a) p₁ p₂ h₁ h₂ hc
  have hA := chW_expand hU e lam κ l₁ l₂ ε hL h₁ h₂ hc
  rw [prod_stTw2 hEL hKO hU ha hμ hf hM h₁ h₂ hc, (GlobalTheory.BCT.KapMul.kap_mul E hU a (n - a) p₁ p₂ h₁ h₂ hc).1]
  set D := ∏ᶠ w ∈ S, GlobalTheory.BCT.delta w (μ.loc w) (atPl w p₁) (atPl w p₂)
  set O := ∏ᶠ w ∈ S, kapOrb n w (atPl w p₁) (atPl w p₂) (f w)
  set A := ∏ v : InfinitePlace E, ((resultant (p₁.map v.embedding) (p₂.map v.embedding) /
        (‖resultant (p₁.map v.embedding) (p₂.map v.embedding)‖ : ℂ)) ^ e v *
          ‖resultant (p₁.map v.embedding) (p₂.map v.embedding)‖)
  have e1 : ∑ s : ∀ v, κ v, (∏ v, ε v (s v)) * (kap p₁ * kap p₂ * chW (fun v => l₁ v (s v)) p₁ *
        chW (fun v => l₂ v (s v)) p₂ * (D * O)) =
      (kap p₁ * kap p₂ * (D * O)) * ∑ s : ∀ v, κ v, (∏ v, ε v (s v)) * chW (fun v => l₁ v (s v)) p₁ *
        chW (fun v => l₂ v (s v)) p₂ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e1, ← hA]
  linear_combination (-(kap p₁ * kap p₂ * O * chW lam (p₁ * p₂))) * hDA
end GlobalTheory.CompanionTheory.resultantFactorHypotheses
