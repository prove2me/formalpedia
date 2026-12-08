-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SuppFinTw.suppFinOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:22:34.081081+00:00
-- url     : https://prove2.me/submissions/63a85b3a-0a77-44f5-90d1-8014a4937a65

import Mathlib
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfTwistConjugatePlace
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_bf.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportOfTwist
import Theorems.hex_9e.hex_e0.Thm_GlobalTheory_CompanionTheory_SuppFinTw_cover_quot
import Theorems.hex_93.hex_27.Thm_GlobalTheory_CompanionTheory_SuppFinTw_cover_gam
import Theorems.hex_62.hex_a4.Thm_GlobalTheory_CompanionTheory_SuppFinTw_exists_cover
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppFinTw
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
open scoped Pointwise
namespace GlobalTheory.CompanionTheory.SuppFinTw
theorem _root_.solution : SuppFinOf := by
  intro LS UA RF _ E _ _ _ hU a b S hS φ₁ φ₂ h₁ h₂ δ₁ δ₂ e₁ e₂
  obtain ⟨F, hF, hcov⟩ := exists_cover hU LS UA hS h₁ h₂ δ₁ δ₂ e₁ e₂
  obtain ⟨hG, -, -, hfin⟩ := RF E hU a b δ₁ δ₂ e₁ e₂
  obtain ⟨F', hF', hc'⟩ := cover_gam (thP E a b) (KK E a b) (gam δ₁ δ₂) (dG δ₁ δ₂) hG hfin F hF
  refine ⟨cover_quot _ _ {x | orbFn S φ₁ φ₂ δ₁ δ₂ x ≠ 0} F hF hcov,
    cover_quot _ _ {x | orbFn S φ₁ φ₂ δ₁ δ₂ x ≠ 0} F' hF' fun x hx => ?_⟩
  obtain ⟨t, ht, f, hf, k, hk, e⟩ := hcov x hx
  obtain ⟨γ, hγ, f', hf', k', hk', e'⟩ := hc' t ht f hf
  exact ⟨γ, hγ, f', hf', k' * k, mul_mem hk' hk, by rw [e, e', mul_assoc _ k' k]⟩
end GlobalTheory.CompanionTheory.SuppFinTw
