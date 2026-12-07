-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SuppFinTw.cover_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:41:43.595176+00:00
-- url     : https://prove2.me/submissions/13979586-1acd-438b-b442-253e05b8564a

import Mathlib
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfTwistConjugatePlace
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_bf.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportOfTwist
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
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
theorem _root_.solution {G : Type} [Group G] (H K : Subgroup G) (A F : Set G) (hF : F.Finite)
    (hA : ∀ x ∈ A, ∃ h ∈ H, ∃ f ∈ F, ∃ k ∈ K, x = h * f * k) :
    {q : DoubleCoset.Quotient (H : Set G) (K : Set G) | ∃ k ∈ K, Quotient.out q * k ∈ A}.Finite := by
  refine (hF.image (DoubleCoset.mk H K)).subset ?_
  rintro q ⟨k, hk, hq⟩
  obtain ⟨h, hh, f, hf, k', hk', e⟩ := hA _ hq
  refine ⟨f, hf, ?_⟩
  rw [← DoubleCoset.out_eq' H K q]
  refine (DoubleCoset.eq H K _ _).2 ⟨h, hh, k' * k⁻¹, mul_mem hk' (inv_mem hk), ?_⟩
  rw [← mul_assoc, ← e, mul_inv_cancel_right]
end GlobalTheory.CompanionTheory.SuppFinTw
