-- Prove2me | solution 1 for GlobalTheory.HoweBridge.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:07:07.874751+00:00
-- url     : https://prove2.me/submissions/9c0862ff-6096-46dd-9642-79ca84a4ef6a

import Mathlib
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_1b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTransposeInverseStatement
import Definitions.hex_3e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTwistDetStatement
import Definitions.hex_99.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTrivialRankZeroStatement
import Definitions.hex_0a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityOfMinguez
import Theorems.hex_1c.hex_b8.Thm_GlobalTheory_HoweBridge_irr_twist
import Theorems.hex_58.hex_72.Thm_GlobalTheory_HoweBridge_irr_comp
import Theorems.hex_2c.hex_4e.Thm_GlobalTheory_HoweBridge_equiv_of_twist
import Theorems.hex_19.hex_88.Thm_GlobalTheory_HoweBridge_equiv_of_comp
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_HoweBridge_invT_invT
import Theorems.hex_1a.hex_06.Thm_GlobalTheory_HoweBridge_continuous_invT
import Theorems.hex_2a.hex_63.Thm_GlobalTheory_HoweBridge_uniq_left
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp
import Theorems.hex_64.hex_05.Thm_GlobalTheory_SmGL_isSmooth_twist
import Theorems.hex_56.hex_61.Thm_GlobalTheory_T_om_quotient_transpose_inverse
import Theorems.hex_c7.hex_32.Thm_GlobalTheory_T_om_quotient_twist_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
open scoped TensorProduct
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
open scoped TensorProduct
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.HoweBridge
namespace GlobalTheory.HoweBridge
theorem _root_.solution : GlobalTheory.Published.MinguezThetaGL → GlobalTheory.Published.HoweDualityGL := by
  intro hM k _ _ _ _ r n μ hμ
  have hr : IsSmoothChar (detChar (Fin r) μ⁻¹) := hμ.inv.detChar
  have hn : IsSmoothChar (detChar (Fin n) μ) := hμ.detChar
  refine ⟨?_, ?_⟩
  · intro V W W' _ _ _ _ _ _ σ τ τ' hσ hσi hτ hτi hτ' hτ'i h1 h2
    have h1' := (GlobalTheory.T.om_quotient_twist_det k r n μ V W σ τ).1 h1
    have h2' := (GlobalTheory.T.om_quotient_twist_det k r n μ V W' σ τ').1 h2
    have t1 := GlobalTheory.T.om_quotient_transpose_inverse k r n V W _ _ (invT r) (invT n) (fun _ => rfl) (fun _ => rfl) h1'
    have t2 := GlobalTheory.T.om_quotient_transpose_inverse k r n V W' _ _ (invT r) (invT n) (fun _ => rfl) (fun _ => rfl) h2'
    have hs : ∀ m : ℕ, Function.Surjective (invT (k := k) m) := fun m g => ⟨invT m g, invT_invT m g⟩
    obtain ⟨e⟩ := uniq_left hM n r _ _ _
      (isSmooth_comp (isSmooth_twist hτ hn) _ (continuous_invT n)) (irr_comp _ (hs n) (irr_twist hτi _))
      (isSmooth_comp (isSmooth_twist hτ' hn) _ (continuous_invT n)) (irr_comp _ (hs n) (irr_twist hτ'i _))
      (isSmooth_comp (isSmooth_twist hσ hr) _ (continuous_invT r)) (irr_comp _ (hs r) (irr_twist hσi _))
      t1 t2
    obtain ⟨e'⟩ := equiv_of_comp (invT n) (invT_invT n) e
    exact equiv_of_twist _ e'
  · intro V V' W _ _ _ _ _ _ σ σ' τ hσ hσi hσ' hσ'i hτ hτi h1 h2
    have h1' := (GlobalTheory.T.om_quotient_twist_det k r n μ V W σ τ).1 h1
    have h2' := (GlobalTheory.T.om_quotient_twist_det k r n μ V' W σ' τ).1 h2
    obtain ⟨e⟩ := uniq_left hM r n _ _ _
      (isSmooth_twist hσ hr) (irr_twist hσi _) (isSmooth_twist hσ' hr) (irr_twist hσ'i _)
      (isSmooth_twist hτ hn) (irr_twist hτi _) h1' h2'
    exact equiv_of_twist _ e
end GlobalTheory.HoweBridge
