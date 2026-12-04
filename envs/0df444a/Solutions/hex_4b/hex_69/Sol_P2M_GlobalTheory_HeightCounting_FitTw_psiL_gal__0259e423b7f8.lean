-- Prove2me | solution 1 for P2M_GlobalTheory_HeightCounting_FitTw_psiL_gal__0259e423b7f8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:30:35.912263+00:00
-- url     : https://prove2.me/submissions/baf00e4e-75de-4a2e-883b-c720cad2be2e

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_e2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedHeckeCharIdeleValueUniformiser
import Definitions.hex_18.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSqNonsplit
import Theorems.hex_45.hex_bc.Thm_GlobalTheory_HeightCounting_FitTw_psiL_gal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_31.hex_e5.Thm_P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
import Theorems.hex_f5.hex_82.Thm_P2M_Formalism_L2_NC_HC_mul___082d14869b16
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
attribute [local simp] P2M_Formalism_L2_NC_HC_mul___082d14869b16



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FitTw
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain Neutral.B1
namespace GlobalTheory.HeightCounting.FitTw
theorem _root_.solution {D : D7} {cf : CharFrame D} {C : NChoice D} {tp : TupTied D cf C} (T : NCharTied D cf C tp)
    (nct : NChTie D C) (hψ : PsiChoiceCompatible D cf C tp) (K : NC.NChiData D) (h0 : ∀ x, K.etaT.χ x = cf.eta.1 x)
    (h1 : ∀ (j : Fin D.R.m) x, (K.mu0 (j.1 + 1)).χ x = (cf.mu0 j).1 x)
    (h2 : ∀ s x, (K.del s).χ x = (cf.delAt (D.ntw.l s)).1 x)
    (hr : ∀ s j (b : Bool), 1 ≤ j → j ≤ D.R.m → NC.Read D.nd.plOm.1 (D.ntw.chi1 s j b)
      (algebraMap (D.ntw.O0 s) (FractionRing (D.ntw.O0 s))) (if b then D.ntw.emb0 s else D.ntw.emb0b s) (NC.complexEmbeddingRestrictedToSubfield D)
      (K.firstHeckeCharacter s j) (-(D.R.r : ℤ))) (a : D.nd.Loc) :
    IsGalOf D a Set.univ (D.ntw.psiL a) (tp.psi (D.nd.w a)) 0 :=
  psiL_gal T nct hψ a _ (fun j hj x => by
    rw [NC.NChiData.firstHeckeCharacter, NC.HC.mul_χ, NC.HC.mul_χ, NC.HC.inv_χ, MonoidHom.mul_apply, MonoidHom.mul_apply,
      MonoidHom.inv_apply, ← hj, h1, h2, h0, D.ntw.twOf_l]
    rfl) (hr _ _ _ (D.nd.j_range a).1 (D.nd.j_range a).2)
end GlobalTheory.HeightCounting.FitTw
