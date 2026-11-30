-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.dk_partial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:33:19.938295+00:00
-- url     : https://prove2.me/submissions/beaae5aa-e95c-40d8-9ad7-dbb5c20cf505

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_1c.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferWordEntriesMem
import Definitions.hex_df.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualKernelLemmas
import Definitions.hex_f8.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormPositivity
import Theorems.hex_21.hex_78.Thm_Formalism_FourierDecayAlt_P_PBF_pairS_adj
import Theorems.hex_a4.hex_b4.Thm_Formalism_FourierDecayAlt_P_PBF_smul_blockMulVec
import Theorems.hex_19.hex_07.Thm_Formalism_FourierDecayAlt_P_PBF_cs_U
import Theorems.hex_17.hex_22.Thm_Formalism_FourierDecayAlt_P5_HerA_star_mem_entSub
import Theorems.hex_18.hex_67.Thm_Formalism_FourierDecayAlt_P_B2x3_real_bound
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_89.hex_eb.Thm_Formalism_FourierDecayAlt_P_DualKernelLemmas_dkDualOK
import Theorems.hex_1a.hex_f0.Thm_Formalism_FourierDecayAlt_P_DualKernelLemmas_real_bound
import Theorems.hex_f9.hex_0e.Thm_Formalism_FourierDecayAlt_P_GramProductIdentities_dkStep4
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_a4.hex_50.Thm_Formalism_FourierDecayAlt_P_PBF_polyAction_mul
import Theorems.hex_3f.hex_68.Thm_Formalism_FourierDecayAlt_P_duality_list_holds
import Theorems.hex_07.hex_97.Thm_Formalism_FourierDecayAlt_P_kappa_formula_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5.HerA
open scoped ComplexConjugate
variable {V : Type} [AddCommGroup V] [Module ℂ V] {S : Type} [Fintype S] [DecidableEq S]
variable {U : Submodule ℂ V} {β : V → V → ℂ}
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution (hβ : SesqCls U β) (QQ : ℂ → M2 (Q.Pr V)) (q : ℂ → ℂ) (w L : List (Letter ℂ S))
    (hS : IsStart QQ q) (hD : FormPairingAction.DKHyp q w L)
    (hPs : Ps QQ q w L ∈ entSub (adjB U β hβ))
    (hRR : ∀ a b, ∀ x ∈ U, (RRw QQ (L ++ w) a b).1 x ∈ U)
    (hPos : ∀ X : Ix S → V, InU U X → 0 ≤ (pairS β (actP (RRw QQ (L ++ w)) X) X).re ∧
      (pairS β (actP (RRw QQ (L ++ w)) X) X).im = 0)
    (X₁ X₂ : Ix S → V) (h1 : InU U X₁) (h2 : InU U X₂) :
    (pairS β (actP (RRw QQ (L ++ w)) X₁) X₁ * pairS β (actP (RRw QQ (L.map dl ++ w)) X₂) X₂ /
        (L.map fun l => qw q w l.pt).prod).im = 0 ∧
    ‖pairS β (actP (JL L * RRw QQ w) X₁) X₂‖ ^ 2 ≤
      (pairS β (actP (RRw QQ (L ++ w)) X₁) X₁ * pairS β (actP (RRw QQ (L.map dl ++ w)) X₂) X₂ /
        (L.map fun l => qw q w l.pt).prod).re := by
  have hok := Formalism.FourierDecayAlt.P.DualKernelLemmas.dkDualOK S q w L hD
  have hdl := Formalism.FourierDecayAlt.P.duality_list_holds ℂ (Q.Pr V) S QQ q w L hS hD.2.1 hD.2.2.1 hok
  have hkap := Formalism.FourierDecayAlt.P.kappa_formula_holds ℂ S q w L hD.2.1 hD.2.2.1 hok
  have h4 := Formalism.FourierDecayAlt.P.GramProductIdentities.dkStep4 S q w L hD.1
  have hk0 : kap q w L ≠ 0 := hdl.2.1
  have hprod : (L.map fun l => qw q w l.pt).prod = kap q w L := by rw [hkap, h4]
  have hPsU : ∀ a b, ∀ x ∈ U, (Ps QQ q w L a b).1 x ∈ U := fun a b x hx => (hPs a b).1 x hx
  have hsPs : star (Ps QQ q w L) ∈ entSub (adjB U β hβ) := star_mem_entSub hPs
  have hsPsU : ∀ a b, ∀ x ∈ U, (star (Ps QQ q w L) a b).1 x ∈ U := fun a b x hx => (hsPs a b).1 x hx
  have hY : InU U (actP (Ps QQ q w L) X₂) := blockMulVec_apply_mem hPsU h2
  have hR1 : InU U (actP (RRw QQ (L ++ w)) X₁) := blockMulVec_apply_mem hRR h1
  have hR2 : InU U (actP (RRw QQ (L ++ w)) (actP (Ps QQ q w L) X₂)) := blockMulVec_apply_mem hRR hY
  have e1 : pairS β (actP (JL L * RRw QQ w) X₁) X₂ =
      pairS β (actP (RRw QQ (L ++ w)) X₁) (actP (Ps QQ q w L) X₂) := by
    rw [← hdl.2.2.1, polyAction_mul, pairS_adj hβ _ hPs _ _ hR1 h2]
  have hm : pairS β (actP (RRw QQ (L.map dl ++ w)) X₂) X₂ = kap q w L *
      pairS β (actP (RRw QQ (L ++ w)) (actP (Ps QQ q w L) X₂)) (actP (Ps QQ q w L) X₂) := by
    have e : RRw QQ (L.map dl ++ w) = kap q w L • (star (Ps QQ q w L) * RRw QQ (L ++ w) * Ps QQ q w L) := by
      rw [hdl.2.2.2.1, smul_smul, mul_inv_cancel₀ hk0, one_smul]
    rw [e, smul_blockMulVec, polyAction_mul, polyAction_mul, pairS_smul_left hβ _ _ _ (blockMulVec_apply_mem hsPsU hR2) h2,
      pairS_adj hβ _ hPs _ _ hR2 h2]
  rw [hprod, hm, e1]
  refine Formalism.FourierDecayAlt.P.DualKernelLemmas.real_bound _ _ _ _ hk0 (hPos X₁ h1).2 (hPos _ hY).2 ?_
  exact cs_U hβ _ hRR hPos X₁ _ h1 hY
end Formalism.FourierDecayAlt.P.PBF
