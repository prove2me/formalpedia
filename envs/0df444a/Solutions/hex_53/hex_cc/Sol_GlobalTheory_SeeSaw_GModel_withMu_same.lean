-- Prove2me | solution 1 for GlobalTheory.SeeSaw.GModel.withMu_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T05:42:20.599651+00:00
-- url     : https://prove2.me/submissions/2ac6e926-52cb-42ce-b9b7-1e344a4869c4

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_77.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDblClosed
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_7f.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsFoldr
import Theorems.hex_c8.hex_64.Thm_GlobalTheory_SeeSaw_GModel_val_det
import Theorems.hex_1d.hex_fe.Thm_GlobalTheory_SeeSaw_GModel_iter_congr
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_d5.hex_95.Thm_Formalism_FourierDecayAlt_P_Qx6_rho_apply
import Theorems.hex_31.hex_fd.Thm_Formalism_FourierDecayAlt_P_Ux11_iter_congr
import Theorems.hex_cd.hex_6a.Thm_GlobalTheory_IdealTransport_transport
import Theorems.hex_e0.hex_3b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_rho_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_c8.hex_31.Thm_GlobalTheory_StepData_HasTypes_transport
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.GModel
variable {D : D7} {c : Comm D} {v : VCom c}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.SeeSaw.GModel
theorem _root_.solution {s κ : ℕ} (S : SymData k s κ) (t : Type) [Fintype t] [DecidableEq t] (μ : ℕ → kˣ →* ℂˣ) (h : ∀ j, IsTame (μ j))
    (e : ∀ j (x : kˣ), valuation k (x : k) = 1 → μ j x = S.μ j x) :
    ((withMu S μ h).T t).lev = (S.T t).lev ∧ ((withMu S μ h).T t).Phi = (S.T t).Phi ∧ ((withMu S μ h).T t).PhiTop = (S.T t).PhiTop := by
  have hΦ : ∀ j, S.P.iterPhi t μ h j = S.P.iterPhi t S.μ S.tame j := fun j => by
    unfold TypeDatum.iterPhi
    rw [iter_congr S.P h S.tame e j]
    generalize S.P.iter t S.μ S.tame j = Q
    have : Q.rho (μ (j + 1)) = Q.rho (S.μ (j + 1)) := MonoidHom.ext fun g => by
      rw [TypeDatum.rho_apply, TypeDatum.rho_apply, e _ _ (val_det (Q.le_KO g.2))]
    unfold TypeDatum.Phi
    rw [this]
  refine ⟨?_, ?_, ?_⟩
  · funext j a ha
    change (S.P.iter t μ h j).toLevel.map _ = (S.P.iter t S.μ S.tame j).toLevel.map _
    rw [iter_congr S.P h S.tame e j]; rfl
  · funext j a ha
    change LatFrame.transport _ _ (S.P.iterPhi t μ h j) = LatFrame.transport _ _ (S.P.iterPhi t S.μ S.tame j)
    rw [hΦ]; rfl
  · change LatFrame.transport _ _ (S.P.iterPhi t μ h _) = LatFrame.transport _ _ (S.P.iterPhi t S.μ S.tame _)
    rw [hΦ]; rfl
end GlobalTheory.SeeSaw.GModel
