-- Prove2me | solution 1 for GlobalTheory.QVal.Inv.integrand_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:14:11.065771+00:00
-- url     : https://prove2.me/submissions/2a689365-e4ec-4e02-ac0f-7a76e80c6ba0

import Mathlib
import Definitions.hex_f5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValQOfValQr
import Definitions.hex_03.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleThetaStepSplitPlaceValuePeriodGroupInvariaStatement
import Definitions.hex_f4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupClosedEmbeddingIntegralStatement
import Definitions.hex_ae.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodLocalGroupsNormalFramesSplitPlaceStatement
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_1d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalSchrodingerModelUniqTransportExists
import Definitions.hex_61.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryFiniteAdelicGroupSplitFinitePlaceSet
import Definitions.hex_c3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleThetaStepIntegrandInvariantAtSuccPlaces
import Theorems.hex_f9.hex_29.Thm_GlobalTheory_QVal_Inv_infPart_idem
import Theorems.hex_46.hex_3b.Thm_GlobalTheory_QVal_Inv_cA_idem
import Theorems.hex_5d.hex_ca.Thm_GlobalTheory_QVal_Inv_idem_mul_idem
import Theorems.hex_57.hex_c7.Thm_GlobalTheory_QVal_Inv_idem_sq
import Theorems.hex_10.hex_cc.Thm_GlobalTheory_QVal_Inv_comb_aconv_isolate
import Theorems.hex_35.hex_75.Thm_GlobalTheory_QVal_Inv_isModel_comb
import Theorems.hex_d6.hex_77.Thm_GlobalTheory_QVal_Inv_grpOff_of_places
import Theorems.hex_6e.hex_18.Thm_GlobalTheory_QVal_Inv_val_inv
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_47.hex_29.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_inv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_2e.hex_f7.Thm_GlobalTheory_DblInv_val_inv
import Theorems.hex_f7.hex_ad.Thm_GlobalTheory_DisjComb_cA_idem
import Theorems.hex_27.hex_16.Thm_GlobalTheory_EmbChart_cA_idem
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_2c.hex_f1.Thm_GlobalTheory_T_splitPlace_local_group_closedEmbedding_integral
import Theorems.hex_83.hex_a0.Thm_GlobalTheory_TriStep_IdempotentCombination_cA_idem
import Theorems.hex_39.hex_0c.Thm_GlobalTheory_TriStep_IdempotentCombination_idem_sq
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_inv



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.QVal GlobalTheory.FinPl
noncomputable section
open GlobalTheory GlobalTheory.QVal GlobalTheory.QVal.Inv
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {σ : ℕ} {S : Dbl2 ψ σ}
namespace GlobalTheory.QVal.Inv
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) {n : ℕ} (Q : Fin n → QStep S) (hinj : Function.Injective fun i => (Q i).q.v)
    {c₁ c₂ f₁ f₂ φ f g h₁ h₂} (hH : Hyps Q c₁ c₂ f₁ f₂ φ f g h₁ h₂) (i : Fin n) (x : GA D S.J.W) (y : GA D S.B'.V) {a j a' j'}
    (ha : a ∈ RFJ (Q i).k (Q i).n₁ ((Q i).c + 1 + 1) (σ + 1)) (hj : j ∈ (Q i).L₁.J)
    (ha' : a' ∈ R (Q i).k (Q i).n₂ ((Q i).c + 1) (σ + 1)) (hj' : j' ∈ (Q i).L₂.J) :
    integrand Q c₁ c₂ f₁ f₂ φ f g h₁ h₂ ((Q i).gl₁ a * x * (Q i).gl₁ j) ((Q i).gl₂ a' * y * (Q i).gl₂ j') =
      integrand Q c₁ c₂ f₁ f₂ φ f g h₁ h₂ x y := by
  obtain ⟨hc, -, -, hv, hφ, hf, ht, -, hh₁, hh₂⟩ := hH
  have hi : ∀ j, ((Q j).q.e + cA D (Q j).q.e) * ((Q j).q.e + cA D (Q j).q.e) = (Q j).q.e + cA D (Q j).q.e := fun j => idem_sq _
  have ho : ∀ j j', j ≠ j' → ((Q j).q.e + cA D (Q j).q.e) * ((Q j').q.e + cA D (Q j').q.e) = 0 := fun j j' h =>
    idem_mul_idem _ _ fun h' => h (hinj h')
  obtain ⟨d₁, hd₁, e₁⟩ := comb_aconv_isolate (ψ := ψ) n (fun j => (Q j).q.e + cA D (Q j).q.e) (fun j => (Q j).D₁)
    (fun j => cA_idem _) hi ho (fun j => infPart_idem _) (fun j => (Q j).dat₁.1) i
  obtain ⟨d₂, hd₂, e₂⟩ := comb_aconv_isolate (ψ := ψ) n (fun j => (Q j).q.e + cA D (Q j).q.e) (fun j => (Q j).D₂)
    (fun j => cA_idem _) hi ho (fun j => infPart_idem _) (fun j => (Q j).dat₂.1) i
  have hv' : (Q i).Vac (comb ψ _ _ d₁ f₁) (comb ψ _ _ d₂ f₂) := by
    obtain ⟨⟨T₁, O₁, m₁, o₁, rfl⟩, T₂, O₂, m₂, o₂, rfl⟩ := hv i
    exact ⟨⟨_, O₁, isModel_comb hψ _ _ _ d₁ hd₁ T₁ m₁, o₁, rfl⟩, _, O₂, isModel_comb hψ _ _ _ d₂ hd₂ T₂ m₂, o₂, rfl⟩
  have c₁' := (GlobalTheory.T.splitPlace_local_group_closedEmbedding_integral D (Q i).k (Q i).q S.J.W _ (Q i).F.G₁ (Q i).gl₁ (Q i).loc₁).2.2.2.1 a h₁
    (grpOff_of_places (P := places Q) ⟨i, rfl⟩ hh₁)
  have c₂' := (GlobalTheory.T.splitPlace_local_group_closedEmbedding_integral D (Q i).k (Q i).q S.B'.V _ (Q i).F.G₂ (Q i).gl₂ (Q i).loc₂).2.2.2.1 a' h₂
    (grpOff_of_places (P := places Q) ⟨i, rfl⟩ hh₂)
  have m₁ : h₁ * ((Q i).gl₁ a * x * (Q i).gl₁ j) = (Q i).gl₁ a * (h₁ * x) * (Q i).gl₁ j := by
    rw [← mul_assoc h₁, ← mul_assoc h₁, ← c₁', mul_assoc _ h₁]
  have m₂ : h₂ * ((Q i).gl₂ a' * y * (Q i).gl₂ j') = (Q i).gl₂ a' * (h₂ * y) * (Q i).gl₂ j' := by
    rw [← mul_assoc h₂, ← mul_assoc h₂, ← c₂', mul_assoc _ h₂]
  unfold integrand
  refine congrArg (GlobalTheory.PosOne.comb _) (funext fun b => ?_)
  rw [e₁ f₁, e₂ f₂, m₁, m₂]
  exact val_inv hψ (Q i) (hc i).1 (hc i).2 hv' hφ hf (ht i) (g * b) (h₁ * x) (h₂ * y) ha hj ha' hj'
end GlobalTheory.QVal.Inv
