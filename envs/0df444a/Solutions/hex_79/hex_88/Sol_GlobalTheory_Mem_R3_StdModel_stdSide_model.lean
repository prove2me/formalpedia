-- Prove2me | solution 1 for GlobalTheory.Mem.R3.StdModel.stdSide_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:27:56.599256+00:00
-- url     : https://prove2.me/submissions/191e608e-59d6-4dfc-843c-68499de4c004

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefDualPair
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_e7.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsWtOfParUnique
import Theorems.hex_27.hex_52.Thm_GlobalTheory_Mem_R3_StdModel_matEq_refl
import Theorems.hex_34.hex_b6.Thm_GlobalTheory_Mem_R3_StdModel_eq_of_matEq
import Theorems.hex_6b.hex_58.Thm_GlobalTheory_Mem_R3_StdModel_crd_li
import Theorems.hex_12.hex_25.Thm_GlobalTheory_Mem_R3_StdModel_crd_act
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Col Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
open GlobalTheory.Mem GlobalTheory.Mem.Col2
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.StdModel
variable {X : Fields} {n : ℕ} (σ : X.K →+* ℂ)
variable [NeZero n]
namespace GlobalTheory.Mem.R3.StdModel
theorem _root_.solution (hc : CMData X.F X.E) {ι : Type} (lam : X.Tau → DomWeight n)
    (rho : GL (Fin n) X.E →* Module.End X.K (VV X.K lam)) (SG : ι → Finset (Pl X.E)) (Fm : ι → Type)
    (val : ∀ t, Fm t → DecoSet X.E n ∅ (SG t) → VV X.K lam) :
    StdSide (a := n) (H := Formalism.L2.Col.UAd hc n) (Γ := GL (Fin n) X.E) σ (fun h => h.1) (fun γ g => γ = g)
      (fun γ => actC σ lam (rho γ)) lam rho SG Fm val
      fun t φ h => crd σ lam (val t φ (decoPt hc n ∅ (SG t) (QuotientGroup.mk h))) := by
  refine ⟨crd σ lam, ?_, ?_, crd_li σ lam, hc, fun h => ⟨h, matEq_refl _⟩⟩
  · rintro γ _ g rfl hm v
    rw [← eq_of_matEq hm]
    exact crd_act σ lam _ v
  · intro hc' t φ h x hm
    obtain rfl : h = x := Subtype.ext (eq_of_matEq hm)
    rfl
end GlobalTheory.Mem.R3.StdModel
