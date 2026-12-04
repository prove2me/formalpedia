-- Prove2me | solution 1 for GlobalTheory.Mem.R3.StdModel.not_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:51:07.120161+00:00
-- url     : https://prove2.me/submissions/2244a5c8-43f6-4373-9b0f-cf2b329d84a6

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefDualPair
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_e7.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsWtOfParUnique
import Theorems.hex_a8.hex_05.Thm_GlobalTheory_Mem_R3_StdModel_ad_ne_zero
import Theorems.hex_02.hex_00.Thm_GlobalTheory_Mem_R3_StdModel_ad_eq
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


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
variable {σ} {a : ℕ} {H Γ W : Type} [AddCommGroup W] [Module ℂ W]
  {mat : H → GL (Fin a) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)} {rat : Γ → GL (Fin a) X.E → Prop} {ρ : Γ → W → W}
  {ι : Type} {lam : X.Tau → DomWeight n} {rho : GL (Fin n) X.E →* Module.End X.K (VV X.K lam)}
namespace GlobalTheory.Mem.R3.StdModel
theorem _root_.solution [Nonempty H] {S : Finset (Pl X.E)} (v : VV X.K lam) (hv : v ≠ 0) (f : H → W) :
    ¬ StdSide σ mat rat ρ lam rho (fun _ : Bool => S) (fun _ => Unit) (fun _ _ _ => v) fun b _ => cond b f (-f) := by
  intro s
  have e := ad_eq s true false () () rfl
  obtain ⟨h⟩ := ‹Nonempty H›
  have h0 := ad_ne_zero s true () (fun _ => hv) h
  have e1 : f h = -f h := congrFun e h
  have h2 : (2 : ℂ) • f h = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 e1
  exact h0 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
end GlobalTheory.Mem.R3.StdModel
