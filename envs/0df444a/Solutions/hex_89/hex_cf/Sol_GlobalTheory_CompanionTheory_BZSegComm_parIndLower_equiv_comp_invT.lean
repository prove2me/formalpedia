-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZSegComm.parIndLower_equiv_comp_invT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:19:34.310436+00:00
-- url     : https://prove2.me/submissions/ab887760-a2ce-46bc-92ae-06ea8b9e52e9

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_75.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerEquivUpperSwap
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivContra
import Definitions.hex_7d.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducible
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_d1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InvTransposeInvTranspose
import Definitions.hex_48.hex_f7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_GKLocal
import Definitions.hex_44.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducible
import Theorems.hex_7c.hex_a9.Thm_GlobalTheory_CompanionTheory_BZSegComm_invT_invT
import Theorems.hex_f9.hex_b9.Thm_GlobalTheory_CompanionTheory_BZSegComm_continuous_invT
import Theorems.hex_6f.hex_b7.Thm_GlobalTheory_CompanionTheory_BZSegComm_leviInvT_leviInvT
import Theorems.hex_da.hex_6e.Thm_GlobalTheory_CompanionTheory_BZSegComm_deltaHalf_leviInvT
import Theorems.hex_2c.hex_c6.Thm_GlobalTheory_CompanionTheory_BZSegComm_leviProj_invT
import Theorems.hex_ba.hex_14.Thm_GlobalTheory_CompanionTheory_BZSegComm_leviProjLower_invT
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_bf.hex_a1.Thm_GlobalTheory_SmGL_Relabel_smInd_equiv_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSegComm
open Zc.Cos (invT)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)]
  [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n] {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.BZSegComm
theorem _root_.solution (e : (Σ a, m a) ≃ n) (ρ : Representation ℂ (Levi k m) W) :
    Nonempty ((parIndLower e (ρ.comp (leviInvT k m))).Equiv
      ((parInd e ρ).comp (invT : GL n k →* GL n k))) := by
  refine GlobalTheory.SmGL.Relabel.smInd_equiv_comp (invT : GL n k →* GL n k) invT continuous_invT continuous_invT
    invT_invT invT_invT (fun q => ⟨⟨invT q.1, invT_mem_parabLower q.2⟩, rfl, ?_⟩)
    (fun p => ⟨⟨invT p.1, invT_mem_parab p.2⟩, rfl, ?_⟩)
  · refine LinearMap.ext fun v => ?_
    show (((deltaHalf k m (leviProjLower k e ⟨invT q.1, invT_mem_parabLower q.2⟩))⁻¹ : ℂˣ) : ℂ) •
        ρ (leviInvT k m (leviProjLower k e ⟨invT q.1, invT_mem_parabLower q.2⟩)) v =
      (deltaHalf k m (leviProj k e q) : ℂ) • ρ (leviProj k e q) v
    rw [leviProjLower_invT, deltaHalf_leviInvT, inv_inv, leviInvT_leviInvT]
  · refine LinearMap.ext fun v => ?_
    show (deltaHalf k m (leviProj k e ⟨invT p.1, invT_mem_parab p.2⟩) : ℂ) •
        ρ (leviProj k e ⟨invT p.1, invT_mem_parab p.2⟩) v =
      (((deltaHalf k m (leviProjLower k e p))⁻¹ : ℂˣ) : ℂ) • ρ (leviInvT k m (leviProjLower k e p)) v
    rw [leviProj_invT, deltaHalf_leviInvT]
end GlobalTheory.CompanionTheory.BZSegComm
