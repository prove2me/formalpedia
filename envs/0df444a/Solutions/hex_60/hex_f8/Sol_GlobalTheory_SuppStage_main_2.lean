-- Prove2me | solution 2 for GlobalTheory.SuppStage.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:11:43.25759+00:00
-- url     : https://prove2.me/submissions/c6a6064b-6e35-44df-b262-bef9fbc78700

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_92.hex_89.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__UnlinkedProductIrreducible_fff344d9bb1525d2
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_53.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInSupportOfMultiProd
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_ab.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharInCuspidalSupportOfJacquetSubquotientFactor
import Theorems.hex_33.hex_eb.Thm_GlobalTheory_SuppStage_inSupport_of_factor
import Theorems.hex_23.hex_3a.Thm_GlobalTheory_SmGL_Model_nontrivial_of_isIrreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.SuppStage
namespace GlobalTheory.SuppStage
theorem _root_.solution : GlobalTheory.Published.BernsteinZelevinskyFiniteness → GlobalTheory.Published.GeometricLemma →
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r : ℕ)
      (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin r) k) V) (β : Type)
      [Fintype β] [LinearOrder β] (c : β → ℕ) (f : (Σ j, Fin (c j)) ≃ Fin r)
      (s : ∀ j, IrrRep (GL (Fin (c j)) k)) (j₀ : β) (ψ : kˣ →* ℂˣ), IsSmooth ρ →
      IsSubquotient (piTensor fun j => (s j).ρ) (jac f ρ) → InSupport (s j₀).ρ ψ → InSupport ρ ψ :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f s j₀ _ hρ hsub h =>
    inSupport_of_factor hρ f (fun j => (s j).ρ) (fun j => Model.nontrivial_of_isIrreducible (s j).irr)
      hsub j₀ h
end GlobalTheory.SuppStage
