-- Prove2me | solution 1 for GlobalTheory.UnifEvery.IsEqv.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:43:13.240726+00:00
-- url     : https://prove2.me/submissions/8ef3813c-8855-44f9-ac80-eae6f110f5ef

import Mathlib
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UniformLevelMultiplicity
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSmoothAutomorphicRightTranslateFinite
import Definitions.hex_b5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitGramAt
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_4f.Thm_GlobalTheory_MultMem_sobCont_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
variable {θ} {M : DSModel V S}
namespace GlobalTheory.UnifEvery
namespace IsEqv
theorem _root_.solution {T : MMap M} (h : IsEqv θ M T) (c : ℂ) : IsEqv θ M (c • T) := by
  refine ⟨fun τ g hg v w e => ?_, fun τ v x => ?_⟩
  · rw [_root_.smul_apply, h.1 τ g hg v w e]; rfl
  · obtain ⟨ℓ, h1, h2⟩ := h.2 τ v x
    exact ⟨c • ℓ, GlobalTheory.MultMem.sobCont_smul c h1, fun w => by rw [LinearMap.smul_apply, h2]; rfl⟩
end IsEqv
end GlobalTheory.UnifEvery
