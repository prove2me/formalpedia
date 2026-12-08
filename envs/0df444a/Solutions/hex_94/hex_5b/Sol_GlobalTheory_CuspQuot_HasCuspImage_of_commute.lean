-- Prove2me | solution 1 for GlobalTheory.CuspQuot.HasCuspImage.of_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:21:37.368307+00:00
-- url     : https://prove2.me/submissions/16b50d65-7a2a-4849-9c15-7484a584c0ed

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_39.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousSplitCentre
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChiDetSplitCentre
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Polynomial Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspRep.Central
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele GlobalTheory.IdeleCovolume
open GlobalTheory GlobalTheory.CuspQuot
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CuspQuot
namespace HasCuspImage
theorem _root_.solution {Q : Module.End ℂ (Sm E a)} (hQ : ∀ o, Commute Q (act o)) {f : Sm E a}
    (h : HasCuspImage (Q f)) : HasCuspImage f := by
  obtain ⟨W, τ, p, h1, h2, h3, h4⟩ := h
  have e : ∀ o g, Q (act o g) = act o (Q g) := fun o g => LinearMap.congr_fun (hQ o).eq g
  refine ⟨W.comap Q, τ, p ∘ₗ Q, h1, fun o g hg => ?_, h3, fun o g hg => ?_⟩
  · change Q _ ∈ W
    rw [e]; exact h2 o _ hg
  · change p (Q _) = _
    rw [e]; exact h4 o _ hg
end HasCuspImage
end GlobalTheory.CuspQuot
