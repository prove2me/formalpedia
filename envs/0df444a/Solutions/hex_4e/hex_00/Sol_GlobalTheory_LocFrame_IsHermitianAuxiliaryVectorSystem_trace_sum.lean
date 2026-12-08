-- Prove2me | solution 1 for GlobalTheory.LocFrame.IsHermitianAuxiliaryVectorSystem.trace_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:09:24.295815+00:00
-- url     : https://prove2.me/submissions/d8bdf05b-baae-4b3a-8e37-cfae99df11a8

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_56.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FourierJacobiAverage
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_b1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExDownExUpAndExUpExDown
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_13.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemLevelFunOfIsAutFun
import Definitions.hex_e6.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsHermitianAuxiliaryVectorSystemBesselVectors
import Theorems.hex_46.hex_be.Thm_GlobalTheory_LocFrame_trace_of_mem
import Theorems.hex_9d.hex_c3.Thm_GlobalTheory_LocFrame_IsHermitianAuxiliaryVectorSystem_simple_mem
import Theorems.hex_24.hex_38.Thm_GlobalTheory_LocFrame_IsHermitianAuxiliaryVectorSystem_piW_simple
import Theorems.hex_72.hex_51.Thm_GlobalTheory_LocFrame_IsHermitianAuxiliaryVectorSystem_piW_cA_simple
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SplitWeil
open GlobalTheory.AdelicU (splitProj compFin splitEquiv splitEquivIn splitHom isCMExt_host)
open GlobalTheory.EmbChart (tensAt atPlace idem)
open GlobalTheory.StepData (LatFrame reGL)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocFrame
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}
open GlobalTheory.RootEx (N embX)
open Finset (range)
variable {V X : HSp D} {τ : D.host.E →ₐ[D.host.F] Fv D.host.F v} {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
  {jX : Matrix (Fin V.rank) (Fin X.rank) D.host.E} {a : ℕ → Fin V.rank → D.host.E}
  {γ : LatFrame (Fv D.host.F v) n (Fin X.rank)} {β : LatFrame (Fv D.host.F v) (n ⊕ Fin c) (Fin V.rank)}
  {κ : ℕ → D.host.E} {t : ℕ → Fv D.host.F v}
namespace GlobalTheory.LocFrame
namespace IsHermitianAuxiliaryVectorSystem
theorem _root_.solution (H : IsHermitianAuxiliaryVectorSystem c V X jX a κ) (hβ : IsScaled V X τ jX a γ β t) {p : ℕ}
    {g : GL (n ⊕ Fin c) (Fv D.host.F v)} (hg : g ∈ N _ n c p) {m : ℕ} (hm : m < c ∨ m = 0) :
    Algebra.trace (AF D.host.F) (AE D) (∑ i ∈ range m, hA V (locGL V τ β g) (a (i + 1)) (a (c - 1 - i))) =
      atPlace v (∑ i ∈ range m, τ (κ i) * t i / t (i + 1) * ent g i -
        ∑ i ∈ range m, τ (κ (c - 1 - m + i)) * t (c - 1 - m + i) / t (c - 1 - m + i + 1) * ent g (c - 1 - m + i)) := by
  rw [← Finset.sum_range_reflect (fun i => τ (κ (c - 1 - m + i)) * t (c - 1 - m + i) / t (c - 1 - m + i + 1) *
    ent g (c - 1 - m + i)), ← Finset.sum_sub_distrib, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i + 1 < c := by have := Finset.mem_range.1 hi; omega
  rw [trace_of_mem τ (H.simple_mem g hi'), H.piW_simple hβ g hi', H.piW_cA_simple hβ hg hi', sub_eq_add_neg,
    show c - 1 - m + (m - 1 - i) = c - 2 - i by have := Finset.mem_range.1 hi; omega]
end IsHermitianAuxiliaryVectorSystem
end GlobalTheory.LocFrame
