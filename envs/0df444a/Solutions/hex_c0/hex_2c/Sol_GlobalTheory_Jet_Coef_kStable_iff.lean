-- Prove2me | solution 1 for GlobalTheory.Jet.Coef.kStable_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:51:26.350123+00:00
-- url     : https://prove2.me/submissions/571412ab-9b29-4753-a6d7-fae4545bf785

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Theorems.hex_7a.hex_84.Thm_GlobalTheory_Jet_Coef_act_apply
import Theorems.hex_58.hex_5e.Thm_GlobalTheory_Jet_Coef_act_cpart
import Theorems.hex_7b.hex_d7.Thm_GlobalTheory_Jet_Coef_inK_entry
import Theorems.hex_18.hex_dc.Thm_GlobalTheory_Jet_Coef_cpart_inK
import Theorems.hex_34.hex_25.Thm_GlobalTheory_Jet_Coef_single_comm
import Theorems.hex_cd.hex_77.Thm_GlobalTheory_Jet_Coef_flow_stable
import Theorems.hex_6b.hex_10.Thm_GlobalTheory_Jet_Coef_act_stable
import Theorems.hex_b5.hex_f1.Thm_Formalism_REAL_compact_exists_log_bounded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.Coef
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ V}
namespace GlobalTheory.Jet.Coef
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDer ε σ V E) (W : Submodule ℂ V) [FiniteDimensional ℂ W] :
    KStable ε E W ↔ IsKStableOn ε σ (W.map V.subtype) := by
  constructor
  · intro hK k hk
    obtain ⟨Y, hY, hYk, -⟩ := Formalism.REAL.compact_exists_log_bounded ε k hk
    have hYg : Formalism.REAL.inG ε Y := (show Formalism.REAL.inG ε Y ∧ Y * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * Y from hY).1
    have hst : ∀ w ∈ W, act E Y w ∈ W := by
      intro w hw
      rw [act_apply]
      refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
      by_cases hab : ε a = ε b
      · exact Submodule.smul_mem _ _ (hK a b hab w hw)
      · rw [inK_entry hY hab, zero_smul]
        exact Submodule.zero_mem _
    rw [← hYk]
    exact flow_stable hσ hD hYg W hst
  · intro hK a b hab w hw
    have hc := cpart_inK (single_comm (ε := ε) hab)
    rw [← act_cpart ε a b w]
    exact Submodule.add_mem _ (act_stable hD hc.1 W hK w hw)
      (Submodule.smul_mem _ _ (act_stable hD hc.2 W hK w hw))
end GlobalTheory.Jet.Coef
