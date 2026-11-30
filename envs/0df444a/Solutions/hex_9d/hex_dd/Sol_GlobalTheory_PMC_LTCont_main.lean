-- Prove2me | solution 1 for GlobalTheory.PMC.LTCont.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:25:40.402706+00:00
-- url     : https://prove2.me/submissions/11ee838c-294d-4159-8643-0c7c4063dfc6

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_0d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramifiedExtension
import Definitions.hex_12.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LubinTateCharacterContinuous
import Theorems.hex_0a.hex_84.Thm_GlobalTheory_PMC_LTCont_continuous_char

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC
open ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup GlobalTheory.PZ.LTExist
open GlobalTheory GlobalTheory.PMC GlobalTheory.PMC.LTCont
namespace GlobalTheory.PMC.LTCont
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (χ : ↥(GK K) →* (↥K.1)ˣ) (π : ↥(OL K)) (z : ℕ → Om l),
    LTData K χ π z → ∀ τ₀ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1,
      Continuous (fun g : ↥(GK K) => ((χ g : (↥K.1)ˣ) : ↥K.1)) ∧
        Continuous (fun g : ↥(GK K) => ((ltChar τ₀ χ g : (↥LL.1)ˣ) : ↥LL.1)) := by
  intro l _ K LL χ π z h τ₀
  have : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  refine ⟨continuous_char h, ?_⟩
  have hτ : Continuous τ₀ := τ₀.toLinearMap.continuous_of_finiteDimensional
  exact hτ.comp (continuous_char h)
end GlobalTheory.PMC.LTCont
