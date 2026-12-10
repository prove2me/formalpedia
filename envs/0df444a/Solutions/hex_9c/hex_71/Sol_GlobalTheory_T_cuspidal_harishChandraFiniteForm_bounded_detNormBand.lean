-- Prove2me | solution 1 for GlobalTheory.T.cuspidal_harishChandraFiniteForm_bounded_detNormBand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T09:18:37.032488+00:00
-- url     : https://prove2.me/submissions/a3b808cf-cdc4-4f27-8132-f66c26ad30fc

import Mathlib
import Definitions.hex_f1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalHarishChandraFiniteFormBoundedDetNormBan
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_8f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalHarishChandraFiniteFormBoundedDetNormBanStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_92.hex_be.Thm_GlobalTheory_HCF_bounded_on_band_of_cuspidal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (L : Subgroup (GL (Fin a) (Af E))), IsOpen (L : Set (GL (Fin a) (Af E))) → ∀ W : Submodule ℂ (Kinf E a → ℂ), FiniteDimensional ℂ W → ∀ X : Set (Module.End ℂ (Sm E a) → ℂ), X.Finite → ∀ N : ℕ, ∀ φ ∈ Submodule.span ℂ (formsGL E a L W X N), IsCuspidal φ.1 → ∃ M : ℝ, ∀ g ∈ band E a, ‖φ.1 g‖ ≤ M := by
  first | exact @GlobalTheory.HCF.bounded_on_band_of_cuspidal | exact GlobalTheory.HCF.bounded_on_band_of_cuspidal | (intros; apply GlobalTheory.HCF.bounded_on_band_of_cuspidal <;> assumption)
end _root_.GlobalTheory.T
