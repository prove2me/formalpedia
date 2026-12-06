-- Prove2me | solution 1 for GlobalTheory.T.cofinite_center_monic_annihilator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:22:54.155972+00:00
-- url     : https://prove2.me/submissions/d02a3ff1-a5c0-4d7c-9034-cfbf47a698cd

import Mathlib
import Definitions.hex_23.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CofiniteCenterMonicAnnihilator
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_77.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CofiniteCenterMonicAnnihilatorStatement
import Theorems.hex_1a.hex_1f.Thm_GlobalTheory_CompanionTheory_CTFin_cofin_monic_on_killed
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ) (J : Set (Module.End ℂ (Sm E n))), Cofin J → ∀ z ∈ Zalg E n, ∃ p : Polynomial ℂ, p.Monic ∧ ∀ φ : Sm E n, (∀ j ∈ J, j φ = 0) → Polynomial.aeval z p φ = 0 := by
  first | exact @GlobalTheory.CompanionTheory.CTFin.cofin_monic_on_killed | exact GlobalTheory.CompanionTheory.CTFin.cofin_monic_on_killed | (intros; apply GlobalTheory.CompanionTheory.CTFin.cofin_monic_on_killed <;> assumption)
end _root_.GlobalTheory.T
