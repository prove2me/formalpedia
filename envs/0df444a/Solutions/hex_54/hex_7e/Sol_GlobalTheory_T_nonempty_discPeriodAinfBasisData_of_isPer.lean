-- Prove2me | solution 1 for GlobalTheory.T.nonempty_discPeriodAinfBasisData_of_isPer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:24:20.30832+00:00
-- url     : https://prove2.me/submissions/0ab4b482-c770-4de7-9b7d-3a81e3e8ef76

import Mathlib
import Definitions.hex_e3.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyDiscPeriodAinfBasisDataOfIsPer
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyDiscPeriodAinfBasisDataOfIsPerStatement
import Theorems.hex_93.hex_1f.Thm_GlobalTheory_BSP_HeightEx_nonempty_height


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (τ : Ainf l), bk.IsPer τ → ∀ (d : ℕ) (ρ : ↥(GK K) → Matrix (Fin d) (Fin d) ℤ_[l]), (∀ g, IsUnit (ρ g)) → ∀ s : Seed bk d ρ τ, Nonempty (Height s) := by
  first | exact @GlobalTheory.BSP.HeightEx.nonempty_height | exact GlobalTheory.BSP.HeightEx.nonempty_height | (intros; apply GlobalTheory.BSP.HeightEx.nonempty_height <;> assumption)
end _root_.GlobalTheory.T
