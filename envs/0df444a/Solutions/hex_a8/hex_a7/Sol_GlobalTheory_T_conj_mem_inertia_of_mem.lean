-- Prove2me | solution 1 for GlobalTheory.T.conj_mem_inertia_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:30:04.015752+00:00
-- url     : https://prove2.me/submissions/bb2ab7ad-db7b-4d6f-a6cc-9154cbe12dc9

import Mathlib
import Definitions.hex_62.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaConjMem
import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_66.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaConjMemStatement
import Theorems.hex_1f.hex_4d.Thm_GlobalTheory_InertiaConj_inertia_conj_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.BKGal GlobalTheory.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (g τ : Gl l), g ∈ IK (Formalism.MainNotions.ElementDenominator.qlExt l) → τ⁻¹ * g * τ ∈ IK (Formalism.MainNotions.ElementDenominator.qlExt l) := by
  first | exact @GlobalTheory.InertiaConj.inertia_conj_mem | exact GlobalTheory.InertiaConj.inertia_conj_mem | (intros; apply GlobalTheory.InertiaConj.inertia_conj_mem <;> assumption)
end _root_.GlobalTheory.T
