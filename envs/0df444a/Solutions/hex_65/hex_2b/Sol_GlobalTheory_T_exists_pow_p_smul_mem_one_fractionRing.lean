-- Prove2me | solution 1 for GlobalTheory.T.exists_pow_p_smul_mem_one_fractionRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:07:23.902372+00:00
-- url     : https://prove2.me/submissions/835814ab-f636-4901-af3a-fce35faaf316

import Mathlib
import Definitions.hex_4b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowPSmulMemOneFractionRing
import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_12.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowPSmulMemOneFractionRingStatement
import Theorems.hex_d3.hex_dd.Thm_GlobalTheory_padicCoeff_exists_pow_smul_mem_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2
open Formalism.NG (KO)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O],
    PadicCoeff p O → ∀ y : FractionRing O,
    ∃ n, y ∈ (1 : Submodule O (FractionRing O)).comap (LinearMap.lsmul O _ ((p : O) ^ n)) := by
  first | exact @GlobalTheory.padicCoeff_exists_pow_smul_mem_one | exact GlobalTheory.padicCoeff_exists_pow_smul_mem_one | (intros; apply GlobalTheory.padicCoeff_exists_pow_smul_mem_one <;> assumption)
end _root_.GlobalTheory.T
