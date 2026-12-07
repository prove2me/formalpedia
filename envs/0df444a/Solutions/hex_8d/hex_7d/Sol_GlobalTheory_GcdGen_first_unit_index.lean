-- Prove2me | solution 1 for GlobalTheory.GcdGen.first_unit_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:03.234371+00:00
-- url     : https://prove2.me/submissions/4faf54a4-a05f-4f74-9a29-7bdac68333b4

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_f6.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BddOfMemLdivSet
import Definitions.hex_07.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveGeneratorBoundedMultipleSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.GcdGen
variable {K : Type} [NormedField K] [IsUltrametricDist K]
local notation "𝒪" => Valuation.valuationSubring (NormedField.valuation (K := K))
namespace GlobalTheory.GcdGen
theorem _root_.solution (g : K⟦X⟧) (m : ℕ) (hg1 : ∀ n, ‖coeff n g‖ ≤ 1)
    (hm : ‖coeff m g‖ = 1) : ∃ d ≤ m, ‖coeff d g‖ = 1 ∧ ∀ n < d, ‖coeff n g‖ < 1 := by
  classical
  have hex : ∃ n, ‖coeff n g‖ = 1 := ⟨m, hm⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hm, Nat.find_spec hex,
    fun n hn => lt_of_le_of_ne (hg1 n) (Nat.find_min hex hn)⟩
end GlobalTheory.GcdGen
