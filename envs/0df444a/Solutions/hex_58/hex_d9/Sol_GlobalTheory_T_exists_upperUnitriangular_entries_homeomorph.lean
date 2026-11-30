-- Prove2me | solution 1 for GlobalTheory.T.exists_upperUnitriangular_entries_homeomorph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:35:25.191941+00:00
-- url     : https://prove2.me/submissions/4e98f424-1448-4f82-a93a-a83cf5e1112e

import Mathlib
import Definitions.hex_1d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUpperUnitriangularEntriesHomeomorph
import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_99.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUpperUnitriangularEntriesHomeomorphStatement
import Theorems.hex_53.hex_10.Thm_GlobalTheory_UnipCoords_unipCoordsHomeomorph


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] (n : ℕ),
    ∃ e : (GlobalTheory.SmGL.unipB R (Fin n)) ≃ₜ ({p : Fin n × Fin n // p.1 < p.2} → R),
      ∀ u : GlobalTheory.SmGL.unipB R (Fin n), e u = fun p => ((u : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p.1.1 p.1.2 := by
  first | exact @GlobalTheory.UnipCoords.unipCoordsHomeomorph | exact GlobalTheory.UnipCoords.unipCoordsHomeomorph | (intros; apply GlobalTheory.UnipCoords.unipCoordsHomeomorph <;> assumption)
end _root_.GlobalTheory.T
