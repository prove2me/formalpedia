-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdelicColumn.continuous_trGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:18.618954+00:00
-- url     : https://prove2.me/submissions/15357a10-9daf-4f93-8119-4dd6ba801ac4

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_36.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicColumnNormLower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicColumn
namespace GlobalTheory.CompanionTheory.AdelicColumn
theorem _root_.solution {n : ℕ} {R : Type*} [CommRing R] [TopologicalSpace R] :
    Continuous (trGL : GL (Fin n) R → GL (Fin n) R) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact (Units.continuous_val (M := Matrix (Fin n) (Fin n) R)).matrix_transpose
  · exact (Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) R)).matrix_transpose
end GlobalTheory.CompanionTheory.AdelicColumn
