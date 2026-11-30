-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.exists_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:16:41.147658+00:00
-- url     : https://prove2.me/submissions/88c9a01b-e4ee-4162-ae42-9fffa54844b2

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_ed.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetFromColsFrameChange
import Definitions.hex_a0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FromRowsMulFromColsSplit
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_d4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeTrivialMod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat Matrix
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
theorem _root_.solution {R : Subring Ω} {n : ℕ} {v : Fin n → E} {e : E}
    (h : e ∈ Submodule.span R (Set.range v)) : ∃ c : Fin n → Ω, (∀ i, c i ∈ R) ∧ e = ∑ i, c i • v i := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 h
  exact ⟨fun i => c i, fun i => (c i).2, rfl⟩
end GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
