-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isOpen_unitHerm__402b3c82eb13
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:32:20.991787+00:00
-- url     : https://prove2.me/submissions/fd74259d-9937-4d6b-9457-01dcf15ce04d

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
import Theorems.hex_07.hex_d3.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_continuous_algNorm
import Theorems.hex_90.hex_2e.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isUnit_iff_algNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)}
variable (v)
variable {v}
theorem solution (σ : E →ₐ[F] E) (n : ℕ) :
    IsOpen {S : HermR (Fv F v) σ n | IsUnit (S : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)).det} := by
  have hU : IsOpen {x : Fv F v ⊗[F] E | IsUnit x} := by
    have : {x : Fv F v ⊗[F] E | IsUnit x} = (fun x => Algebra.norm (Fv F v) x) ⁻¹' {r | r ≠ 0} := by
      ext x; simp [isUnit_iff_algNorm]
    rw [this]; exact isOpen_ne.preimage continuous_algNorm
  exact (hU.preimage continuous_id.matrix_det).preimage continuous_subtype_val
