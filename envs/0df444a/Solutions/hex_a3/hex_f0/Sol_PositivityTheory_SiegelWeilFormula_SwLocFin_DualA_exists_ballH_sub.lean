-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.exists_ballH_sub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:04:12.813252+00:00
-- url     : https://prove2.me/submissions/e7b77baf-0790-4523-9eec-1673a322ce81

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
import Theorems.hex_6a.hex_3a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_ballM_subset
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
theorem solution {σ : E →ₐ[F] E} {n : ℕ} {T : HermR (Fv F v) σ n} {U : Set (HermR (Fv F v) σ n)}
    (hU : U ∈ 𝓝 T) : ∃ r > 0, ∀ S : HermR (Fv F v) σ n, nM v (S.1 - T.1) ≤ r → S ∈ U := by
  rw [mem_nhds_subtype] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  have h0 : {x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) | T.1 + x ∈ W} ∈ 𝓝 (0 : Matrix (Fin n) (Fin n) _) := by
    have hc : Continuous fun x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) => T.1 + x := continuous_const.add continuous_id
    have := hc.continuousAt (x := 0) (by simpa using hW)
    exact this
  obtain ⟨r, hr, hsub⟩ := exists_ballM_subset (v := v) (p := n) (q := n) h0
  refine ⟨r, hr, fun S hS => hWU ?_⟩
  have h1 : T.1 + (S.1 - T.1) ∈ W := hsub (show nM v (S.1 - T.1 : Fin n → Fin n → Fv F v ⊗[F] E) ≤ r from hS)
  rwa [add_sub_cancel] at h1
