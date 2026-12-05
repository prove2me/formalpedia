-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.trace_sigR
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:25:02.625133+00:00
-- url     : https://prove2.me/submissions/c2bb57b4-0607-4eb0-af5f-8d47163f701d

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
import Theorems.hex_7b.hex_90.Thm_P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_sigR_invol__92bb412d92e9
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
theorem solution (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) (x : Fv F v ⊗[F] E) :
    Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (sigR (Fv F v) σ x) = Algebra.trace (Fv F v) (Fv F v ⊗[F] E) x := by
  let f : (Fv F v ⊗[F] E) →ₐ[Fv F v] (Fv F v ⊗[F] E) := Algebra.TensorProduct.map (AlgHom.id (Fv F v) (Fv F v)) σ
  have hf : ∀ y, f y = sigR (Fv F v) σ y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul r e => rfl
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  have hinv : Function.Involutive f := fun y => by
    rw [hf, hf]; exact sigR_invol' (Fv F v) σ hσ y
  have h := Algebra.trace_eq_of_algEquiv (AlgEquiv.ofBijective f hinv.bijective) x
  rwa [AlgEquiv.ofBijective_apply, hf] at h
