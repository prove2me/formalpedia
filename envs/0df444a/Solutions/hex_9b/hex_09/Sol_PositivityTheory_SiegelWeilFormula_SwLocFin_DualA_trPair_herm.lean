-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.trPair_herm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:57:32.034519+00:00
-- url     : https://prove2.me/submissions/9e6e1ceb-3a88-4183-9456-7ea369ed2f74

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
import Theorems.hex_ef.hex_4a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_half_mul_two
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem portHelper92bb412d92e9 (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x)
    (x : R ⊗[F] E) : sigR R σ (sigR R σ x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r e => simp [sigR, hσ]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
end PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
end
end


section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)}
section Inv
private theorem portHelper45b47a8f6c64 (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) (x : Fv F v ⊗[F] E) :
    Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (sigR (Fv F v) σ x) = Algebra.trace (Fv F v) (Fv F v ⊗[F] E) x := by
  let f : (Fv F v ⊗[F] E) →ₐ[Fv F v] (Fv F v ⊗[F] E) := Algebra.TensorProduct.map (AlgHom.id (Fv F v) (Fv F v)) σ
  have hf : ∀ y, f y = sigR (Fv F v) σ y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul r e => rfl
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  have hinv : Function.Involutive f := fun y => by
    rw [hf, hf]; exact PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.portHelper92bb412d92e9 (Fv F v) σ hσ y
  have h := Algebra.trace_eq_of_algEquiv (AlgEquiv.ofBijective f hinv.bijective) x
  rwa [AlgEquiv.ofBijective_apply, hf] at h
end Inv
end PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
end
end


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

theorem solution {n : ℕ} (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) (X D : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))
    (hD : D ∈ HermR (Fv F v) σ n) :
    trPair (Fv F v) (X + (X.map (sigR (Fv F v) σ))ᵀ) D =
      Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (∑ a, ∑ c, X a c * D c a) := by
  have hD' : ∀ a b, sigR (Fv F v) σ (D b a) = D a b := hD
  have h2 : ∑ a, ∑ c, sigR (Fv F v) σ (X c a) * D c a =
      ∑ a, ∑ c, sigR (Fv F v) σ (X a c) * sigR (Fv F v) σ (D c a) := by
    rw [Finset.sum_comm]; simp_rw [hD']
  have h1 : ∑ a, ∑ c, (X + (X.map (sigR (Fv F v) σ))ᵀ) a c * D c a =
      (∑ a, ∑ c, X a c * D c a) + sigR (Fv F v) σ (∑ a, ∑ c, X a c * D c a) := by
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.map_apply, add_mul, Finset.sum_add_distrib, map_sum,
      map_mul]
    rw [h2]
  unfold trPair
  rw [h1, map_add, PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.portHelper45b47a8f6c64 σ hσ, ← two_mul, ← mul_assoc, half_mul_two, one_mul]
