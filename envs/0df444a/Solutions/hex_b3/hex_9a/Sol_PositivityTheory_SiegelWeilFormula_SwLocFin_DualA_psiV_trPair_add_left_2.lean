-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.psiV_trPair_add_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:21:37.182747+00:00
-- url     : https://prove2.me/submissions/b53b7659-a98e-42e7-bf28-7fd381cef918

import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
import Definitions.hex_8a.hex_b5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_PsiVTrPairAddLeft
import Theorems.hex_cd.hex_7c.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_trPair_add_left
import Theorems.hex_2a.hex_c9.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_psiV_add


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
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {n : ℕ} {ψ : AddChar (AF F) ℂ}
  {v : HeightOneSpectrum (𝓞 F)} {μv : Measure (Fin n → Fin M → Fv F v ⊗[F] E)} {νv : Measure (HermR (Fv F v) σ n)}
  {Φv : (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ}
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
theorem _root_.solution (ψ : AddChar (AF F) ℂ) (S : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))
    (b b' : HermR (Fv F v) σ n) :
    psiV F ψ v (trPair (Fv F v) (b + b').1 S) = psiV F ψ v (trPair (Fv F v) b.1 S) * psiV F ψ v (trPair (Fv F v) b'.1 S) := by
  rw [← psiV_add, ← trPair_add_left]; rfl
end PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
