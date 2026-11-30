-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Fa.alpha_op
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:57:52.39736+00:00
-- url     : https://prove2.me/submissions/3ccf85bf-7421-4f79-8635-182a17f9e0a9

import Mathlib
import Definitions.hex_14.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_TwistedRepresentations_Tens
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_bb.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeLimitSystemStatement
import Definitions.hex_b0.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_ExistsAlpha

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Fa
variable {W A : Type} [CommRing W] [CommRing A] [Algebra W A]
namespace CrystallineSemistableComparison.Pb.Fa
theorem _root_.solution {P H P' H' : Type 1} [AddCommGroup P] [AddCommGroup H] [AddCommGroup P'] [AddCommGroup H'] {T T' : ℕ → Type 1}
    [∀ n, AddCommGroup (T n)] [∀ n, AddCommGroup (T' n)] {E : ∀ n, P →+ T n} {ν : ∀ n, H →+ T n} {k : ℕ} {α : H →+ P}
    (hα : ∀ n x, E n (α x) = k • ν n x) {E' : ∀ n, P' →+ T' n} {ν' : ∀ n, H' →+ T' n} {k' : ℕ} {α' : H' →+ P'}
    (hα' : ∀ n x, E' n (α' x) = k' • ν' n x) (hs : ∀ w, (∀ n, E' n w = 0) → w = 0) (o : ∀ n, T n →+ T' n) (x : H) (x' : H') (w' : P')
    (h1 : ∀ n, E' n w' = o n (E n (α x))) (h2 : ∀ n, ν' n x' = o n (ν n x)) :
    k • α' x' = k' • w' ∧ (k = k' → α' x' = w') :=
  ⟨sub_eq_zero.1 (hs _ fun n => by
      rw [map_sub, map_nsmul, map_nsmul, hα', h1, hα, map_nsmul, h2, smul_comm, sub_self]),
    fun h => sub_eq_zero.1 (hs _ fun n => by rw [map_sub, hα', h1, hα, map_nsmul, h2, h, sub_self])⟩
end CrystallineSemistableComparison.Pb.Fa
