-- Prove2me | solution 1 for GlobalTheory.CobEdges.sumElim_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:56:06.162633+00:00
-- url     : https://prove2.me/submissions/1cadef39-b8c4-4bc3-8ce5-5974dd92279a

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobEdges
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type}
namespace GlobalTheory.CobEdges
theorem _root_.solution (a : Fin d →₀ ℕ) :
    Finsupp.sumElim a (0 : Fin d →₀ ℕ) =
      Finsupp.embDomain (Function.Embedding.inl : Fin d ↪ Fin d ⊕ Fin d) a := by
  ext s
  cases s with
  | inl i =>
    rw [Finsupp.sumElim_apply, Sum.elim_inl]
    exact (Finsupp.embDomain_apply_self (Function.Embedding.inl : Fin d ↪ Fin d ⊕ Fin d) a i).symm
  | inr i =>
    rw [Finsupp.sumElim_apply, Sum.elim_inr, Finsupp.embDomain_of_notMem_range]
    · rfl
    · rintro ⟨j, hj⟩
      exact Sum.inl_ne_inr hj
end GlobalTheory.CobEdges
