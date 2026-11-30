-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhitDict.sum_filter_superdiag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:18:48.41176+00:00
-- url     : https://prove2.me/submissions/71051559-609f-497b-bec3-0e1fb8ecc97e

import Mathlib
import Definitions.hex_91.hex_f9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_CuspGenericWhittaker_CuspGeneric
import Definitions.hex_62.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumFilterSuperdiag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Whit
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitDict
namespace GlobalTheory.CompanionTheory.WhitDict
theorem _root_.solution {k : Type} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k) :
    (∑ p : Fin n × Fin n with (p.2 : ℕ) = p.1 + 1, M p.1 p.2) =
      GroundTheory.Automorphic.Whittaker.superdiagSum M := by
  unfold GroundTheory.Automorphic.Whittaker.superdiagSum
  rw [Finset.sum_filter, Fintype.sum_prod_type]
end GlobalTheory.CompanionTheory.WhitDict
