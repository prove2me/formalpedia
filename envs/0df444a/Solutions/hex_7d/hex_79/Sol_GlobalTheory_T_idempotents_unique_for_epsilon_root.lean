-- Prove2me | solution 1 for GlobalTheory.T.idempotents_unique_for_epsilon_root
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:54:29.120358+00:00
-- url     : https://prove2.me/submissions/638fa339-f470-4787-a071-f470e09d2595

import Mathlib
import Definitions.hex_27.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsUniqueForEpsilonRoot
import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Definitions.hex_35.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementPropertiesStatement
import Definitions.hex_e6.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsUniqueForEpsilonRootStatement
import Theorems.hex_41.hex_b3.Thm_GlobalTheory_CompanionTheory_ContUniv_idem_unique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
set_option maxHeartbeats 1000000
theorem solution : ∀ {l : ℕ} [Fact l.Prime] (ε : Eps l) (t : PAlg l) (m : ℕ) (x : t.U) (e e' : ZMod (l ^ m) → t.A),
  CompleteOrthogonalIdempotents e → CompleteOrthogonalIdempotents e' →
  (∀ c, t.sharp (e c) * (x - t.sharp (t.s (ε.e m)) ^ c.val) = 0) →
  (∀ c, t.sharp (e' c) * (x - t.sharp (t.s (ε.e m)) ^ c.val) = 0) → e = e' := by
  first | exact @GlobalTheory.CompanionTheory.ContUniv.idem_unique | (intros; apply GlobalTheory.CompanionTheory.ContUniv.idem_unique <;> all_goals assumption)
