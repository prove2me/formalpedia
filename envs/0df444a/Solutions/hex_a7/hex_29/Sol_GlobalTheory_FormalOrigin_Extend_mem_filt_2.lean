-- Prove2me | solution 2 for GlobalTheory.FormalOrigin.Extend.mem_filt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:31:59.555727+00:00
-- url     : https://prove2.me/submissions/c0e223e7-7f8c-429b-baab-e03441766bfe

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_b4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesOfDerivationsKill
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallMemFilt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin
open GlobalTheory GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend
theorem solution {σ R : Type} [CommRing R] (I : Ideal R) (k : ℕ) (F : MvPowerSeries σ R) :
    F ∈ filt I k ↔ ∀ α, MvPowerSeries.coeff α F ∈ I ^ (k - α.degree) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold filt; try unfold MvPowerSeries.coeff; try unfold degree; first | tauto | simp_all | grind | aesop)
