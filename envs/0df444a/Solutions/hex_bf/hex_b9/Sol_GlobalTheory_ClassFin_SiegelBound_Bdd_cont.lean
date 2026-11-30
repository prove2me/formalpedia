-- Prove2me | solution 1 for GlobalTheory.ClassFin.SiegelBound.Bdd.cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:30:16.631909+00:00
-- url     : https://prove2.me/submissions/dcd019f3-2e31-42d1-840c-7960721ab172

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebra
import Definitions.hex_f8.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_BorelHarishChandra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.SiegelBound
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Type}
omit [DecidableEq ι]
namespace GlobalTheory.ClassFin.SiegelBound
namespace Bdd
theorem _root_.solution {F : T → Matrix ι ι ℂ} (hF : Bdd F) {f : Matrix ι ι ℂ → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, ∀ t, f (F t) ≤ C := by
  obtain ⟨C, hC⟩ := hF
  have hK : IsCompact (Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : ι => Metric.closedBall (0 : ℂ) C) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨B, hB⟩ := hK.bddAbove_image (f := f) hf.continuousOn
  refine ⟨B, fun t => hB ⟨F t, fun i _ j _ => ?_, rfl⟩⟩
  simpa using hC t i j
end Bdd
end GlobalTheory.ClassFin.SiegelBound
