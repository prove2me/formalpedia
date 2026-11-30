-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirFourier.isOpen_polyBall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:58:49.193386+00:00
-- url     : https://prove2.me/submissions/92068469-77d5-4245-92db-9f576959ea30

import Mathlib
import Definitions.hex_c1.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolyBall
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_7b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierTransformInversionLocalFieldPi
import Definitions.hex_19.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRepsSumEqZero
import Theorems.hex_11.hex_a8.Thm_GlobalTheory_SplitWeil_FourierPi_isOpen_box


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier ValuativeRel
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirFourier
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.MirFourier
theorem _root_.solution (n : ℕ) (t : kˣ) :
    IsOpen (polyBall (k := k) n t : Set (Multiplicative (Fin n → k))) := by
  have h : (polyBall (k := k) n t : Set (Multiplicative (Fin n → k))) =
      Multiplicative.toAdd ⁻¹' FourierPi.box (Fin n) t := by
    ext x
    exact ⟨fun hx i _ => hx i, fun hx i => hx i trivial⟩
  rw [h]
  exact (FourierPi.isOpen_box t).preimage continuous_toAdd
end GlobalTheory.CompanionTheory.MirFourier
