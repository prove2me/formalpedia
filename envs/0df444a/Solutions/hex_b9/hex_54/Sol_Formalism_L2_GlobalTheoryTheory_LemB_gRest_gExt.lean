-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LemB.gRest_gExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:32:06.375686+00:00
-- url     : https://prove2.me/submissions/e9672cdb-8f58-45d6-a0ea-0b9f720ede3d

import Definitions.hex_c3.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_IntegralTensorBasisLinIndep
import Definitions.hex_b7.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_PairingContinuityBound
import Definitions.hex_c0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_PairingEqLimitPairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (τ₀ : ι) (κ : ι → Type) [∀ τ, Fintype (κ τ)]
  [∀ τ, DecidableEq (κ τ)] (b : ∀ τ, κ τ → MvPolynomial (Fin N × Fin N) ℂ) (O : Subring ℂ)
namespace Formalism.L2.GlobalTheoryTheory.LemB
theorem _root_.solution (g : ∀ τ : {τ // τ ≠ τ₀}, κ τ.1) (k : κ τ₀) : gRest τ₀ κ (gExt τ₀ κ g k) = g := by
  funext τ
  unfold gRest gExt
  rw [dif_neg τ.2]
end Formalism.L2.GlobalTheoryTheory.LemB
