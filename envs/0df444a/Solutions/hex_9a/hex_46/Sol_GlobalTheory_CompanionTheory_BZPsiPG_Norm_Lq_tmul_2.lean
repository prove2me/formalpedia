-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.BZPsiPG.Norm.Lq_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:26:38.567634+00:00
-- url     : https://prove2.me/submissions/e7b23f0e-eb40-440d-8177-4ff21d200946

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_e1.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingMirabolicVanishing
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInduction
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_c9.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeOfProductInducedIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.Norm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {i t : ℕ} (τ : MRep k i) (σ : GRep k t)
theorem solution (s : ℝ) (y : τ.V) (w : σ.V) :
    Lq τ σ s (mkT τ s y ⊗ₜ[ℂ] w) = PiTensorProduct.tprod ℂ (pairT (mkY τ y) w) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
