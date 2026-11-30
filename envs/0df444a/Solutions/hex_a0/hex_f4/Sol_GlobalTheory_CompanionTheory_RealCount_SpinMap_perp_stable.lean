-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.SpinMap.perp_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:32:47.158869+00:00
-- url     : https://prove2.me/submissions/a8c2f57a-23c8-43a9-9524-d6a0d026ab6e

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_e8.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinGlRelationsAdjointStatement
import Definitions.hex_c2.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LoweringWordsSpanStatement
import Definitions.hex_03.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinTensorHighestWeight
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexOrder
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.SpinMap
variable {n : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.RealCount.SpinMap
theorem _root_.solution (M : Matrix ι ι ℂ) (R : Submodule ℂ (ι → ℂ)) (h : ∀ r ∈ R, Mᴴ *ᵥ r ∈ R)
    {k : ι → ℂ} (hk : k ∈ perp R) : M *ᵥ k ∈ perp R := by
  intro r hr
  have := hk _ (h r hr)
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec] at this
  exact this
end GlobalTheory.CompanionTheory.RealCount.SpinMap
