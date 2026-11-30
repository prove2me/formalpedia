-- Prove2me | solution 1 for GlobalTheory.T.hasFiniteAdelicDoubleCosets_of_blockDiagPart_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:17:15.149367+00:00
-- url     : https://prove2.me/submissions/589e92c1-06a9-4924-8e31-61d858b9a350

import Mathlib
import Definitions.hex_d4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasFiniteAdelicDoubleCosetsOfBlockDiagPartImage
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_67.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasFiniteAdelicDoubleCosetsOfBlockDiagPartImageStatement
import Theorems.hex_f5.hex_03.Thm_GlobalTheory_ClassFin_cf_of_cf_blk_image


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)) (e : Matrix ι ι ℚ) (R : Type) [CommRing R] [Algebra ℚ R] (R₀ : Subring R), IsQGroup Γ → e * e = e → (∀ g ∈ Γ, (1 - e.map (algebraMap ℚ ℂ)) * g * e.map (algebraMap ℚ ℂ) = 0) → AdelicPair R R₀ → CF (blk e '' Γ) R R₀ → CF Γ R R₀ := by
  first | exact @GlobalTheory.ClassFin.cf_of_cf_blk_image | exact GlobalTheory.ClassFin.cf_of_cf_blk_image | (intros; apply GlobalTheory.ClassFin.cf_of_cf_blk_image <;> assumption)
end _root_.GlobalTheory.T
