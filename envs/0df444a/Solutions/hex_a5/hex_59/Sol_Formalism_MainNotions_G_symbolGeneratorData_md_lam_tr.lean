-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.md_lam_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:05:18.965818+00:00
-- url     : https://prove2.me/submissions/233e6eb4-bd2d-423c-82fa-222e37263cf3

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_4c.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_MdWeightMapDomain
import Theorems.hex_4e.hex_a9.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_sDegs_rename
import Theorems.hex_54.hex_f9.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_eL_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {O : Type} [CommRing O] [IsDomain O] {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (F : Frames n' r) (j : ℤ)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution {n : ℕ} [NeZero n] (S' : Set ℤ) (S : Set (Fin (Mj F j))) (hS : ∀ i, eL F j i ∈ S' ↔ i ∈ S)
    (A0 : MvPolynomial (Fin (Mj F j) × Fin n) O) :
    lam1S LZ S' (rename (fun v : Fin (Mj F j) × Fin n => (eL F j v.1, v.2)) A0) = lam1S (LLs F j).toLetters S A0 := by
  unfold lam1S
  rw [md_sDegs_rename (eL F j) (md_eL_inj F j) (LLs F j).toLetters LZ S S' (fun i => rfl) hS]
end Formalism.MainNotions.G.symbolGeneratorData
