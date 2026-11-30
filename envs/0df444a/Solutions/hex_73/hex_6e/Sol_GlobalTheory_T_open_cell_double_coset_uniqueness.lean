-- Prove2me | solution 1 for GlobalTheory.T.open_cell_double_coset_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:28:18.881477+00:00
-- url     : https://prove2.me/submissions/cbe1e01b-c5f3-4cbf-a788-95fe5f37cd40

import Mathlib
import Definitions.hex_e5.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellDoubleCosetUniqueness
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ad.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellDoubleCosetUniquenessStatement
import Theorems.hex_d5.hex_ae.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Stab_mem_of_double_coset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (i t : ℕ) (r : Mir k ((i + 1) + t)) (d d' : Fin (t + 1) → k), ∀ h ∈ HPG k (i + 1) (t + 1),
  dEmb k i t d * wEl k i t * sEmb k ((i + 1) + t) r = h * dEmb k i t d' * wEl k i t →
  ∃ h' ∈ HPG k i (t + 1), castM k (by omega) h' = r := by
  first | exact @GlobalTheory.CompanionTheory.BZPhiPG.Stab.mem_of_double_coset | exact GlobalTheory.CompanionTheory.BZPhiPG.Stab.mem_of_double_coset | (intros; apply GlobalTheory.CompanionTheory.BZPhiPG.Stab.mem_of_double_coset <;> assumption)
end _root_.GlobalTheory.T
