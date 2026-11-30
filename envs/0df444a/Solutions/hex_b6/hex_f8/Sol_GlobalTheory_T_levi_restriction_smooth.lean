-- Prove2me | solution 1 for GlobalTheory.T.levi_restriction_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:44:25.085117+00:00
-- url     : https://prove2.me/submissions/e94d12a6-578d-4788-af94-7d211e833ba6

import Mathlib
import Definitions.hex_7f.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRestrictionSmooth
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_7b.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRestrictionSmoothStatement
import Theorems.hex_0a.hex_a6.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_sm_lev_slice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (r s : ℕ) (F : GA E (r + s) → ℂ), F ∈ Sm E (r + s) → (fun m : GA E r => F (lev (Ad E) r s (m, 1))) ∈ Sm E r := by
  first | exact @GlobalTheory.CompanionTheory.CTFin.Slice1.sm_lev_slice | exact GlobalTheory.CompanionTheory.CTFin.Slice1.sm_lev_slice | (intros; apply GlobalTheory.CompanionTheory.CTFin.Slice1.sm_lev_slice <;> assumption)
end _root_.GlobalTheory.T
