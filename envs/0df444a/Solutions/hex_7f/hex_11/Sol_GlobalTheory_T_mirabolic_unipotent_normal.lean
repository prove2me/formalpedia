-- Prove2me | solution 1 for GlobalTheory.T.mirabolic_unipotent_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:07:55.898046+00:00
-- url     : https://prove2.me/submissions/df9775fb-b72e-48e0-b755-784b803ca464

import Mathlib
import Definitions.hex_b8.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicUnipotentNormal
import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicUnipotentNormalStatement
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_CompanionTheory_LeibPhi_UNorm_mirUin_normal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibPhi Topology
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ), (MirUin k n).Normal := by
  first | exact @GlobalTheory.CompanionTheory.LeibPhi.UNorm.mirUin_normal | exact GlobalTheory.CompanionTheory.LeibPhi.UNorm.mirUin_normal | (intros; apply GlobalTheory.CompanionTheory.LeibPhi.UNorm.mirUin_normal <;> assumption)
end _root_.GlobalTheory.T
