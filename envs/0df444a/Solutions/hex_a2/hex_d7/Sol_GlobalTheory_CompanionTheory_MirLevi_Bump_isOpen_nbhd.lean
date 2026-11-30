-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirLevi.Bump.isOpen_nbhd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:47:58.209492+00:00
-- url     : https://prove2.me/submissions/e18ff0fc-891d-4421-bd31-79fe6e3468be

import Mathlib
import Definitions.hex_3a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MvecLeviMulUv
import Definitions.hex_d0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemTwKerPolyBall
import Definitions.hex_19.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRepsSumEqZero
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_70.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinus
import Definitions.hex_a0.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirProj
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_53.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedBallIndicator
import Theorems.hex_26.hex_61.Thm_GlobalTheory_CompanionTheory_MirLevi_Bump_isOpen_intM
import Theorems.hex_81.hex_41.Thm_GlobalTheory_CompanionTheory_MirLevi_Bump_continuous_mvec
import Theorems.hex_15.hex_f5.Thm_GlobalTheory_CompanionTheory_MirLevi_Bump_continuous_lv
import Theorems.hex_34.hex_68.Thm_GlobalTheory_CompanionTheory_BZMirFun_continuous_mirProj
import Theorems.hex_07.hex_70.Thm_GlobalTheory_CompanionTheory_LeibPhi_IsHK_inter
import Theorems.hex_6e.hex_49.Thm_GlobalTheory_CompanionTheory_MirFourier_isOpen_polyBall
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.MirLevi ValuativeRel
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirLevi GlobalTheory.CompanionTheory.MirLevi.Bump
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]
variable (ρ : Representation ℂ (LH k n) E) (s : kˣ) (e : E)
namespace GlobalTheory.CompanionTheory.MirLevi.Bump
theorem _root_.solution (hρ : IsSmooth ρ) : IsOpen (nbhd ρ s e) := by
  have hp := GlobalTheory.CompanionTheory.BZMirFun.continuous_mirProj k n
  refine (isOpen_intM.preimage hp).inter ((isOpen_intM.preimage (continuous_inv.comp hp)).inter
    (((hρ e).preimage (continuous_lv.comp hp)).inter ?_))
  exact (isOpen_polyBall n s).preimage (continuous_ofAdd.comp continuous_mvec)
end GlobalTheory.CompanionTheory.MirLevi.Bump
