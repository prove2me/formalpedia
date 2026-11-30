-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirLevi.Bump.bumpF_mul_nbhd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:46:25.658373+00:00
-- url     : https://prove2.me/submissions/f7011ec3-b8f3-40ed-bc8b-ab30358c2bcb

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
import Theorems.hex_c8.hex_31.Thm_GlobalTheory_CompanionTheory_MirLevi_Bump_bumpF_fix
import Theorems.hex_d1.hex_3d.Thm_GlobalTheory_CompanionTheory_MirLevi_decomp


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
theorem _root_.solution (g x : Mir k n) (hx : x ∈ nbhd ρ s e) :
    bumpF ρ s e (g * x) = bumpF ρ s e g := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have h := bumpF_fix ρ s e (mirabolicProjection k n g) (mirabolicProjection k n x) (mvec g) (mvec x) h1 h2 h3 h4
  rwa [← decomp g, ← decomp x] at h
end GlobalTheory.CompanionTheory.MirLevi.Bump
