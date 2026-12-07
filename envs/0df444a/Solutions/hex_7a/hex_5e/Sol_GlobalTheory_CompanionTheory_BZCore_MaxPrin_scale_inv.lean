-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZCore.MaxPrin.scale_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:19:18.388888+00:00
-- url     : https://prove2.me/submissions/3aa017b9-8d2d-49cf-af04-b9f90b4541c1

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_b8.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClopenCoset
import Definitions.hex_3a.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZpowMulVec
import Definitions.hex_3c.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaximumPrincipleLatticeFunctions
import Theorems.hex_e8.hex_e7.Thm_GlobalTheory_CompanionTheory_BZCore_MaxPrin_scale
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair GlobalTheory.CompanionTheory.BZCore
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZCore GlobalTheory.CompanionTheory.BZCore.MaxPrin
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {d : ℕ}
namespace GlobalTheory.CompanionTheory.BZCore.MaxPrin
theorem _root_.solution (z : GL (Fin d) k) (ϖ : k)
    (hz : (z : Matrix (Fin d) (Fin d) k) = ϖ • (1 : Matrix (Fin d) (Fin d) k)) (hϖ0 : ϖ ≠ 0)
    (F : COSub k d → (Fin d → k) → ℂ)
    (hS : ∀ (L : COSub k d) (x : Fin d → k), F (L.act z) ((z : Matrix (Fin d) (Fin d) k).mulVec x) = F L x)
    (r : ℤ) (y : Fin d → k) : F (latZ z r) y = F (latZ z 0) (ϖ ^ (-r) • y) := by
  rw [← scale z ϖ hz hϖ0 F hS r, smul_smul, ← zpow_add₀ hϖ0, add_neg_cancel, zpow_zero, one_smul]
end GlobalTheory.CompanionTheory.BZCore.MaxPrin
