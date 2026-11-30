-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.Lin.intC_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:30:21.118624+00:00
-- url     : https://prove2.me/submissions/3e13191b-22c9-4e14-a21f-7bf2297a2ff5

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_4f.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationMapsLinear
import Theorems.hex_11.hex_61.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Lin_muD_add
import Theorems.hex_41.hex_90.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Lin_tw_add
import Theorems.hex_46.hex_78.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Lin_tw_lc
import Theorems.hex_82.hex_09.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Lin_tw_cs
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Lin
open GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.SmIntEl
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {i t : ℕ} {τ : MRep k (i + 1)} {σ : GRep k (t + 1)}
namespace GlobalTheory.CompanionTheory.BZPhiPG.Lin
theorem _root_.solution (ψ : AddChar k Circle) (hψ : Continuous ψ) (f g : XS τ σ) (y : Mir k ((i + 1) + t + 1)) :
    intC ψ (f + g) y = intC ψ f y + intC ψ g y :=
  (congrArg (@smInt _ _ (borel _) _ _ (muD k (t + 1))) (tw_add ψ f g y)).trans
    (muD_add (t + 1) (tw_lc ψ hψ f y) (tw_cs ψ f y) (tw_lc ψ hψ g y) (tw_cs ψ g y))
end GlobalTheory.CompanionTheory.BZPhiPG.Lin
