-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualCusp.isCuspForm_conj_invA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:01:56.529394+00:00
-- url     : https://prove2.me/submissions/b067bb7f-cd24-45f1-95cb-e3131ed0dde2

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_3a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothConjugateInverseMem
import Definitions.hex_2e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartStarInvT
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_9c.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormConjugateInverse
import Theorems.hex_64.hex_52.Thm_GlobalTheory_CompanionTheory_DualCusp_isAutForm_dual
import Theorems.hex_d1.hex_70.Thm_GlobalTheory_CompanionTheory_DualCusp_isCuspidal_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec
open PositivityTheory.PRW.GKD GlobalTheory.SmGL GlobalTheory.ThetaPull
open GlobalTheory.CompanionTheory.DualCusp
namespace GlobalTheory.CompanionTheory.DualCusp
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
    (φ : Sm E a) (hψ : (fun g => star (φ.1 (invA E a g))) ∈ Sm E a) (h : IsCuspForm φ) :
    IsCuspForm (⟨fun g => star (φ.1 (invA E a g)), hψ⟩ : Sm E a) :=
  ⟨isAutForm_dual h.1, isCuspidal_dual h.1.left h.2⟩
end GlobalTheory.CompanionTheory.DualCusp
