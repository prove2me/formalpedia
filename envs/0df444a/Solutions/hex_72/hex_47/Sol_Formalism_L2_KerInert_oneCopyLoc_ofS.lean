-- Prove2me | solution 1 for Formalism.L2.KerInert.oneCopyLoc_ofS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T03:57:50.590747+00:00
-- url     : https://prove2.me/submissions/929f95de-3d9a-4b06-b483-18199b9c93e8

import Definitions.hex_a8.hex_5a.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1S
import Definitions.hex_e4.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ReBase
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_44.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_RenameBlockSingleVariableSeries
import Definitions.hex_72.hex_22.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OneLetterGaussTranslateOfCmCase
import Definitions.hex_02.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_LatticeOnly
import Definitions.hex_19.hex_b1.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_IntegralSeriesOneLetter
import Definitions.hex_8f.hex_86.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_NotSquareOfJacobiNegOne
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
namespace Formalism.L2.KerInert
theorem _root_.solution (hLE : LamExt) (hT : OneCopyTh1S) (hC : CoordTie) (hM : ModelTieS) (hR : ReadChangeS) :
    OneCopyLoc := by
  intro D cc δ B hcc hδ p _ hp hin lam
  obtain ⟨ι, hι⟩ := hLE p lam
  obtain ⟨c, hc, g2, g3, ε, s2, σ, r, v, e, hLT, h2, h3, hΔ, hε, hS, hσ, hv, hInt⟩ :=
    hT D cc δ B hcc hδ p hp hin lam ι hι
  refine ⟨σ, r, v, hσ, hv, fun s hs => ?_⟩
  obtain ⟨hpser, N, hN, hNp, hNt⟩ := hC D cc δ B hcc hδ p hp hin lam ι hι s hs
  intro C wq hCm hwq
  obtain ⟨hph0, h, Uu, h0, hhi, h1, hlog, hUu, hexp⟩ :=
    hM D cc δ B hcc hδ p hp hin lam ι hι c hc g2 g3 ε s2 hLT h2 h3 hΔ hε hS C wq hCm hwq
  rw [hpser]
  exact hR D p hp lam B.tor.abelian₂ C wq _ h Uu ((ι c)⁻¹) hph0 h0 hhi h1 hlog hUu hexp r v e _
    (hInt (fun τ => s τ 0 0) N hN hNp hNt)
end Formalism.L2.KerInert
