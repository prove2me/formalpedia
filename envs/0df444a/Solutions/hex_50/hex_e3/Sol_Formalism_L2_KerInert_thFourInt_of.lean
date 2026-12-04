-- Prove2me | solution 1 for Formalism.L2.KerInert.thFourInt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:15:27.317606+00:00
-- url     : https://prove2.me/submissions/48eed8e9-3d43-425e-92e9-d5a35573426f

import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_22.hex_01.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ThFourIntOf
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
namespace Formalism.L2.KerInert
theorem _root_.solution (hA : OneCopyLoc) (hB : LocInv) (hC : FourProd) (hD : GlobONB) (hE : AlgZero) : ThFourInt := by
  intro D cc δ B hcc hδ p _ hp hin lam s hs
  obtain ⟨σ, r, v, hσ, hv, hint⟩ := hA D cc δ B hcc hδ p hp hin lam
  obtain ⟨r₄, v₄, hv₄, hint₄⟩ := hC D cc δ B hcc hδ p hp hin lam σ r v hσ hv
    (fun s1 hs1 => ⟨hE D cc δ B hcc hδ p hp hin 1 1 s1 hs1, hint s1 hs1⟩)
  obtain ⟨rb, b, hb, hon, hloc⟩ := hD D p hp hin lam
  refine ⟨rb, b, hb, hon, ?_⟩
  intro C wq hC hwq
  exact hB D cc δ hcc hδ p hp hin lam σ hσ 2 2 _ r₄ rb v₄ _ _ hv₄ (hloc σ hσ) (hint₄ s hs) C wq hC hwq
end Formalism.L2.KerInert
