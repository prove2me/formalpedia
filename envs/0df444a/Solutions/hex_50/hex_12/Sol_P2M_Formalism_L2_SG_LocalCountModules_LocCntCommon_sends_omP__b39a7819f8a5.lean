-- Prove2me | solution 1 for P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_sends_omP__b39a7819f8a5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:33:08.350965+00:00
-- url     : https://prove2.me/submissions/2bddd7d2-1ca8-4ad5-8ca9-b2e4742efd05

import Definitions.hex_50.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_OmPMemSpan
import Definitions.hex_d8.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_DlRSwapZero
import Theorems.hex_6f.hex_51.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_om_swap
import Theorems.hex_ea.hex_bf.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_omP_mem
import Theorems.hex_42.hex_ac.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_sends_omP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCntCommon
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.LocCntCommon
theorem _root_.solution {f₁ f₁' f₂ f₂' : Fin (r + 1) → V} (φ' : H.Wb f₁' ≃ₗ[E] H.Wb f₂')
    (hD₁ : IsUnit (H.Dl f₁ f₁' (r + 1))) (hD₂ : IsUnit (H.Dl f₂ f₂' (r + 1)))
    (hs : H.SendsTo φ'.toLinearMap (M.L.cj (H.Dl f₂ f₂' (r + 1))) (M.L.cj (H.Dl f₁ f₁' (r + 1)))
      (H.om f₁ f₁') (H.om f₂ f₂')) :
    φ' (H.mkW f₁' ⟨omP H f₁' f₁, omP_mem H f₁' f₁ (unit_swap H f₁ f₁' hD₁)⟩) =
      H.mkW f₂' ⟨omP H f₂' f₂, omP_mem H f₂' f₂ (unit_swap H f₂ f₂' hD₂)⟩ := by
  have hs' : H.SendsTo φ'.toLinearMap (H.Dl f₂' f₂ (r + 1)) (H.Dl f₁' f₁ (r + 1)) (H.om' f₁' f₁)
      (H.om' f₂' f₂) := by
    rw [dl_swap_full H f₂ f₂', dl_swap_full H f₁ f₁', om_swap H f₁ f₁', om_swap H f₂ f₂']
    exact hs
  exact sends_omP H φ' (unit_swap H f₁ f₁' hD₁) (unit_swap H f₂ f₂' hD₂) hs'
end Formalism.L2.SG.LocalCountModules.LocCntCommon
