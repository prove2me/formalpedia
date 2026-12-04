-- Prove2me | solution 1 for GlobalTheory.BSP.DiscSer.norm_X_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:16:36.568042+00:00
-- url     : https://prove2.me/submissions/ff89c489-92c7-488e-af99-9fe52c39593f

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormCoeffWittDisc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b7.hex_6f.Thm_GlobalTheory_BSP_norm_toDisc_pow_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.DiscSer
variable (l : ℕ) {W : Type} [CommRing W] (ρ : ℝ≥0)
namespace GlobalTheory.BSP.DiscSer
theorem _root_.solution (hρ0 : 0 < ρ) (m : ℕ) :
    ‖algebraMap W⟦X⟧ (PreDisc l (X : W⟦X⟧) ρ) (X ^ m)‖ ≤ (ρ : ℝ) ^ m := by
  have := norm_toDisc_pow_le (l := l) (u := (X : W⟦X⟧)) (ρ := ρ) m hρ0
  rwa [toDisc, RingHom.comp_apply, norm_ofPre] at this
end GlobalTheory.BSP.DiscSer
