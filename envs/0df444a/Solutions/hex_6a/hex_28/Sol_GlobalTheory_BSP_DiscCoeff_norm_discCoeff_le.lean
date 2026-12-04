-- Prove2me | solution 1 for GlobalTheory.BSP.DiscCoeff.norm_discCoeff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:14:27.915332+00:00
-- url     : https://prove2.me/submissions/07f0656e-3f2a-42c5-bb2e-d700d6b9e2cd

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_28.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopologicalBasisCoeffDiscExtension
import Theorems.hex_63.hex_84.Thm_GlobalTheory_BSP_DiscCoeff_discCoeff_ofPre
import Theorems.hex_d6.hex_01.Thm_GlobalTheory_BSP_DiscCoeff_continuous_discCoeff
import Theorems.hex_7e.hex_f5.Thm_GlobalTheory_BSP_denseRange_ofPre
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.DiscCoeff
variable {l : ℕ}
variable (l) {A S : Type} [CommRing A] [CommRing S] (s : S →+* A) (u : S) (ρ : ℝ≥0) (c : A →+ S)
variable {l s u ρ c}
variable (hc : ∀ a x, c (s a * x) = a * c x)
include hc
variable (l s u ρ c)
variable {l s u ρ c}
namespace GlobalTheory.BSP.DiscCoeff
theorem _root_.solution (y : Disc l (s u) ρ) : ‖discCoeff l s u ρ c hc y‖ ≤ ‖y‖ := by
  refine (denseRange_ofPre l (s u) ρ).induction_on y
    (isClosed_le (continuous_norm.comp (continuous_discCoeff hc)) continuous_norm) fun q => ?_
  rw [discCoeff_ofPre, norm_ofPre, norm_ofPre]
  exact norm_preCoeff_le hc q
end GlobalTheory.BSP.DiscCoeff
