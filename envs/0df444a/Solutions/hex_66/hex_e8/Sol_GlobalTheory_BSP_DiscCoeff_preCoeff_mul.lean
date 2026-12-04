-- Prove2me | solution 1 for GlobalTheory.BSP.DiscCoeff.preCoeff_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:29:43.193579+00:00
-- url     : https://prove2.me/submissions/935cde6f-8fde-43f5-93e3-8af16bfe0391

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_28.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopologicalBasisCoeffDiscExtension
import Theorems.hex_37.hex_d1.Thm_GlobalTheory_BSP_DiscCoeff_exists_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
namespace GlobalTheory.BSP.DiscCoeff
theorem _root_.solution (p : PreDisc l u ρ) (q : PreDisc l (s u) ρ) :
    preCoeff l s u ρ c (preMap l u ρ (s u) ρ s p * q) = p * preCoeff l s u ρ c q := by
  obtain ⟨w, m, rfl⟩ := exists_eq p
  obtain ⟨a, n, rfl⟩ := exists_eq q
  have e : preMap l u ρ (s u) ρ s (algebraMap S _ w * IsLocalization.Away.invSelf (l : S) ^ m) *
      (algebraMap A _ a * IsLocalization.Away.invSelf (l : A) ^ n) =
      algebraMap A (PreDisc l (s u) ρ) (s w * a) * IsLocalization.Away.invSelf (l : A) ^ (m + n) := by
    rw [map_mul, map_pow, preMap_alg, preMap_inv, map_mul]; ring
  rw [e, preCoeff_mono, preCoeff_mono, hc, map_mul]; ring
end GlobalTheory.BSP.DiscCoeff
