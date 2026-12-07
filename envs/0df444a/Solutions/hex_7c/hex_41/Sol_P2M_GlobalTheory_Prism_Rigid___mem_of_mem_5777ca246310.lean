-- Prove2me | solution 1 for P2M_GlobalTheory_Prism_Rigid___mem_of_mem_5777ca246310
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:37:24.840485+00:00
-- url     : https://prove2.me/submissions/f75ee13c-9681-4f60-98fe-69a4915bf16f

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_fd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvertibleIdealEqOfNotLeMaximalMulStatement
import Definitions.hex_10.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimeNotMemSqAndDeltaNotMemStatement
import Definitions.hex_b3.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismHomMapIdealEq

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
open GlobalTheory GlobalTheory.Prism GlobalTheory.Prism.Rigid
namespace GlobalTheory.Prism.Rigid
theorem _root_.solution {l : ℕ} (hl : 0 < l) {A : Type} [CommRing A] (D : Delta l A) {m : Ideal A}
    (hlm : (l : A) ∈ m) {x : A} (hx : x ∈ m) : D.φ x ∈ m := by
  rw [D.φ_eq]
  exact Ideal.add_mem _ (Ideal.pow_mem_of_mem _ hx _ hl) (Ideal.mul_mem_right _ _ hlm)
end GlobalTheory.Prism.Rigid
