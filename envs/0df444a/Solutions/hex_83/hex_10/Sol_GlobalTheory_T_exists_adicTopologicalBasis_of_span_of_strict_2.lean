-- Prove2me | solution 2 for GlobalTheory.T.exists_adicTopologicalBasis_of_span_of_strict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:44:28.049426+00:00
-- url     : https://prove2.me/submissions/bbdf3f2a-4147-4f20-a22a-cee7a0cee254

import Mathlib
import Definitions.hex_3c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicTopologicalBasisOfSpanOfStrict
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_23.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicTopologicalBasisOfSpanOfStrictStatement
import Theorems.hex_cd.hex_1f.Thm_GlobalTheory_BSP_exists_topBasis_of_span_of_strict
import Theorems.hex_cf.hex_7f.Thm_GlobalTheory_ExpImage_Solv_sum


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S A : Type) [CommRing S] [CommRing A] (s : S →+* A) (I : Ideal S) (ι : Type) (b : ι → A) (i₀ : ι), b i₀ = 1 → I.FG → IsAdicComplete I S → IsAdicComplete (I.map s) A → (∀ x : A, ∃ a : ι →₀ S, x - a.sum (fun i y => s y * b i) ∈ I.map s) → (∀ n : ℕ, ∃ m : ℕ, ∀ a : ι →₀ S, a.sum (fun i y => s y * b i) ∈ (I ^ m).map s → ∀ i, a i ∈ I ^ n) → ∃ TB : TopBasis s I ι, TB.b = b := by
  first | exact @GlobalTheory.BSP.exists_topBasis_of_span_of_strict | exact GlobalTheory.BSP.exists_topBasis_of_span_of_strict | (intros; apply GlobalTheory.BSP.exists_topBasis_of_span_of_strict <;> assumption)
end _root_.GlobalTheory.T
