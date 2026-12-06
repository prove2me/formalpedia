-- Prove2me | solution 1 for GlobalTheory.T.closedDisc_topologicalBasis_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:44:18.224254+00:00
-- url     : https://prove2.me/submissions/7df7236e-d36f-4778-b804-e961105ef302

import Mathlib
import Definitions.hex_fe.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscTopologicalBasisExpansion
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_3a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscTopologicalBasisExpansionStatement
import Theorems.hex_33.hex_0d.Thm_GlobalTheory_BSP_DiscExpand_disc_expand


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (A : Type) [CommRing A] (s : bk.S →+* A) (ι : Type) (TB : TopBasis s bk.J ι) (ρ : ℝ≥0), 0 < ρ → ρ < 1 → ∀ j : bk.DS ρ →+* Disc l (s X) ρ, IsDiscMap s j → ∀ cD : ι → (Disc l (s X) ρ →+ bk.DS ρ), ((∀ i a, cD i (toDisc l (s X) ρ a) = toDisc l (X : bk.S) ρ (TB.c i a)) ∧ (∀ i x y, cD i (j x * y) = x * cD i y) ∧ (∀ i y, ‖cD i y‖ ≤ ‖y‖)) → ∀ y, Filter.Tendsto (fun i => cD i y) Filter.cofinite (nhds 0) ∧ HasSum (fun i => j (cD i y) * toDisc l (s X) ρ (TB.b i)) y := by
  first | exact @GlobalTheory.BSP.DiscExpand.disc_expand | exact GlobalTheory.BSP.DiscExpand.disc_expand | (intros; apply GlobalTheory.BSP.DiscExpand.disc_expand <;> assumption)
end _root_.GlobalTheory.T
