-- Prove2me | solution 2 for GlobalTheory.T.wittVector_map_breuilKisin_ev_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:17:05.727048+00:00
-- url     : https://prove2.me/submissions/b66382fc-ddb9-484e-b543-9f12b0c09615

import Mathlib
import Definitions.hex_46.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorMapBreuilKisinEvEq
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_a0.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorMapBreuilKisinEvEqStatement
import Theorems.hex_ee.hex_43.Thm_GlobalTheory_BSP_wmap_ev_eq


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (O : Type) [CommRing O] [IsDomain O] [CharP O l] [PerfectRing O l] (ψ ψ' : OCb l →+* O), ψ bk.flat ≠ 0 → IsAdicComplete (Ideal.span {ψ bk.flat}) O → (∀ s : bk.S, ψ ((bk.ev s).coeff 0) = ψ' ((bk.ev s).coeff 0)) → ∀ s : bk.S, WittVector.map ψ (bk.ev s) = WittVector.map ψ' (bk.ev s) := by
  first | exact @GlobalTheory.BSP.wmap_ev_eq | exact GlobalTheory.BSP.wmap_ev_eq | (intros; apply GlobalTheory.BSP.wmap_ev_eq <;> assumption)
end _root_.GlobalTheory.T
