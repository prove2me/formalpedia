-- Prove2me | solution 1 for GlobalTheory.BSP.fhom_ext_bk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:13:44.544293+00:00
-- url     : https://prove2.me/submissions/990cbbd7-9966-4514-a028-0e4430adb3b2

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_12.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemiBCInjectiveOfInjective
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrismCoverReceivingBreuilKisinStatement
import Definitions.hex_be.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismCoverInjectiveAndDescentStatement
import Definitions.hex_f3.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalHomExtBreuilKisinPrism
import Theorems.hex_59.hex_d5.Thm_GlobalTheory_BSP_FHom_ext_u
import Theorems.hex_1a.hex_e5.Thm_GlobalTheory_BSP_FHom_eq_of_tr
import Theorems.hex_71.hex_09.Thm_GlobalTheory_BSP_FHom_eq_of_inj
import Theorems.hex_3b.hex_95.Thm_GlobalTheory_T_exists_prism_cover_receiving_breuilKisin
import Theorems.hex_2f.hex_2b.Thm_GlobalTheory_T_prism_cover_injective_and_descent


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
open GlobalTheory GlobalTheory.BSP
variable {l : ℕ} {R : Type} [CommRing R]
namespace GlobalTheory.BSP
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (M M' : FCrys l ↥(OL K))
    (u u' : FHom M M'), u.u bk.prism = u'.u bk.prism → u = u' := by
  intro l _ K bk M M' u u' hbk
  apply FHom.ext_u
  intro B
  obtain ⟨C, h, ⟨g⟩, hc⟩ := GlobalTheory.T.exists_prism_cover_receiving_breuilKisin l K bk B
  have hC := FHom.eq_of_tr u u' g hbk
  exact FHom.eq_of_inj u u' h (GlobalTheory.T.prism_cover_injective_and_descent l _ B C h hc).1 hC
end GlobalTheory.BSP
