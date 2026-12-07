-- Prove2me | solution 1 for GlobalTheory.BSP.SiteCoord.comp_assoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:48:46.487077+00:00
-- url     : https://prove2.me/submissions/f0af60e1-89c1-4cb5-b780-ab0302170288

import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_bd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableAndCoverPrismHomOfPushoutStatement
import Definitions.hex_4f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismPushoutModAdicPowUniversalStatement
import Definitions.hex_be.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismCoverInjectiveAndDescentStatement
import Definitions.hex_a6.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratifiedCoordinatesOfPrismCover
import Theorems.hex_86.hex_b4.Thm_P2M_GlobalTheory_Prism_Hom_ext__fc72cc082215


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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.SiteCoord
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} {bk : BK K} {d : ℕ}
namespace GlobalTheory.BSP.SiteCoord
theorem _root_.solution {R : Type} [CommRing R] {P₁ P₂ P₃ P₄ : Obj l R} (a : Hom P₃ P₄) (b : Hom P₂ P₃)
    (c : Hom P₁ P₂) : (a.comp b).comp c = a.comp (b.comp c) := Hom.ext' rfl
end GlobalTheory.BSP.SiteCoord
