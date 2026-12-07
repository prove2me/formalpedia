-- Prove2me | solution 1 for GlobalTheory.T.exists_acris_ring_hom_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:48:49.954588+00:00
-- url     : https://prove2.me/submissions/0f986d46-61b3-4397-b002-c245d86ef273

import Mathlib
import Definitions.hex_e5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisRingHomBounded
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisRingHomBoundedStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_30.Thm_GlobalTheory_AcrisDisc_exists_acris_to_disc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K), ∃ γ : Per.Acris l →+* bk.DA bk.ρ₀, (∀ a : Ainf l, γ (algebraMap (Ainf l) (Per.Acris l) a) = bk.iA a) ∧ ∀ x, ‖γ x‖ ≤ 1 := by
  first | exact @GlobalTheory.AcrisDisc.exists_acris_to_disc | exact GlobalTheory.AcrisDisc.exists_acris_to_disc | (intros; apply GlobalTheory.AcrisDisc.exists_acris_to_disc <;> assumption)
end _root_.GlobalTheory.T
