-- Prove2me | solution 1 for GlobalTheory.T.exists_of_pow_le_of_pow_le_same_adicTopology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:23:22.828243+00:00
-- url     : https://prove2.me/submissions/30cbf117-b4c2-4cbc-bc2e-e5ecc5220e43

import Mathlib
import Definitions.hex_ad.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOfPowLeOfPowLeSameAdicTopology
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_d2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOfPowLeOfPowLeSameAdicTopologyStatement
import Theorems.hex_d7.hex_f1.Thm_GlobalTheory_BSP_TopBasis_exists_of_pow_le_of_pow_le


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
theorem _root_.solution : ∀ (S A : Type) [CommRing S] [CommRing A] (s : S →+* A) (I : Ideal S) (ι : Type) (TB : TopBasis s I ι) (I' : Ideal S) (n m : ℕ), IsHausdorff I S → 0 < n → 0 < m → I ^ n ≤ I' → I' ^ m ≤ I → ∃ TB' : TopBasis s I' ι, TB'.b = TB.b ∧ TB'.c = TB.c := by
  first | exact @GlobalTheory.BSP.TopBasis.exists_of_pow_le_of_pow_le | exact GlobalTheory.BSP.TopBasis.exists_of_pow_le_of_pow_le | (intros; apply GlobalTheory.BSP.TopBasis.exists_of_pow_le_of_pow_le <;> assumption)
end _root_.GlobalTheory.T
