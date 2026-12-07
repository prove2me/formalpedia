-- Prove2me | solution 1 for GlobalTheory.BSP.StratCrys.semiBC_fracMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:31:37.03714+00:00
-- url     : https://prove2.me/submissions/c81c2cc5-b996-42db-b773-ea9d5f851d62

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_0b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemilinearBaseChangeIffIsBaseChangeStatement
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrismCoverReceivingBreuilKisinStatement
import Definitions.hex_bb.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveAndRangeOfPrismCoverStatement
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStratifiedPhiModuleValueStatement
import Definitions.hex_b0.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStratifiedValueTransitionBaseChangeStatement
import Definitions.hex_cf.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalizedFractionSemilinearTransitionStatement
import Definitions.hex_ef.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemilinearBaseChangeLocalizedOfTorsionBoundedStatement
import Definitions.hex_44.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinHomEisensteinSpanAndNonZeroDivisorStatement
import Definitions.hex_ae.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusOnStratifiedValueStatement
import Definitions.hex_51.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratifiedValueFrobeniusCommTransitionStatement
import Definitions.hex_3c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearizedFrobeniusInvertibleUpToPowStatement
import Definitions.hex_a9.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFramedFCrystalOfStratifiedPhiModule
import Theorems.hex_ac.hex_63.Thm_GlobalTheory_BSP_StratCrys_exists_semiBC
import Theorems.hex_96.hex_f3.Thm_GlobalTheory_BSP_StratCrys_isFrac_fracMap
import Theorems.hex_0e.hex_36.Thm_GlobalTheory_T_isSemilinearBaseChange_localized_of_torsion_bounded
import Theorems.hex_37.hex_04.Thm_GlobalTheory_T_linearizedFrobenius_invertible_up_to_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.StratCrys
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} {bk : BK K} {d : ℕ} {S : Strat bk d}
namespace GlobalTheory.BSP.StratCrys
theorem _root_.solution {B : Obj l ↥(OL K)} {N : Type} [AddCommGroup N] [Module B.A N] (V : Eval S B N)
    (t : B.A) (ht : t ∈ B.I) (Ψ : N →ₛₗ[B.D.φ] N) (hΨ : IsPsi V t Ψ) : SemiBC (fracMap t S.a Ψ) := by
  obtain ⟨P, _, _, u, hu⟩ := exists_semiBC B.D.φ N
  obtain ⟨L, hL, -⟩ := hu N Ψ
  obtain ⟨n, h1, h2⟩ := GlobalTheory.T.linearizedFrobenius_invertible_up_to_pow l K bk d S B N V t ht Ψ hΨ P u hu L hL
  exact GlobalTheory.T.isSemilinearBaseChange_localized_of_torsion_bounded B.A B.D.φ t N P u hu L n S.a h1 h2 _ fun x => by
    rw [hL]; exact isFrac_fracMap _ _ _ _
end GlobalTheory.BSP.StratCrys
