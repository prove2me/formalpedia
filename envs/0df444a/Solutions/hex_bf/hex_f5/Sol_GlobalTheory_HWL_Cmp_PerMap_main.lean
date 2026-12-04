-- Prove2me | solution 1 for GlobalTheory.HWL.Cmp.PerMap.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:51:06.277503+00:00
-- url     : https://prove2.me/submissions/0cac02ca-728f-4e16-bf44-164d3d9364d9

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SandZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocAinfUntiltEpsOneEqZeta
import Definitions.hex_31.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachModulePeriodMapToBcris
import Theorems.hex_f3.hex_3b.Thm_GlobalTheory_HWL_Cmp_PerMap_exists_isPer
import Theorems.hex_1b.hex_40.Thm_GlobalTheory_HWL_Cmp_PerMap_beta_map
import Theorems.hex_a5.hex_0a.Thm_GlobalTheory_HWL_Cmp_PerMap_map_map_comm
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_46.hex_d1.Thm_GlobalTheory_TiedMu_tied_mu_units
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp GlobalTheory.HWL.Cmp.PerMap
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.HWL.Cmp
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.HWL.Cmp.PerMap
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R), IoW I → ∀ β : RA LL →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B, IsBeta AI β → ∀ (E : WEt I) (Mo : NS E), (∀ T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL), IsCrys (P.PD K) T.ρ → ∃ m : ℕ, Sand Mo T ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (AI.π₁ ^ m) : RA LL)) → ∃ βdR bT, IsPer Mo (β.comp I.io.toRingHom) (P.ιB.toRingHom.comp AI.ιA) AI.π₁ βdR bT := by
  intro l _ P AI hT K s LL _ Γ R I _ β hβ E Mo hS
  refine exists_isPer Mo β AI.ιA _ AI.π₁ hβ (fun w => (P.PD_ι K _).symm) (GlobalTheory.HWL.TensorWitt.main l LL).2.2.1
    ((GlobalTheory.TiedMu.tied_mu_units l P AI hT).1 1)
    (fun g => Algebra.TensorProduct.map (AlgHom.id _ _) (AI.actWHom (g : GQ l)).toAlgHom) (fun g r => ?_)
    (fun g r => ?_) (Algebra.TensorProduct.map (AlgHom.id _ _) (frobA l)) (fun r => ?_) (fun r => ?_) hS
  · refine map_map_comm (inclWA l) _ _ (fun w => ?_) r
    ext k
    exact (autCb_alg l (AI.actT (g : GQ l)) (w.coeff k)).symm
  · exact beta_map β AI.ιA hβ _ _ (fun w => (AI.ιA_act g w).trans (P.PD_actB K g _).symm) r
  · refine map_map_comm (inclWA l) _ _ (fun w => ?_) r
    ext k
    exact map_pow (algebraMap (OCb l) (Cb l)) (w.coeff k) l
  · refine beta_map β AI.ιA hβ _ _ (fun w => ?_) r
    refine Eq.trans ?_ ((AI.ιA_φ w).trans (P.PD_φ K _).symm)
    rw [WittVector.frobenius_eq_map_frobenius]
    rfl
end GlobalTheory.HWL.Cmp.PerMap
