-- Prove2me | solution 1 for GlobalTheory.BKLim.GalStab.gal_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:47:28.911335+00:00
-- url     : https://prove2.me/submissions/8548b02a-3f92-4ed7-b11b-e8aae7884f85

import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_e8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBoundedOfPhiEquationDisc
import Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinAinfDiscIsDomainNormBounds
import Definitions.hex_06.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscToDiscInjectiveOfAdicBasis
import Definitions.hex_19.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDiscMaps
import Definitions.hex_6f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPeriodIsUnitWittTiltAndNeZero
import Definitions.hex_82.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisin
import Definitions.hex_99.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfPrincipalIdealSaturatedClosedStatement
import Definitions.hex_23.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSemistableDiscCocycleStatement
import Definitions.hex_e0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDiscCocycleFrobeniusEquationStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_35.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistablePeriodsBreuilKisinGaloisStable
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ab.hex_3b.Thm_GlobalTheory_Prism_inclW_injective
import Theorems.hex_8d.hex_a6.Thm_P2M_FrobeniusMulA_Bridge_RingBasics__A_mul_26e7061a6108
import Theorems.hex_95.hex_d6.Thm_P2M_FrobeniusOneA_Bridge_RingBasics__A_one_be8529a531d9
import Theorems.hex_a6.hex_d6.Thm_P2M_GlobalTheory_RingBasics__A_mul_c42070062ef6
import Theorems.hex_8b.hex_ac.Thm_P2M_GlobalTheory_RingBasics__A_one_1045d462a1a6
import Theorems.hex_60.hex_1b.Thm_P2M_GlobalTheory_RingBasics____A_824f057020de
import Theorems.hex_68.hex_1d.Thm_P2M_ThetaFrobeniusA_Bridge_RingBasics____A_de3a67032ae3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BKLim GlobalTheory.BKLim.GalStab
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}
namespace GlobalTheory.BKLim.GalStab
theorem _root_.solution (bk : BK K) (g : GQ l) : ∃ w : (Ainf l)ˣ, Per.σA g (bk.ev bk.E) = bk.ev bk.E * w := by
  have key : ∀ h : GQ l, bk.ev bk.E ∣ Per.σA h (bk.ev bk.E) := fun h => by
    rw [← Ideal.mem_span_singleton, bk.span_ev, RingHom.mem_ker, GlobalTheory.RingBasics.θ_σA]
    have : Per.θ l (bk.ev bk.E) = 0 := by
      rw [← RingHom.mem_ker, ← bk.span_ev]; exact Ideal.mem_span_singleton_self _
    rw [this, map_zero]
  haveI : IsDomain (Ainf l) := inclW_injective.isDomain (inclW l)
  have h2 : Per.σA g (bk.ev bk.E) ∣ bk.ev bk.E := by
    have := map_dvd (Per.σA g) (key g⁻¹)
    rwa [← GlobalTheory.RingBasics.σA_mul, mul_inv_cancel, GlobalTheory.RingBasics.σA_one] at this
  obtain ⟨w, hw⟩ := associated_of_dvd_dvd (key g) h2
  exact ⟨w, hw.symm⟩
end GlobalTheory.BKLim.GalStab
