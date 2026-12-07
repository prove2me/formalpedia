-- Prove2me | solution 1 for GlobalTheory.PZ.PeriodVector.exists_unram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:49:00.695143+00:00
-- url     : https://prove2.me/submissions/fe9c4b4e-9217-46d7-a366-a22f040ecea0

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_a8.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEmbOfFixed
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_82.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IterateFinrank
import Theorems.hex_68.hex_66.Thm_CrisInclusionPeriod_Bridge_CrisIncl_incl_aB
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_89.hex_23.Thm_GlobalTheory_BKReal_intToOC_thetaW
import Theorems.hex_72.hex_b8.Thm_GlobalTheory_CrisIncl_incl_aB
import Theorems.hex_ab.hex_29.Thm_GlobalTheory_MemLoc_ActLaws_act_laws
import Theorems.hex_50.hex_cc.Thm_GlobalTheory_MemLoc_BdRField_bdR_isField
import Theorems.hex_17.hex_f0.Thm_GlobalTheory_MemLoc_thetaD_props


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory.BKReal GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.PeriodVector
variable {l : ℕ} [hl : Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI) (K : FinExt l)
namespace GlobalTheory.PZ.PeriodVector
theorem _root_.solution (w : W0 K) : ∃ c : ↥(K0 K), algebraMap ↥(K0 K) ↥K.1 c = oK K (thetaW (fK K) K w) ∧
    T.eB (algebraMap ↥(K0 K) P.R.B c) = Per.aB l (wA l (fK K) w) := by
  obtain ⟨c, hc⟩ := (P.PD K).invB (T.eB.symm (Per.aB l (wA l (fK K) w))) fun g => T.eB.injective (by
    rw [P.PD_actB, T.actB, RingEquiv.apply_symm_apply]
    exact ((ActLaws.act_laws l).2.2.2.2.2.1 (g : GQ l) _).trans (congrArg (Per.aB l) (σA_wA g w)))
  refine ⟨c, ?_, by rw [hc, RingEquiv.apply_symm_apply]⟩
  obtain ⟨y, hy, hθ⟩ := T.om (c : Om l)
  have h1 : P.ιB (algebraMap ↥(K0 K) P.R.B c) = algebraMap (Om l) P.R.BdR (c : Om l) := by
    rw [← P.PD_ι K, AlgHom.commutes]
    rfl
  have h2 : T.eD (P.ιB (T.eB.symm (Per.aB l (wA l (fK K) w)))) =
      algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (wA l (fK K) w)) :=
    GlobalTheory.CrisIncl.incl_aB l _ T.incl (wA l (fK K) w)
  rw [← hc, h1, hy] at h2
  rw [(BdRField.bdR_isField l).2.1 h2, (thetaD_props l).2.2.2.1, ← intToOC_thetaW (fK K) K] at hθ
  exact Subtype.ext ((algebraMap (Om l) ℂ_[l]).injective hθ.symm)
end GlobalTheory.PZ.PeriodVector
