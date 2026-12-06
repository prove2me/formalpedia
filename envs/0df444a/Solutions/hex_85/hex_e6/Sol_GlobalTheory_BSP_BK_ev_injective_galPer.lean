-- Prove2me | solution 1 for GlobalTheory.BSP.BK.ev_injective_galPer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:56:49.394998+00:00
-- url     : https://prove2.me/submissions/d856f9c9-e1a9-448e-8455-43e71a43dc21

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_91.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinAinfDiscIsDomainNormBoundsStatement
import Definitions.hex_cd.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscToDiscInjectiveOfAdicBasisStatement
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisinStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_ac.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineDiscPeriodsGaloisActionEq
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_d7.hex_70.Thm_GlobalTheory_T_ainf_adicTopologicalBasis_over_breuilKisin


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
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.BSP
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}
open GlobalTheory.BSP.BK
variable (bk : BK K)
namespace GlobalTheory.BSP.BK
theorem _root_.solution : Function.Injective bk.ev := by
  obtain ⟨ι, ⟨tb⟩⟩ := GlobalTheory.T.ainf_adicTopologicalBasis_over_breuilKisin l K bk
  have key : ∀ a, tb.c tb.i₀ (bk.ev a * tb.b tb.i₀) = a := fun a => by
    rw [tb.c_mul, tb.c_self, mul_one]
  intro a a' h
  rw [← key a, ← key a', h]
end GlobalTheory.BSP.BK
