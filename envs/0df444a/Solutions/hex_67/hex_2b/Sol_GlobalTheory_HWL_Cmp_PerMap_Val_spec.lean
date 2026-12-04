-- Prove2me | solution 1 for GlobalTheory.HWL.Cmp.PerMap.Val.spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:42:36.91568+00:00
-- url     : https://prove2.me/submissions/9bfa670e-0970-4cd9-87f4-480606bd56f7

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SandZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocAinfUntiltEpsOneEqZeta
import Definitions.hex_31.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachModulePeriodMapToBcris
import Theorems.hex_18.hex_38.Thm_GlobalTheory_HWL_Cmp_PerMap_incl_inj
import Theorems.hex_60.hex_4c.Thm_GlobalTheory_HWL_Cmp_PerMap_act_inj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {B : Type} [CommRing B] [Algebra Qp B]
    {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA] [Algebra O RW]
    (β : RA →+* LL ⊗[Qp] B) (hβ : ∀ (o : O) (r : RA), β (o • r) = algebraMap O LL o • β r)
variable (inclR : RA →ₐ[O] RW)
variable {β hβ inclR}
namespace GlobalTheory.HWL.Cmp.PerMap
namespace Val
theorem _root_.solution (hinj : Function.Injective inclR) {T : LocLat G Qp LL O} {j : TW RW T} {z : T.V ⊗[Qp] B}
    (h : Val β hβ inclR T j z) {r : RA} {y : TW RA T} (hy : TWincl inclR T y = inclR r • j) :
    βB β hβ T y = actS T.V B (β r) z := by
  obtain ⟨r₀, y₀, hu, h1, h2⟩ := h
  have h3 : r₀ • y = r • y₀ := incl_inj inclR hinj T (by
    rw [incl_smul, incl_smul, hy, h1, smul_comm])
  apply act_inj T hu
  rw [← βB_smul, h3, βB_smul, h2, act_comm]
end Val
end GlobalTheory.HWL.Cmp.PerMap
