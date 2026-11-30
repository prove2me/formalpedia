-- Prove2me | solution 1 for GlobalTheory.DepthZeroJac.depthZeroJacquetInjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:22:10.266847+00:00
-- url     : https://prove2.me/submissions/21c057c8-bdf9-4951-baea-9f9a3b5b93c3

import Mathlib
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRegular
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Theorems.hex_98.hex_89.Thm_GlobalTheory_DepthZeroJac_antitone_expo
import Theorems.hex_28.hex_43.Thm_GlobalTheory_DepthZeroJac_claim_of_antitone
import Theorems.hex_26.hex_29.Thm_GlobalTheory_DepthZeroJac_eventually_mem_twKer
import Theorems.hex_59.hex_b4.Thm_GlobalTheory_IwahoriInj_eventually_mem_twKer
import Theorems.hex_7c.hex_41.Thm_GlobalTheory_IwahoriInj_exists_deep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DepthZeroJac
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.StepData GlobalTheory.IwahoriInj ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.DepthZeroJac
theorem _root_.solution : GlobalTheory.Published.DepthZeroJacquetInjective := by
  intro k _ _ _ _ n s d e π v hv h0
  obtain ⟨c, hc0, hc1, hc2⟩ := exists_deep (k := k) 1
  have h1 : v ∈ twKer π.π (unipRad k e) 1 := (Submodule.Quotient.mk_eq_zero _).1 h0
  obtain ⟨M, hM⟩ := (eventually_mem_twKer (hc := hc0) hc1 hc2 h1).exists
  exact claim_of_antitone hc1 hc2 π.smooth _ _ rfl (antitone_expo M) v hv hM
end GlobalTheory.DepthZeroJac
