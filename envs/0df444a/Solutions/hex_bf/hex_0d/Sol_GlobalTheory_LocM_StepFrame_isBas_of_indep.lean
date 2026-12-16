-- Prove2me | solution 1 for GlobalTheory.LocM.StepFrame.isBas_of_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:36:25.246102+00:00
-- url     : https://prove2.me/submissions/05a7cfc5-dc1d-499d-a5fb-76ae3fa678ae

import Mathlib
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
import Definitions.hex_b0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFramesStatement
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfAllStepsHold
import Theorems.hex_3d.hex_48.Thm_GlobalTheory_LocM_StepFrame_IsBas_indep
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_43.hex_01.Thm_GlobalTheory_Adelic_projSys_indep
import Theorems.hex_d1.hex_0a.Thm_GlobalTheory_Ex_ThetaDescent_finite_range
import Theorems.hex_7c.hex_cc.Thm_GlobalTheory_FiniteClasses_finite_range
import Theorems.hex_bd.hex_01.Thm_GlobalTheory_IsSaturatedSubmodule_eq_of_le_of_finrank_eq
import Theorems.hex_27.hex_74.Thm_GlobalTheory_LocM_MapComp_isBas_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_16.hex_58.Thm_GlobalTheory_ZJ_CubeGen_range_subset_iff
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory.LocM.MapComp GlobalTheory.LieLocBasis GlobalTheory.ShFam.EigLoc
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.StepFrame
variable {k N : Type} [Field k] [AddCommGroup N] [Module k N]
namespace GlobalTheory.LocM.StepFrame
theorem _root_.solution {m : ℕ} {M : Submodule k N} {b c : Fin m → N} (hb : IsBas M b) (hc : LinearIndependent k c)
    (hm : ∀ i, c i ∈ M) : IsBas M c := by
  have e := ((isBas_iff M b).1 hb).2
  rw [Fintype.range_linearCombination] at e
  have : FiniteDimensional k M := e ▸ FiniteDimensional.span_of_finite k (Set.finite_range _)
  rw [isBas_iff, Fintype.range_linearCombination]
  refine ⟨linearIndependent_iff_injective_fintypeLinearCombination.1 hc,
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 hm)) ?_⟩
  rw [finrank_span_eq_card hc, ← e, finrank_span_eq_card (IsBas.indep hb)]
end GlobalTheory.LocM.StepFrame
