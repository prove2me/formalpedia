-- Prove2me | solution 1 for GlobalTheory.AdjLocIt.continuous_of_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:02:24.75964+00:00
-- url     : https://prove2.me/submissions/25331eb3-600e-407c-9a83-b43fb405441e

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_a9.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSignTransposeExchangesLocalGlActionsStatement
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_64.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmoothVectorsOfLieClosedFamilyStatement
import Definitions.hex_8a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFockIntertwinerAdjointExchangedPair
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.PairLift GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdjLocIt
namespace GlobalTheory.AdjLocIt
theorem _root_.solution {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (T : E →ₗ[ℂ] F)
    (h : ∀ y : F, ∃ y' : E, ∀ x, ⟪y, T x⟫_ℂ = ⟪y', x⟫_ℂ) : Continuous T := by
  refine T.continuous_of_isClosed_graph (IsSeqClosed.isClosed fun {u p} hu hp => ?_)
  rw [SetLike.mem_coe, LinearMap.mem_graph_iff]
  refine ext_inner_left ℂ fun y => ?_
  obtain ⟨y', hy'⟩ := h y
  have h1 : Filter.Tendsto (fun n => ⟪y, (u n).2⟫_ℂ) Filter.atTop (nhds ⟪y, p.2⟫_ℂ) :=
    ((continuous_const.inner continuous_snd).tendsto p).comp hp
  have h2 : Filter.Tendsto (fun n => ⟪y, (u n).2⟫_ℂ) Filter.atTop (nhds ⟪y', p.1⟫_ℂ) := by
    have e : (fun n => ⟪y, (u n).2⟫_ℂ) = fun n => ⟪y', (u n).1⟫_ℂ := funext fun n => by
      rw [(LinearMap.mem_graph_iff _ _).1 (SetLike.mem_coe.1 (hu n)), hy']
    rw [e]
    exact ((continuous_const.inner continuous_fst).tendsto p).comp hp
  rw [hy', tendsto_nhds_unique h1 h2]
end GlobalTheory.AdjLocIt
