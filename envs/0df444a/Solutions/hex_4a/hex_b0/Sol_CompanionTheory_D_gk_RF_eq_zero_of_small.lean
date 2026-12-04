-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.eq_zero_of_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:43:43.126754+00:00
-- url     : https://prove2.me/submissions/186f1e62-11ba-4036-862f-289c2e36122a

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_5d.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_DensRat
import Definitions.hex_c0.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_EmbeddingLinearIndependent
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_ea.hex_32.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_LogNormEstimates
import Theorems.hex_35.hex_43.Thm_CompanionTheory_D_gk_RF_norm_emb_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory NumberField Topology
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.L2.SG.Pf.Tau
variable (I : AutInst)
variable {I}
namespace CompanionTheory.D.gk.RF
theorem _root_.solution {a : I.E} (ha : IsIntegral ℤ a) (h : ∀ v, ‖I.φ v a‖ ≤ 1 / 2) : a = 0 := by
  by_contra h0
  have h1 := InfinitePlace.one_le_of_lt_one (K := I.E) (a := ⟨a, ha⟩) (w := Classical.arbitrary _)
    (fun e => h0 (congrArg Subtype.val e)) fun z _ => by
      rw [← InfinitePlace.norm_embedding_eq]
      exact (norm_emb_le h _).trans_lt (by norm_num)
  rw [← InfinitePlace.norm_embedding_eq] at h1
  exact absurd (h1.trans (norm_emb_le h _)) (by norm_num)
end CompanionTheory.D.gk.RF
