-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.PE.emb_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:49:40.065055+00:00
-- url     : https://prove2.me/submissions/f06facf8-8d6b-42de-9234-63d8034a825d

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
import Theorems.hex_38.hex_8a.Thm_CompanionTheory_D_gk_RF_PE_emb_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField Topology
open scoped ComplexConjugate
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF CompanionTheory.D.gk.RF.PE
open Formalism.MainNotions.S
variable (I : AutInst)
namespace CompanionTheory.D.gk.RF.PE
theorem _root_.solution (hs : ∀ v (a : I.E), I.φ v (star a) = star (I.φ v a)) : Function.Bijective (emb I) := by
  classical
  have := I.cm.totReal
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨emb_inj I hs, ?_⟩
  rw [Embeddings.card, ← Module.finrank_mul_finrank ℚ I.F I.E, I.cm.deg2, Fintype.card_prod, Fintype.card_bool,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyReal.nrComplexPlaces_eq_zero,
    IsTotallyReal.finrank, add_zero]
end CompanionTheory.D.gk.RF.PE
